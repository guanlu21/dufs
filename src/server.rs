#![allow(clippy::too_many_arguments)]

use crate::accounts::{new_share_key, Account, Accounts, Change, Share};
use crate::auth::{www_authenticate, AccessControl, AccessPaths, AccessPerm};
use crate::http_utils::{body_full, IncomingStream, LengthLimitedStream};
use crate::noscript::{detect_noscript, generate_noscript_html};
use crate::scope::{fits_quota, is_allowed_file, ALLOWED_EXTENSIONS, DEFAULT_QUOTA};
use crate::utils::{
    decode_uri, encode_uri, get_file_mtime_and_mode, get_file_name, glob, parse_range,
    try_get_file_name,
};
use crate::Args;

use anyhow::{anyhow, Result};
use async_zip::{tokio::write::ZipFileWriter, Compression, ZipDateTime, ZipEntryBuilder};
use base64::{engine::general_purpose::STANDARD, Engine as _};
use bytes::Bytes;
use chrono::{LocalResult, TimeZone, Utc};
use futures_util::{pin_mut, TryStreamExt};
use headers::{
    AcceptRanges, AccessControlAllowCredentials, AccessControlAllowOrigin, CacheControl,
    ContentLength, ContentType, ETag, HeaderMap, HeaderMapExt, IfMatch, IfModifiedSince,
    IfNoneMatch, IfRange, IfUnmodifiedSince, LastModified, Range,
};
use http_body_util::{combinators::BoxBody, BodyExt, Limited, StreamBody};
use hyper::body::{Body as _, Frame};
use hyper::{
    body::Incoming,
    header::{
        HeaderValue, AUTHORIZATION, CONNECTION, CONTENT_DISPOSITION, CONTENT_LENGTH, CONTENT_RANGE,
        CONTENT_TYPE, RANGE,
    },
    Method, StatusCode, Uri,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fs::Metadata;
use std::io::SeekFrom;
use std::net::SocketAddr;
use std::path::{Component, Path, PathBuf, MAIN_SEPARATOR};
use std::sync::atomic::{self, AtomicBool};
use std::sync::{Arc, Mutex as StdMutex, RwLock};
use std::time::SystemTime;
use tokio::fs::File;
use tokio::io::{AsyncReadExt, AsyncSeekExt, AsyncWrite};
use tokio::sync::Mutex;
use tokio::{fs, io};

use tokio_util::compat::FuturesAsyncWriteCompatExt;
use tokio_util::io::{ReaderStream, StreamReader};
use uuid::Uuid;
use walkdir::{DirEntry, WalkDir};
use xml::escape::escape_str_pcdata;

pub type Request = hyper::Request<Incoming>;
pub type Response = hyper::Response<BoxBody<Bytes, anyhow::Error>>;

const INDEX_HTML: &str = include_str!("../assets/index.html");
const INDEX_CSS: &str = include_str!("../assets/index.css");
const INDEX_JS: &str = include_str!("../assets/index.js");
const FAVICON_ICO: &[u8] = include_bytes!("../assets/favicon.ico");
const INDEX_NAME: &str = "index.html";
const BUF_SIZE: usize = 65536;
const EDITABLE_TEXT_MAX_SIZE: u64 = 4194304; // 4M
const RESUMABLE_UPLOAD_MIN_SIZE: u64 = 20971520; // 20M
const HEALTH_CHECK_PATH: &str = "__dufs__/health";
const ADMIN_HTML: &str = include_str!("../assets/admin.html");
const LOGIN_HTML: &str = include_str!("../assets/login.html");
const ADMIN_PATH: &str = "__dufs__/admin";
const ADMIN_USERS_PATH: &str = "__dufs__/admin/users";
const ADMIN_BODY_LIMIT: usize = 65536;
pub const MAX_SUBPATHS_COUNT: u64 = 1000;
const SHARE_PATH: &str = "__dufs__/share";
const SESSION_COOKIE_NAME: &str = "dufs_session";
/// 账号库（保存在数据目录根，任何请求都访问不到）
const USERS_FILE: &str = ".dufs-users.json";
/// 旧版网页初始化生成的管理员配置，首次启动时导入
const LEGACY_ADMIN_FILE: &str = ".dufs-admin.json";
const RESERVED_PREFIXES: [&str; 3] = [".dufs-users.", ".dufs-admin.", ".deleted-"];

#[derive(Debug, Deserialize)]
struct LegacyAdmin {
    user: String,
    password: String,
}

#[derive(Debug, Deserialize)]
struct SharePayload {
    path: String,
    /// Absent switches the link off, 0 never expires.
    days: Option<u64>,
}

#[derive(Debug, Deserialize)]
struct SetupPayload {
    user: String,
    password: String,
}

pub struct Server {
    args: Args,
    assets_prefix: String,
    html: Cow<'static, str>,
    single_file_req_paths: Vec<String>,
    running: Arc<AtomicBool>,
    state: Arc<ScopeState>,
    /// Per-user views of the server, only filled in a snapshot.
    scopes: HashMap<String, Arc<Server>>,
    /// Set on the view of a regular (non-admin) user.
    scope: Option<UserScope>,
}

struct UserScope {
    quota: u64,
    /// Serializes writes, so parallel uploads can't exceed the quota together.
    write_lock: Arc<Mutex<()>>,
}

struct ScopeState {
    /// Arguments the snapshots are built from.
    args: Args,
    accounts: Mutex<Accounts>,
    /// The server built from the latest accounts; empty until setup is done.
    current: RwLock<Option<Arc<Server>>>,
    /// Kept across snapshots, so a change doesn't drop a held write lock.
    write_locks: StdMutex<HashMap<String, Arc<Mutex<()>>>>,
}

impl Server {
    pub fn init(mut args: Args, running: Arc<AtomicBool>) -> Result<Self> {
        if args.path_is_file {
            return Err(anyhow!("Serving a single file is not supported"));
        }
        if args.auth.has_users() {
            return Err(anyhow!(
                "`--auth` is not supported, manage users in the web page"
            ));
        }
        // 软链接可能指向用户目录之外
        args.allow_symlink = false;
        for name in [USERS_FILE, LEGACY_ADMIN_FILE, ".deleted-*"] {
            args.hidden.push(name.to_string());
        }
        let accounts = Self::load_accounts(&args.serve_path)?;
        // 前端资源前缀带构建编号：每次构建都会变化，浏览器自动重新下载，
        // 从而避免"改了前端但用户还在用旧缓存"的问题
        let build_id = option_env!("DUFS_BUILD_ID")
            .filter(|value| !value.is_empty())
            .unwrap_or(env!("CARGO_PKG_VERSION"));
        let assets_prefix = format!("__dufs_v{build_id}__/");
        let single_file_req_paths = if args.path_is_file {
            vec![
                args.uri_prefix.to_string(),
                args.uri_prefix[0..args.uri_prefix.len() - 1].to_string(),
                encode_uri(&format!(
                    "{}{}",
                    args.uri_prefix,
                    get_file_name(&args.serve_path)
                )),
            ]
        } else {
            vec![]
        };
        let html = match args.assets.as_ref() {
            Some(path) => Cow::Owned(std::fs::read_to_string(path.join("index.html"))?),
            None => Cow::Borrowed(INDEX_HTML),
        };
        let state = Arc::new(ScopeState {
            args: args.clone(),
            accounts: Mutex::new(accounts.clone()),
            current: RwLock::new(None),
            write_locks: StdMutex::new(HashMap::new()),
        });
        let server = Self {
            args,
            running,
            single_file_req_paths,
            assets_prefix,
            html,
            state,
            scopes: HashMap::new(),
            scope: None,
        };
        if !accounts.users.is_empty() {
            server.publish(&accounts)?;
        }
        Ok(server)
    }

    fn load_accounts(root: &Path) -> Result<Accounts> {
        let db = root.join(USERS_FILE);
        if db.exists() {
            return Accounts::load(&db);
        }
        let Ok(content) = std::fs::read(root.join(LEGACY_ADMIN_FILE)) else {
            return Ok(Accounts::default());
        };
        // Never fall back to the open setup page if the old config is broken.
        let legacy: LegacyAdmin = serde_json::from_slice(&content)?;
        let mut accounts = Accounts::default();
        accounts.users.insert(
            legacy.user,
            Account {
                password: legacy.password,
                admin: true,
                readonly: false,
                quota: DEFAULT_QUOTA,
                share_key: new_share_key(),
                shares: Default::default(),
            },
        );
        accounts.validate()?;
        accounts.save(&db)?;
        Ok(accounts)
    }

    fn view(&self, args: Args, scope: Option<UserScope>) -> Server {
        Server {
            args,
            running: self.running.clone(),
            single_file_req_paths: vec![],
            assets_prefix: self.assets_prefix.clone(),
            html: self.html.clone(),
            state: self.state.clone(),
            scopes: HashMap::new(),
            scope,
        }
    }

    /// Build a snapshot for `accounts` and use it for all following requests.
    fn publish(&self, accounts: &Accounts) -> Result<()> {
        let state = &self.state;
        let mut base = state.args.clone();
        base.auth = AccessControl::from_accounts(accounts);
        let mut scopes = HashMap::new();
        for (user, account) in &accounts.users {
            let mut args = base.clone();
            args.allow_upload = true;
            args.allow_delete = true;
            args.allow_search = true;
            args.allow_archive = true;
            let scope = if account.admin {
                args.allow_hash = true;
                None
            } else {
                args.serve_path = args.serve_path.join(user);
                std::fs::create_dir_all(&args.serve_path)?;
                if !std::fs::symlink_metadata(&args.serve_path)?.is_dir() {
                    return Err(anyhow!(
                        "Scope `{}` is not a real directory",
                        args.serve_path.display()
                    ));
                }
                let write_lock = state
                    .write_locks
                    .lock()
                    .map_err(|_| anyhow!("Poisoned lock"))?
                    .entry(user.clone())
                    .or_default()
                    .clone();
                Some(UserScope {
                    quota: account.quota,
                    write_lock,
                })
            };
            scopes.insert(user.clone(), Arc::new(self.view(args, scope)));
        }
        let mut snapshot = self.view(base, None);
        snapshot.scopes = scopes;
        *state
            .current
            .write()
            .map_err(|_| anyhow!("Poisoned lock"))? = Some(Arc::new(snapshot));
        Ok(())
    }

    /// The server which handles a new request.
    fn current(self: &Arc<Self>) -> Arc<Server> {
        self.state
            .current
            .read()
            .ok()
            .and_then(|v| v.clone())
            .unwrap_or_else(|| self.clone())
    }

    pub async fn call(
        self: Arc<Self>,
        req: Request,
        addr: Option<SocketAddr>,
    ) -> Result<Response, hyper::Error> {
        let uri = req.uri().clone();
        // 浏览器请求（带 Sec-Fetch-* 头）收到 401 + WWW-Authenticate 时会强制弹出
        // 原生登录框，页面无法拦截，因此先标记，稍后在响应阶段统一移除该响应头。
        let is_browser_req = is_browser_request(req.headers());
        let assets_prefix = &self.assets_prefix;
        let enable_cors = self.args.enable_cors;
        let mut http_log_data = self.args.http_logger.data(&req);
        if let Some(addr) = addr {
            http_log_data.insert("remote_addr".to_string(), addr.ip().to_string());
        }

        let mut res = match self.current().handle(req).await {
            Ok(res) => {
                http_log_data.insert("status".to_string(), res.status().as_u16().to_string());
                if !uri.path().starts_with(assets_prefix) {
                    self.args.http_logger.log(&http_log_data, None);
                }
                res
            }
            Err(err) => {
                let mut res = Response::default();
                let status = StatusCode::INTERNAL_SERVER_ERROR;
                *res.status_mut() = status;
                http_log_data.insert("status".to_string(), status.as_u16().to_string());
                self.args
                    .http_logger
                    .log(&http_log_data, Some(err.to_string()));
                res
            }
        };

        if enable_cors {
            add_cors(&mut res);
        }

        // 浏览器登录统一走页面上的登录按钮。若下发 WWW-Authenticate，
        // 浏览器会强制弹出原生账号框（含 fetch/XHR 请求），页面无法拦截。
        // WebDAV 客户端与 curl 不带 Sec-Fetch-* 头，仍保留认证挑战以便原生认证。
        if is_browser_req {
            res.headers_mut().remove("www-authenticate");
        }
        Ok(res)
    }

    pub async fn handle(self: Arc<Self>, req: Request) -> Result<Response> {
        let mut res = Response::default();
        let req_path = req.uri().path();
        let method = req.method().clone();

        let relative_path = match self.resolve_path(req_path) {
            Some(v) => v,
            None => {
                status_bad_request(&mut res, "Invalid Path");
                return Ok(res);
            }
        };

        // 账号库和已删除用户的目录不对外提供
        let first = relative_path
            .split('/')
            .next()
            .unwrap_or_default()
            .to_lowercase();
        if RESERVED_PREFIXES.iter().any(|v| first.starts_with(v)) {
            status_not_found(&mut res);
            return Ok(res);
        }

        let headers = req.headers();

        if method == Method::GET
            && self
                .handle_internal(&relative_path, headers, &mut res)
                .await?
        {
            return Ok(res);
        }

        if method.as_str() == "LOGOUT" {
            let cookie =
                format!("{SESSION_COOKIE_NAME}=; Path=/; Max-Age=0; HttpOnly; SameSite=Lax");
            res.headers_mut()
                .append(hyper::header::SET_COOKIE, HeaderValue::from_str(&cookie)?);
            return Ok(res);
        }

        // 还没有管理员：只提供初始化页面
        if !self.args.auth.has_users() {
            if method == Method::PUT && relative_path == ADMIN_PATH {
                self.handle_setup(req, &mut res).await?;
            } else if method == Method::GET && relative_path.is_empty() {
                self.send_login_page("设置管理员账号", "setup", &mut res);
            } else {
                status_not_found(&mut res);
            }
            return Ok(res);
        }

        let user_agent = headers
            .get("user-agent")
            .and_then(|v| v.to_str().ok())
            .map(|v| v.to_lowercase())
            .unwrap_or_default();

        let is_microsoft_webdav = user_agent.starts_with("microsoft-webdav-miniredir/");

        if is_microsoft_webdav {
            // microsoft webdav requires this.
            res.headers_mut()
                .insert(CONNECTION, HeaderValue::from_static("close"));
        }

        // 浏览器打开页面（HTTP 下没有 Sec-Fetch-* 头，按 Accept 判断）
        let is_page = method == Method::GET
            && user_agent.contains("mozilla")
            && headers
                .get("accept")
                .and_then(|v| v.to_str().ok())
                .is_some_and(|v| v.contains("text/html"));
        // 打开页面时只认登录 Cookie，忽略浏览器记住的账号密码
        let authorization = if is_page {
            None
        } else {
            headers.get(AUTHORIZATION)
        };

        let query = req.uri().query().unwrap_or_default();
        let query_params: HashMap<String, String> = form_urlencoded::parse(query.as_bytes())
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect();

        // 分享直链优先于登录状态：只读取分享者目录里的这一个文件
        if method == Method::GET || method == Method::HEAD {
            if let Some(token) = query_params.get("token") {
                let server = self
                    .share_owner(token, &relative_path)
                    .await
                    .and_then(|owner| self.scopes.get(&owner).cloned());
                match server {
                    Some(server) => {
                        server
                            .send_shared_file(
                                &relative_path,
                                headers,
                                method == Method::HEAD,
                                &mut res,
                            )
                            .await?
                    }
                    None => status_not_found(&mut res),
                }
                return Ok(res);
            }
        }

        // 会话 Cookie：浏览器直接导航（打开目录、刷新页面）不会带 Authorization 头
        let session = if authorization.is_none() {
            headers
                .get(hyper::header::COOKIE)
                .and_then(|value| value.to_str().ok())
                .and_then(|cookies| extract_cookie(cookies, SESSION_COOKIE_NAME))
                .and_then(|token| self.args.auth.verify_session_token(&token))
        } else {
            None
        };

        let guard = match session {
            Some((session_user, paths)) => {
                let target = paths.guard(&relative_path, &method);
                (Some(session_user), target)
            }
            None => self.args.auth.guard(
                &relative_path,
                &method,
                authorization,
                None,
                is_microsoft_webdav,
            ),
        };

        let (user, access_paths) = match guard {
            (Some(user), Some(paths)) => (user, paths),
            (Some(_), None) => {
                status_forbid(&mut res);
                return Ok(res);
            }
            (None, _) if method == Method::OPTIONS => {
                set_webdav_headers(&mut res);
                return Ok(res);
            }
            (None, _) => {
                self.auth_reject(&mut res)?;
                if is_page {
                    self.send_login_page("登录", "login", &mut res);
                    *res.status_mut() = StatusCode::UNAUTHORIZED;
                }
                return Ok(res);
            }
        };

        if relative_path == ADMIN_PATH || relative_path == ADMIN_USERS_PATH {
            if self.is_admin(&user).await {
                self.handle_admin(req, &relative_path, &user, &mut res)
                    .await?;
            } else {
                status_forbid(&mut res);
            }
            return Ok(res);
        }

        let Some(server) = self.scopes.get(&user).cloned() else {
            self.auth_reject(&mut res)?;
            return Ok(res);
        };
        if relative_path == SHARE_PATH {
            self.handle_share(req, &server, &user, &mut res).await?;
            return Ok(res);
        }
        let removed = matches!(method.as_str(), "DELETE" | "MOVE")
            .then(|| server.args.serve_path.join(&relative_path));
        let res = server
            .dispatch(
                req,
                res,
                relative_path,
                query_params,
                Some(user),
                access_paths,
            )
            .await?;
        // 删除或移走的文件，直链随之关闭
        if let Some(path) = removed {
            if res.status().is_success() {
                self.forget_shares(&path).await?;
            }
        }
        Ok(res)
    }

    async fn dispatch(
        &self,
        req: Request,
        mut res: Response,
        relative_path: String,
        mut query_params: HashMap<String, String>,
        user: Option<String>,
        access_paths: AccessPaths,
    ) -> Result<Response> {
        let req_path = req.uri().path();
        let headers = req.headers();
        let method = req.method().clone();
        let authorization = headers.get(AUTHORIZATION);
        let user_agent = headers
            .get("user-agent")
            .and_then(|v| v.to_str().ok())
            .map(|v| v.to_lowercase())
            .unwrap_or_default();

        // 不允许删除或移动自己的根目录
        if relative_path.is_empty() && matches!(method.as_str(), "DELETE" | "MOVE") {
            status_forbid(&mut res);
            return Ok(res);
        }
        if self.scope.is_some() {
            // An admin may have removed or renamed the directory.
            fs::create_dir_all(&self.args.serve_path).await?;
            if !fs::symlink_metadata(&self.args.serve_path).await?.is_dir() {
                status_forbid(&mut res);
                return Ok(res);
            }
            res.headers_mut().insert(
                "x-content-type-options",
                HeaderValue::from_static("nosniff"),
            );
        }
        // Held until the write finishes; taken before reading file metadata.
        let _write_guard = match &self.scope {
            Some(scope) if matches!(method.as_str(), "PUT" | "PATCH" | "COPY" | "MOVE") => {
                Some(scope.write_lock.lock().await)
            }
            _ => None,
        };

        if detect_noscript(&user_agent) {
            query_params.insert("noscript".to_string(), String::new());
        }

        if method.as_str() == "CHECKAUTH" {
            match user.clone() {
                Some(user) => {
                    // 下发会话 Cookie：之后浏览器直接打开目录/刷新都会自动携带身份
                    if let Ok(token) = self.args.auth.generate_session_token(&user) {
                        let cookie = format!(
                            "{SESSION_COOKIE_NAME}={token}; Path=/; Max-Age={}; HttpOnly; SameSite=Lax",
                            crate::auth::SESSION_TOKEN_EXPIRATION_SECS
                        );
                        if let Ok(value) = HeaderValue::from_str(&cookie) {
                            res.headers_mut().append(hyper::header::SET_COOKIE, value);
                        }
                    }
                    *res.body_mut() = body_full(user);
                }
                None => {
                    if has_query_flag(&query_params, "login") || !access_paths.perm().readwrite() {
                        self.auth_reject(&mut res)?
                    } else {
                        *res.body_mut() = body_full("");
                    }
                }
            }
            return Ok(res);
        } else if method.as_str() == "LOGOUT" {
            let cookie =
                format!("{SESSION_COOKIE_NAME}=; Path=/; Max-Age=0; HttpOnly; SameSite=Lax");
            if let Ok(value) = HeaderValue::from_str(&cookie) {
                res.headers_mut().append(hyper::header::SET_COOKIE, value);
            }
            // 退出登录是正常操作：清除会话 Cookie 后返回 200。
            // 若返回 401 + 认证挑战，浏览器会立刻弹出原生登录框。
            *res.status_mut() = StatusCode::OK;
            return Ok(res);
        }

        let head_only = method == Method::HEAD;

        if self.args.path_is_file {
            if self
                .single_file_req_paths
                .iter()
                .any(|v| v.as_str() == req_path)
            {
                self.handle_send_file(&self.args.serve_path, headers, head_only, &mut res)
                    .await?;
            } else {
                self.handle_not_found(&query_params, headers, head_only, &mut res)
                    .await?;
            }
            return Ok(res);
        }
        let path = match self.join_path(&relative_path) {
            Some(v) => v,
            None => {
                status_forbid(&mut res);
                return Ok(res);
            }
        };

        let path = path.as_path();

        let (is_miss, is_dir, is_file, size) = match fs::metadata(path).await.ok() {
            Some(meta) => (false, meta.is_dir(), meta.is_file(), meta.len()),
            None => (true, false, false, 0),
        };

        let allow_upload = self.args.allow_upload;
        let allow_delete = self.args.allow_delete;
        let allow_search = self.args.allow_search;
        let allow_archive = self.args.allow_archive;
        let render_index = self.args.render_index;
        let render_spa = self.args.render_spa;
        let render_try_index = self.args.render_try_index;

        if self.guard_root_contained(path).await {
            self.handle_not_found(&query_params, headers, head_only, &mut res)
                .await?;
            return Ok(res);
        }

        match method {
            Method::GET | Method::HEAD => {
                if is_dir {
                    if render_try_index {
                        if allow_archive && has_query_flag(&query_params, "zip") {
                            if !allow_archive {
                                self.handle_not_found(&query_params, headers, head_only, &mut res)
                                    .await?;
                                return Ok(res);
                            }
                            self.handle_zip_dir(path, head_only, access_paths, &mut res)
                                .await?;
                        } else if allow_search && query_params.contains_key("q") {
                            self.handle_search_dir(
                                path,
                                &query_params,
                                head_only,
                                user,
                                access_paths,
                                &mut res,
                            )
                            .await?;
                        } else {
                            self.handle_render_index(
                                path,
                                &query_params,
                                headers,
                                head_only,
                                user,
                                access_paths,
                                &mut res,
                            )
                            .await?;
                        }
                    } else if render_index || render_spa {
                        self.handle_render_index(
                            path,
                            &query_params,
                            headers,
                            head_only,
                            user,
                            access_paths,
                            &mut res,
                        )
                        .await?;
                    } else if has_query_flag(&query_params, "zip") {
                        if !allow_archive {
                            status_not_found(&mut res);
                            return Ok(res);
                        }
                        self.handle_zip_dir(path, head_only, access_paths, &mut res)
                            .await?;
                    } else if allow_search && query_params.contains_key("q") {
                        self.handle_search_dir(
                            path,
                            &query_params,
                            head_only,
                            user,
                            access_paths,
                            &mut res,
                        )
                        .await?;
                    } else {
                        self.handle_ls_dir(
                            path,
                            true,
                            &query_params,
                            head_only,
                            user,
                            access_paths,
                            &mut res,
                        )
                        .await?;
                    }
                } else if is_file {
                    if has_query_flag(&query_params, "json") {
                        self.handle_file_json(path, head_only, &mut res).await?;
                    } else if has_query_flag(&query_params, "edit") {
                        self.handle_edit_file(path, DataKind::Edit, head_only, user, &mut res)
                            .await?;
                    } else if has_query_flag(&query_params, "view") {
                        self.handle_edit_file(path, DataKind::View, head_only, user, &mut res)
                            .await?;
                    } else if has_query_flag(&query_params, "hash") {
                        if self.args.allow_hash {
                            self.handle_hash_file(path, head_only, &mut res).await?;
                        } else {
                            status_forbid(&mut res);
                        }
                    } else {
                        self.handle_send_file(path, headers, head_only, &mut res)
                            .await?;
                    }
                } else if render_spa {
                    self.handle_render_spa(path, &query_params, headers, head_only, &mut res)
                        .await?;
                } else if allow_upload && req_path.ends_with('/') {
                    self.handle_ls_dir(
                        path,
                        false,
                        &query_params,
                        head_only,
                        user,
                        access_paths,
                        &mut res,
                    )
                    .await?;
                } else {
                    self.handle_not_found(&query_params, headers, head_only, &mut res)
                        .await?;
                }
            }
            Method::OPTIONS => {
                set_webdav_headers(&mut res);
            }
            Method::PUT => {
                if is_dir || !allow_upload || (!allow_delete && size > 0) {
                    status_forbid(&mut res);
                } else if self
                    .check_upload(path, None, size, req.body().size_hint().exact(), &mut res)
                    .await?
                {
                    self.handle_upload(path, None, size, req, &mut res).await?;
                }
            }
            Method::PATCH => {
                if is_miss {
                    status_not_found(&mut res);
                } else if !allow_upload {
                    status_forbid(&mut res);
                } else {
                    let offset = match parse_upload_offset(headers, size) {
                        Ok(v) => v,
                        Err(err) => {
                            status_bad_request(&mut res, &err.to_string());
                            return Ok(res);
                        }
                    };
                    match offset {
                        Some(offset) => {
                            if offset < size && !allow_delete {
                                status_forbid(&mut res);
                                return Ok(res);
                            }
                            let length = req.body().size_hint().exact();
                            if !self
                                .check_upload(path, Some(offset), size, length, &mut res)
                                .await?
                            {
                                return Ok(res);
                            }
                            self.handle_upload(path, Some(offset), size, req, &mut res)
                                .await?;
                        }
                        None => {
                            *res.status_mut() = StatusCode::METHOD_NOT_ALLOWED;
                        }
                    }
                }
            }
            Method::DELETE => {
                if !allow_delete {
                    status_forbid(&mut res);
                } else if !is_miss {
                    self.handle_delete(path, is_dir, &mut res).await?
                } else {
                    status_not_found(&mut res);
                }
            }
            method => match method.as_str() {
                "PROPFIND" => {
                    if is_dir {
                        let access_paths =
                            if access_paths.perm().indexonly() && authorization.is_none() {
                                // see https://github.com/sigoden/dufs/issues/229
                                AccessPaths::new(AccessPerm::ReadOnly)
                            } else {
                                access_paths
                            };
                        self.handle_propfind_dir(path, headers, access_paths, &mut res)
                            .await?;
                    } else if is_file {
                        self.handle_propfind_file(path, &mut res).await?;
                    } else {
                        status_not_found(&mut res);
                    }
                }
                "PROPPATCH" => {
                    if is_file {
                        self.handle_proppatch(req_path, &mut res).await?;
                    } else {
                        status_not_found(&mut res);
                    }
                }
                "MKCOL" => {
                    if !allow_upload {
                        status_forbid(&mut res);
                    } else if !is_miss {
                        *res.status_mut() = StatusCode::METHOD_NOT_ALLOWED;
                        *res.body_mut() = body_full("Already exists");
                    } else {
                        self.handle_mkcol(path, &mut res).await?;
                    }
                }
                "COPY" => {
                    if !allow_upload {
                        status_forbid(&mut res);
                    } else if is_miss {
                        status_not_found(&mut res);
                    } else {
                        self.handle_copy(path, &req, &mut res).await?
                    }
                }
                "MOVE" => {
                    if !allow_upload || !allow_delete {
                        status_forbid(&mut res);
                    } else if is_miss {
                        status_not_found(&mut res);
                    } else {
                        self.handle_move(path, &req, &mut res).await?
                    }
                }
                "LOCK" => {
                    // Fake lock
                    if is_file {
                        let has_auth = authorization.is_some();
                        self.handle_lock(req_path, has_auth, &mut res).await?;
                    } else {
                        status_not_found(&mut res);
                    }
                }
                "UNLOCK" => {
                    // Fake unlock
                    if is_miss {
                        status_not_found(&mut res);
                    }
                }
                _ => {
                    *res.status_mut() = StatusCode::METHOD_NOT_ALLOWED;
                }
            },
        }
        Ok(res)
    }

    async fn is_admin(&self, user: &str) -> bool {
        self.state
            .accounts
            .lock()
            .await
            .users
            .get(user)
            .is_some_and(|v| v.admin)
    }

    /// The account whose live direct link `id` points at `path`.
    async fn share_owner(&self, id: &str, path: &str) -> Option<String> {
        let now = Utc::now().timestamp_millis() as u64;
        let accounts = self.state.accounts.lock().await;
        let owner = accounts.users.iter().find(|(_, account)| {
            account
                .shares
                .get(id)
                .is_some_and(|v| v.path == path && (v.expires == 0 || now < v.expires))
        });
        owner.map(|(name, _)| name.clone())
    }

    /// List (GET) or switch (POST) the direct links of the logged in user.
    async fn handle_share(
        &self,
        req: Request,
        server: &Server,
        user: &str,
        res: &mut Response,
    ) -> Result<()> {
        res.headers_mut()
            .typed_insert(CacheControl::new().with_no_cache());
        res.headers_mut()
            .typed_insert(ContentType::from(mime_guess::mime::APPLICATION_JSON));
        if req.method() == Method::GET {
            let accounts = self.state.accounts.lock().await;
            if let Some(account) = accounts.users.get(user) {
                *res.body_mut() = body_full(serde_json::to_string(&account.shares)?);
            }
            return Ok(());
        }
        // 自定义请求头使跨站请求必须先通过预检
        if req.method() != Method::POST || !req.headers().contains_key("x-dufs-share") {
            status_forbid(res);
            return Ok(());
        }
        let payload: SharePayload = match Self::read_json_body(req).await {
            Ok(v) => v,
            Err(_) => {
                status_bad_request(res, "invalid payload");
                return Ok(());
            }
        };
        let valid = !payload.path.is_empty()
            && Path::new(&payload.path)
                .components()
                .all(|v| matches!(v, Component::Normal(_)));
        if !valid {
            status_bad_request(res, "invalid path");
            return Ok(());
        }
        if payload.days.is_some() {
            let Some(path) = server.join_path(&payload.path) else {
                status_not_found(res);
                return Ok(());
            };
            let is_file = fs::metadata(&path)
                .await
                .map(|v| v.is_file())
                .unwrap_or_default();
            if !is_file || server.guard_root_contained(&path).await {
                status_not_found(res);
                return Ok(());
            }
        }
        let mut accounts = self.state.accounts.lock().await;
        let mut next = accounts.clone();
        let Some(account) = next.users.get_mut(user) else {
            status_forbid(res);
            return Ok(());
        };
        account.shares.retain(|_, v| v.path != payload.path);
        let id = payload.days.map(|days| {
            let expires = match days {
                0 => 0,
                days => (Utc::now().timestamp_millis() as u64)
                    .saturating_add(days.saturating_mul(86_400_000)),
            };
            let id = Uuid::new_v4().simple().to_string();
            let share = Share {
                path: payload.path.clone(),
                expires,
            };
            account.shares.insert(id.clone(), share);
            id
        });
        next.save(&self.state.args.serve_path.join(USERS_FILE))?;
        *accounts = next;
        *res.body_mut() = body_full(serde_json::json!({ "id": id }).to_string());
        Ok(())
    }

    /// Switch off the links to `removed` and everything below it.
    async fn forget_shares(&self, removed: &Path) -> Result<()> {
        let root = &self.state.args.serve_path;
        let mut accounts = self.state.accounts.lock().await;
        let mut next = accounts.clone();
        for (name, account) in next.users.iter_mut() {
            let base = if account.admin {
                root.clone()
            } else {
                root.join(name)
            };
            account
                .shares
                .retain(|_, v| !base.join(&v.path).starts_with(removed));
        }
        if next != *accounts {
            next.save(&root.join(USERS_FILE))?;
            *accounts = next;
        }
        Ok(())
    }

    fn send_login_page(&self, title: &str, mode: &str, res: &mut Response) {
        let page = LOGIN_HTML
            .replace("__TITLE__", title)
            .replace("__MODE__", mode)
            .replace("__PREFIX__", &self.args.uri_prefix);
        res.headers_mut()
            .typed_insert(ContentType::from(mime_guess::mime::TEXT_HTML_UTF_8));
        res.headers_mut()
            .typed_insert(ContentLength(page.len() as u64));
        res.headers_mut()
            .typed_insert(CacheControl::new().with_no_cache());
        *res.body_mut() = body_full(page);
    }

    /// 首次访问：创建管理员
    async fn handle_setup(&self, req: Request, res: &mut Response) -> Result<()> {
        // 要求 JSON 类型，使跨站请求必须先通过预检
        let is_json = req
            .headers()
            .get(CONTENT_TYPE)
            .is_some_and(|v| v.as_bytes() == b"application/json");
        if !is_json {
            status_forbid(res);
            return Ok(());
        }
        let payload: SetupPayload = match Self::read_json_body(req).await {
            Ok(v) => v,
            Err(_) => {
                status_bad_request(res, "invalid payload");
                return Ok(());
            }
        };
        let mut accounts = self.state.accounts.lock().await;
        if !accounts.users.is_empty() {
            status_forbid(res);
            return Ok(());
        }
        let mut next = Accounts::default();
        let change = Change::Create {
            name: payload.user.trim().to_string(),
            password: payload.password,
            admin: true,
            readonly: false,
            quota: None,
        };
        if let Err(err) = next.apply(change, "", DEFAULT_QUOTA) {
            status_bad_request(res, &err.to_string());
            return Ok(());
        }
        next.save(&self.state.args.serve_path.join(USERS_FILE))?;
        *accounts = next;
        self.publish(&accounts)?;
        Ok(())
    }

    /// A share link serves one file, whatever other query it carries.
    async fn send_shared_file(
        &self,
        relative_path: &str,
        headers: &HeaderMap<HeaderValue>,
        head_only: bool,
        res: &mut Response,
    ) -> Result<()> {
        let Some(path) = self.join_path(relative_path) else {
            status_not_found(res);
            return Ok(());
        };
        let is_file = fs::metadata(&path)
            .await
            .map(|v| v.is_file())
            .unwrap_or_default();
        if !is_file || self.guard_root_contained(&path).await {
            status_not_found(res);
            return Ok(());
        }
        res.headers_mut().insert(
            "x-content-type-options",
            HeaderValue::from_static("nosniff"),
        );
        res.headers_mut().insert(
            "content-security-policy",
            HeaderValue::from_static("sandbox"),
        );
        self.handle_send_file(&path, headers, head_only, res).await
    }

    async fn handle_admin(
        &self,
        req: Request,
        relative_path: &str,
        admin: &str,
        res: &mut Response,
    ) -> Result<()> {
        res.headers_mut()
            .typed_insert(CacheControl::new().with_no_cache());
        res.headers_mut().insert(
            "x-content-type-options",
            HeaderValue::from_static("nosniff"),
        );
        res.headers_mut()
            .insert("x-frame-options", HeaderValue::from_static("DENY"));
        let method = req.method().clone();
        if relative_path == ADMIN_PATH && method == Method::GET {
            res.headers_mut()
                .typed_insert(ContentType::from(mime_guess::mime::TEXT_HTML_UTF_8));
            *res.body_mut() = body_full(ADMIN_HTML);
        } else if relative_path == ADMIN_USERS_PATH && method == Method::GET {
            let mut users = vec![];
            let accounts = self.state.accounts.lock().await.clone();
            for (name, account) in &accounts.users {
                let used = if account.admin {
                    0
                } else {
                    dir_usage(self.args.serve_path.join(name)).await?
                };
                users.push(serde_json::json!({
                    "name": name,
                    "admin": account.admin,
                    "readonly": account.readonly,
                    "quota": account.quota,
                    "used": used,
                }));
            }
            res.headers_mut()
                .typed_insert(ContentType::from(mime_guess::mime::APPLICATION_JSON));
            *res.body_mut() = body_full(serde_json::to_string(&users)?);
        } else if relative_path == ADMIN_USERS_PATH && method == Method::POST {
            // A custom header can't be sent cross-site without a preflight,
            // which protects the cached credentials against CSRF.
            if !req.headers().contains_key("x-dufs-admin") {
                status_forbid(res);
                return Ok(());
            }
            let body = match Limited::new(req.into_body(), ADMIN_BODY_LIMIT)
                .collect()
                .await
            {
                Ok(v) => v.to_bytes(),
                Err(_) => {
                    reject(
                        res,
                        StatusCode::BAD_REQUEST,
                        "invalid-request",
                        "Invalid body",
                    );
                    return Ok(());
                }
            };
            if let Err(err) = self.change_accounts(&body, admin).await {
                reject(
                    res,
                    StatusCode::BAD_REQUEST,
                    "invalid-request",
                    &err.to_string(),
                );
            }
        } else {
            *res.status_mut() = StatusCode::METHOD_NOT_ALLOWED;
        }
        Ok(())
    }

    async fn change_accounts(&self, body: &[u8], admin: &str) -> Result<()> {
        let state = &self.state;
        let change: Change = serde_json::from_slice(body)?;
        let mut accounts = state.accounts.lock().await;
        // The role may have changed since this request was authenticated.
        if !accounts.users.get(admin).is_some_and(|v| v.admin) {
            return Err(anyhow!("Not an admin"));
        }
        let deleted = match &change {
            Change::Delete { name } => Some(name.clone()),
            _ => None,
        };
        let mut next = accounts.clone();
        next.apply(change, admin, DEFAULT_QUOTA)?;
        next.save(&state.args.serve_path.join(USERS_FILE))?;
        *accounts = next;
        self.publish(&accounts)?;
        // Keep the files, but a new account of the same name must not get them.
        // User names can't start with a dot, so this never collides.
        if let Some(name) = deleted {
            let dir = state.args.serve_path.join(&name);
            if fs::symlink_metadata(&dir).await.is_ok() {
                let archive = format!(".deleted-{name}-{}", Uuid::new_v4().simple());
                fs::rename(&dir, state.args.serve_path.join(archive)).await?;
            }
        }
        Ok(())
    }

    /// Apply the file type and quota limits of a regular user to a write of
    /// `length` bytes at `offset` into the file at `path`, whose current size
    /// is `size`. A full upload passes no offset and replaces the file.
    async fn check_upload(
        &self,
        path: &Path,
        offset: Option<u64>,
        size: u64,
        length: Option<u64>,
        res: &mut Response,
    ) -> Result<bool> {
        if self.scope.is_none() {
            return Ok(true);
        }
        if !is_allowed_file(path) {
            reject_type(res);
            return Ok(false);
        }
        // Without a declared length the quota can't be checked before the
        // existing file is overwritten.
        let Some(length) = length else {
            reject(
                res,
                StatusCode::LENGTH_REQUIRED,
                "length-required",
                "Content-Length is required",
            );
            return Ok(false);
        };
        // PATCH writes in place and never truncates; PUT replaces the file.
        let new_size = match offset {
            Some(offset) => offset.saturating_add(length).max(size),
            None => length,
        };
        self.check_quota(size, new_size, res).await
    }

    async fn check_quota(&self, old_size: u64, new_size: u64, res: &mut Response) -> Result<bool> {
        let Some(scope) = &self.scope else {
            return Ok(true);
        };
        let used = self.scope_usage().await?;
        if fits_quota(used, old_size, new_size, scope.quota) {
            return Ok(true);
        }
        reject(
            res,
            StatusCode::INSUFFICIENT_STORAGE,
            "quota-exceeded",
            &format!(
                "Quota exceeded: {used} of {} bytes used, this needs {new_size}",
                scope.quota
            ),
        );
        Ok(false)
    }

    /// Total size of all files in the served directory.
    async fn scope_usage(&self) -> Result<u64> {
        dir_usage(self.args.serve_path.clone()).await
    }

    /// Apply the limits of a regular user to the destination of COPY or MOVE.
    async fn check_dest(
        &self,
        source: &Path,
        dest: &Path,
        is_copy: bool,
        res: &mut Response,
    ) -> Result<bool> {
        if self.scope.is_none() {
            return Ok(true);
        }
        let meta = fs::metadata(source).await?;
        if meta.is_dir() {
            return Ok(true);
        }
        if !is_allowed_file(dest) {
            reject_type(res);
            return Ok(false);
        }
        if !is_copy {
            return Ok(true);
        }
        let old_size = fs::metadata(dest)
            .await
            .map(|v| v.len())
            .unwrap_or_default();
        self.check_quota(old_size, meta.len(), res).await
    }

    async fn handle_upload(
        &self,
        path: &Path,
        upload_offset: Option<u64>,
        size: u64,
        req: Request,
        res: &mut Response,
    ) -> Result<()> {
        ensure_path_parent(path).await?;
        let (mut file, status) = match upload_offset {
            None => (fs::File::create(path).await?, StatusCode::CREATED),
            Some(offset) if offset == size => (
                fs::OpenOptions::new().append(true).open(path).await?,
                StatusCode::NO_CONTENT,
            ),
            Some(offset) => {
                let mut file = fs::OpenOptions::new().write(true).open(path).await?;
                file.seek(SeekFrom::Start(offset)).await?;
                (file, StatusCode::NO_CONTENT)
            }
        };
        let stream = IncomingStream::new(req.into_body());

        let body_with_io_error = stream.map_err(io::Error::other);
        let body_reader = StreamReader::new(body_with_io_error);

        pin_mut!(body_reader);

        let ret = io::copy(&mut body_reader, &mut file).await;
        let size = fs::metadata(path)
            .await
            .map(|v| v.len())
            .unwrap_or_default();
        if ret.is_err() {
            if upload_offset.is_none() && size < RESUMABLE_UPLOAD_MIN_SIZE {
                let _ = tokio::fs::remove_file(&path).await;
            }
            ret?;
        }

        *res.status_mut() = status;

        Ok(())
    }

    async fn handle_delete(&self, path: &Path, is_dir: bool, res: &mut Response) -> Result<()> {
        match is_dir {
            true => fs::remove_dir_all(path).await?,
            false => fs::remove_file(path).await?,
        }

        status_no_content(res);
        Ok(())
    }

    async fn handle_ls_dir(
        &self,
        path: &Path,
        exist: bool,
        query_params: &HashMap<String, String>,
        head_only: bool,
        user: Option<String>,
        access_paths: AccessPaths,
        res: &mut Response,
    ) -> Result<()> {
        let mut paths = vec![];
        if !head_only && exist {
            paths = match self.list_dir(path, path, access_paths.clone()).await {
                Ok(paths) => paths,
                Err(_) => {
                    status_forbid(res);
                    return Ok(());
                }
            }
        };
        self.send_index(
            path,
            paths,
            exist,
            query_params,
            head_only,
            user,
            access_paths,
            res,
        )
    }

    async fn handle_search_dir(
        &self,
        path: &Path,
        query_params: &HashMap<String, String>,
        head_only: bool,
        user: Option<String>,
        access_paths: AccessPaths,
        res: &mut Response,
    ) -> Result<()> {
        let mut paths: Vec<PathItem> = vec![];
        let search = query_params
            .get("q")
            .ok_or_else(|| anyhow!("invalid q"))?
            .to_lowercase();
        if search.is_empty() {
            return self
                .handle_ls_dir(path, true, query_params, head_only, user, access_paths, res)
                .await;
        }

        if !head_only {
            let path_buf = path.to_path_buf();
            let hidden = Arc::new(self.args.hidden.to_vec());
            let search = search.clone();

            let search_paths = tokio::spawn(collect_dir_entries(
                access_paths.clone(),
                self.running.clone(),
                path_buf,
                hidden,
                self.args.allow_symlink,
                self.args.serve_path.clone(),
                move |x| get_file_name(x.path()).to_lowercase().contains(&search),
            ))
            .await?;

            for search_path in search_paths.into_iter() {
                if let Ok(Some(item)) = self.to_pathitem(search_path, path.to_path_buf()).await {
                    paths.push(item);
                }
            }
        }
        self.send_index(
            path,
            paths,
            true,
            query_params,
            head_only,
            user,
            access_paths,
            res,
        )
    }

    async fn handle_zip_dir(
        &self,
        path: &Path,
        head_only: bool,
        access_paths: AccessPaths,
        res: &mut Response,
    ) -> Result<()> {
        let (mut writer, reader) = tokio::io::duplex(BUF_SIZE);
        let filename = try_get_file_name(path)?;
        set_content_disposition(res, false, &format!("{filename}.zip"))?;
        res.headers_mut()
            .insert("content-type", HeaderValue::from_static("application/zip"));
        if head_only {
            return Ok(());
        }
        let path = path.to_owned();
        let hidden = self.args.hidden.clone();
        let running = self.running.clone();
        let compression = self.args.compress.to_compression();
        let follow_symlinks = self.args.allow_symlink;
        let serve_path = self.args.serve_path.clone();
        tokio::spawn(async move {
            if let Err(e) = zip_dir(
                &mut writer,
                &path,
                access_paths,
                &hidden,
                compression,
                follow_symlinks,
                serve_path,
                running,
            )
            .await
            {
                error!("Failed to zip {}, {e}", path.display());
            }
        });
        let reader_stream = ReaderStream::with_capacity(reader, BUF_SIZE);
        let stream_body = StreamBody::new(
            reader_stream
                .map_ok(Frame::data)
                .map_err(|err| anyhow!("{err}")),
        );
        let boxed_body = stream_body.boxed();
        *res.body_mut() = boxed_body;
        Ok(())
    }

    async fn handle_render_index(
        &self,
        path: &Path,
        query_params: &HashMap<String, String>,
        headers: &HeaderMap<HeaderValue>,
        head_only: bool,
        user: Option<String>,
        access_paths: AccessPaths,
        res: &mut Response,
    ) -> Result<()> {
        let index_path = path.join(INDEX_NAME);
        if fs::metadata(&index_path)
            .await
            .ok()
            .map(|v| v.is_file())
            .unwrap_or_default()
        {
            self.handle_send_file(&index_path, headers, head_only, res)
                .await?;
        } else if self.args.render_try_index {
            self.handle_ls_dir(path, true, query_params, head_only, user, access_paths, res)
                .await?;
        } else {
            self.handle_not_found(query_params, headers, head_only, res)
                .await?;
        }
        Ok(())
    }

    async fn handle_file_json(
        &self,
        path: &Path,
        head_only: bool,
        res: &mut Response,
    ) -> Result<()> {
        let pathitem = match self.to_pathitem(path, &self.args.serve_path).await? {
            Some(v) => v,
            None => {
                status_not_found(res);
                return Ok(());
            }
        };
        let output = serde_json::to_string_pretty(&pathitem)?;
        res.headers_mut()
            .typed_insert(ContentType::from(mime_guess::mime::APPLICATION_JSON));
        res.headers_mut()
            .typed_insert(ContentLength(output.len() as u64));
        if head_only {
            return Ok(());
        }
        *res.body_mut() = body_full(output);
        Ok(())
    }

    async fn handle_render_spa(
        &self,
        path: &Path,
        query_params: &HashMap<String, String>,
        headers: &HeaderMap<HeaderValue>,
        head_only: bool,
        res: &mut Response,
    ) -> Result<()> {
        if path.extension().is_none() {
            let path = self.args.serve_path.join(INDEX_NAME);
            self.handle_send_file(&path, headers, head_only, res)
                .await?;
        } else {
            self.handle_not_found(query_params, headers, head_only, res)
                .await?;
        }
        Ok(())
    }

    async fn handle_not_found(
        &self,
        query_params: &HashMap<String, String>,
        headers: &HeaderMap<HeaderValue>,
        head_only: bool,
        res: &mut Response,
    ) -> Result<()> {
        if let Some(error_page) = &self.args.error_page {
            if !has_query_flag(query_params, "noscript") {
                self.handle_send_file(error_page, headers, head_only, res)
                    .await?;
                *res.status_mut() = StatusCode::NOT_FOUND;
                return Ok(());
            }
        }
        status_not_found(res);
        Ok(())
    }

    /// 读取并解析 JSON 请求体（限制 4KB）
    async fn read_json_body<T: serde::de::DeserializeOwned>(req: Request) -> Result<T> {
        let stream = IncomingStream::new(req.into_body());
        let body_reader = StreamReader::new(stream.map_err(io::Error::other));
        pin_mut!(body_reader);
        let mut buf = Vec::new();
        body_reader.read_to_end(&mut buf).await?;
        if buf.len() > 4096 {
            return Err(anyhow!("payload too large"));
        }
        let payload = serde_json::from_slice(&buf)?;
        Ok(payload)
    }

    async fn handle_internal(
        &self,
        req_path: &str,
        headers: &HeaderMap<HeaderValue>,
        res: &mut Response,
    ) -> Result<bool> {
        if let Some(name) = req_path.strip_prefix(&self.assets_prefix) {
            match self.args.assets.as_ref() {
                Some(assets_path) => {
                    let path = assets_path.join(name);
                    if path.exists() {
                        self.handle_send_file(&path, headers, false, res).await?;
                    } else {
                        status_not_found(res);
                        return Ok(true);
                    }
                }
                None => match name {
                    "index.js" => {
                        *res.body_mut() = body_full(INDEX_JS);
                        res.headers_mut().insert(
                            "content-type",
                            HeaderValue::from_static("application/javascript; charset=UTF-8"),
                        );
                    }
                    "index.css" => {
                        *res.body_mut() = body_full(INDEX_CSS);
                        res.headers_mut().insert(
                            "content-type",
                            HeaderValue::from_static("text/css; charset=UTF-8"),
                        );
                    }
                    "favicon.ico" => {
                        *res.body_mut() = body_full(FAVICON_ICO);
                        res.headers_mut()
                            .insert("content-type", HeaderValue::from_static("image/x-icon"));
                    }
                    _ => {
                        status_not_found(res);
                    }
                },
            }
            res.headers_mut().insert(
                "cache-control",
                HeaderValue::from_static("public, max-age=31536000, immutable"),
            );
            res.headers_mut().insert(
                "x-content-type-options",
                HeaderValue::from_static("nosniff"),
            );
            Ok(true)
        } else if req_path == HEALTH_CHECK_PATH {
            res.headers_mut()
                .typed_insert(ContentType::from(mime_guess::mime::APPLICATION_JSON));

            *res.body_mut() = body_full(r#"{"status":"OK"}"#);
            Ok(true)
        } else {
            Ok(false)
        }
    }

    async fn handle_send_file(
        &self,
        path: &Path,
        headers: &HeaderMap<HeaderValue>,
        head_only: bool,
        res: &mut Response,
    ) -> Result<()> {
        let (file, meta) = tokio::join!(fs::File::open(path), fs::metadata(path),);
        let (mut file, meta) = (file?, meta?);
        let size = meta.len();
        let mut use_range = true;
        if let Some((etag, last_modified)) = extract_cache_headers(&meta) {
            if let Some(if_unmodified_since) = headers.typed_get::<IfUnmodifiedSince>() {
                if !if_unmodified_since.precondition_passes(last_modified.into()) {
                    *res.status_mut() = StatusCode::PRECONDITION_FAILED;
                    return Ok(());
                }
            }
            if let Some(if_match) = headers.typed_get::<IfMatch>() {
                if !if_match.precondition_passes(&etag) {
                    *res.status_mut() = StatusCode::PRECONDITION_FAILED;
                    return Ok(());
                }
            }
            if let Some(if_modified_since) = headers.typed_get::<IfModifiedSince>() {
                if !if_modified_since.is_modified(last_modified.into()) {
                    *res.status_mut() = StatusCode::NOT_MODIFIED;
                    return Ok(());
                }
            }
            if let Some(if_none_match) = headers.typed_get::<IfNoneMatch>() {
                if !if_none_match.precondition_passes(&etag) {
                    *res.status_mut() = StatusCode::NOT_MODIFIED;
                    return Ok(());
                }
            }

            res.headers_mut()
                .typed_insert(CacheControl::new().with_no_cache());
            res.headers_mut().typed_insert(last_modified);
            res.headers_mut().typed_insert(etag.clone());

            if headers.typed_get::<Range>().is_some() {
                use_range = headers
                    .typed_get::<IfRange>()
                    .map(|if_range| !if_range.is_modified(Some(&etag), Some(&last_modified)))
                    // Always be fresh if there is no validators
                    .unwrap_or(true);
            } else {
                use_range = false;
            }
        }

        let ranges = if use_range {
            headers.get(RANGE).map(|range| {
                range
                    .to_str()
                    .ok()
                    .and_then(|range| parse_range(range, size))
            })
        } else {
            None
        };

        res.headers_mut().insert(
            CONTENT_TYPE,
            HeaderValue::from_str(&get_content_type(path).await?)?,
        );

        let filename = try_get_file_name(path)?;
        set_content_disposition(res, true, filename)?;

        res.headers_mut().typed_insert(AcceptRanges::bytes());

        if let Some(ranges) = ranges {
            if let Some(ranges) = ranges {
                if ranges.len() == 1 {
                    let (start, end) = ranges[0];
                    file.seek(SeekFrom::Start(start)).await?;
                    let range_size = end - start + 1;
                    *res.status_mut() = StatusCode::PARTIAL_CONTENT;
                    let content_range = format!("bytes {start}-{end}/{size}");
                    res.headers_mut()
                        .insert(CONTENT_RANGE, content_range.parse()?);
                    res.headers_mut()
                        .insert(CONTENT_LENGTH, format!("{range_size}").parse()?);
                    if head_only {
                        return Ok(());
                    }

                    let stream_body = StreamBody::new(
                        LengthLimitedStream::new(file, range_size as usize)
                            .map_ok(Frame::data)
                            .map_err(|err| anyhow!("{err}")),
                    );
                    let boxed_body = stream_body.boxed();
                    *res.body_mut() = boxed_body;
                } else {
                    *res.status_mut() = StatusCode::PARTIAL_CONTENT;
                    let boundary = Uuid::new_v4();
                    let mut body = Vec::new();
                    let content_type = get_content_type(path).await?;
                    for (start, end) in ranges {
                        file.seek(SeekFrom::Start(start)).await?;
                        let range_size = end - start + 1;
                        let content_range = format!("bytes {start}-{end}/{size}");
                        let part_header = format!(
                            "--{boundary}\r\nContent-Type: {content_type}\r\nContent-Range: {content_range}\r\n\r\n",
                        );
                        body.extend_from_slice(part_header.as_bytes());
                        let mut buffer = vec![0; range_size as usize];
                        file.read_exact(&mut buffer).await?;
                        body.extend_from_slice(&buffer);
                        body.extend_from_slice(b"\r\n");
                    }
                    body.extend_from_slice(format!("--{boundary}--\r\n").as_bytes());
                    res.headers_mut().insert(
                        CONTENT_TYPE,
                        format!("multipart/byteranges; boundary={boundary}").parse()?,
                    );
                    res.headers_mut()
                        .insert(CONTENT_LENGTH, format!("{}", body.len()).parse()?);
                    if head_only {
                        return Ok(());
                    }
                    *res.body_mut() = body_full(body);
                }
            } else {
                *res.status_mut() = StatusCode::RANGE_NOT_SATISFIABLE;
                res.headers_mut()
                    .insert(CONTENT_RANGE, format!("bytes */{size}").parse()?);
            }
        } else {
            res.headers_mut()
                .insert(CONTENT_LENGTH, format!("{size}").parse()?);
            if head_only {
                return Ok(());
            }

            let reader_stream = ReaderStream::with_capacity(file, BUF_SIZE);
            let stream_body = StreamBody::new(
                reader_stream
                    .map_ok(Frame::data)
                    .map_err(|err| anyhow!("{err}")),
            );
            let boxed_body = stream_body.boxed();
            *res.body_mut() = boxed_body;
        }
        Ok(())
    }

    async fn handle_edit_file(
        &self,
        path: &Path,
        kind: DataKind,
        head_only: bool,
        user: Option<String>,
        res: &mut Response,
    ) -> Result<()> {
        let (file, meta) = tokio::join!(fs::File::open(path), fs::metadata(path),);
        let (file, meta) = (file?, meta?);
        let href = format!(
            "/{}",
            normalize_path(path.strip_prefix(&self.args.serve_path)?)
        );
        let mut buffer: Vec<u8> = vec![];
        file.take(1024).read_to_end(&mut buffer).await?;
        let editable =
            meta.len() <= EDITABLE_TEXT_MAX_SIZE && content_inspector::inspect(&buffer).is_text();
        let data = EditData {
            href,
            kind,
            uri_prefix: self.args.uri_prefix.clone(),
            allow_upload: self.args.allow_upload,
            allow_delete: self.args.allow_delete,
            auth: self.args.auth.has_users(),
            user,
            editable,
        };
        res.headers_mut()
            .typed_insert(ContentType::from(mime_guess::mime::TEXT_HTML_UTF_8));
        let index_data = STANDARD.encode(serde_json::to_string(&data)?);
        let output = self
            .html
            .replace(
                "__ASSETS_PREFIX__",
                &format!("{}{}", self.args.uri_prefix, self.assets_prefix),
            )
            .replace("__INDEX_DATA__", &index_data);
        res.headers_mut()
            .typed_insert(ContentLength(output.len() as u64));
        res.headers_mut()
            .typed_insert(CacheControl::new().with_no_cache());
        if head_only {
            return Ok(());
        }
        *res.body_mut() = body_full(output);
        Ok(())
    }

    async fn handle_hash_file(
        &self,
        path: &Path,
        head_only: bool,
        res: &mut Response,
    ) -> Result<()> {
        let output = sha256_file(path).await?;
        res.headers_mut()
            .typed_insert(ContentType::from(mime_guess::mime::TEXT_HTML_UTF_8));
        res.headers_mut()
            .typed_insert(ContentLength(output.len() as u64));
        if head_only {
            return Ok(());
        }
        *res.body_mut() = body_full(output);
        Ok(())
    }

    async fn handle_propfind_dir(
        &self,
        path: &Path,
        headers: &HeaderMap<HeaderValue>,
        access_paths: AccessPaths,
        res: &mut Response,
    ) -> Result<()> {
        let depth: u32 = match headers.get("depth") {
            Some(v) => match v.to_str().ok().and_then(|v| v.parse().ok()) {
                Some(0) => 0,
                Some(1) => 1,
                _ => {
                    status_bad_request(res, "Invalid depth: only 0 and 1 are allowed.");
                    return Ok(());
                }
            },
            None => 1,
        };
        let mut paths = match self.to_pathitem(path, &self.args.serve_path).await? {
            Some(v) => vec![v],
            None => vec![],
        };
        if depth == 1 {
            match self
                .list_dir(path, &self.args.serve_path, access_paths)
                .await
            {
                Ok(child) => paths.extend(child),
                Err(_) => {
                    status_forbid(res);
                    return Ok(());
                }
            }
        }
        let output = paths
            .iter()
            .map(|v| v.to_dav_xml(self.args.uri_prefix.as_str()))
            .fold(String::new(), |mut acc, v| {
                acc.push_str(&v);
                acc
            });
        res_multistatus(res, &output);
        Ok(())
    }

    async fn handle_propfind_file(&self, path: &Path, res: &mut Response) -> Result<()> {
        if let Some(pathitem) = self.to_pathitem(path, &self.args.serve_path).await? {
            res_multistatus(res, &pathitem.to_dav_xml(self.args.uri_prefix.as_str()));
        } else {
            status_not_found(res);
        }
        Ok(())
    }

    async fn handle_mkcol(&self, path: &Path, res: &mut Response) -> Result<()> {
        fs::create_dir_all(path).await?;
        *res.status_mut() = StatusCode::CREATED;
        Ok(())
    }

    async fn handle_copy(&self, path: &Path, req: &Request, res: &mut Response) -> Result<()> {
        let dest = match self.extract_dest(req, res) {
            Some(dest) => dest,
            None => {
                return Ok(());
            }
        };

        let meta = fs::symlink_metadata(path).await?;
        if meta.is_dir() {
            status_forbid(res);
            return Ok(());
        }

        ensure_path_parent(&dest).await?;

        if self.guard_root_contained(&dest).await {
            status_bad_request(res, "Invalid Destination");
            return Ok(());
        }

        if !self.check_dest(path, &dest, true, res).await? {
            return Ok(());
        }

        fs::copy(path, &dest).await?;

        status_no_content(res);
        Ok(())
    }

    async fn handle_move(&self, path: &Path, req: &Request, res: &mut Response) -> Result<()> {
        let dest = match self.extract_dest(req, res) {
            Some(dest) => dest,
            None => {
                return Ok(());
            }
        };

        ensure_path_parent(&dest).await?;

        if self.guard_root_contained(&dest).await {
            status_bad_request(res, "Invalid Destination");
            return Ok(());
        }

        if !self.check_dest(path, &dest, false, res).await? {
            return Ok(());
        }

        fs::rename(path, &dest).await?;

        status_no_content(res);
        Ok(())
    }

    async fn handle_lock(&self, req_path: &str, auth: bool, res: &mut Response) -> Result<()> {
        let token = if auth {
            format!("opaquelocktoken:{}", Uuid::new_v4())
        } else {
            Utc::now().timestamp().to_string()
        };

        res.headers_mut().insert(
            "content-type",
            HeaderValue::from_static("application/xml; charset=utf-8"),
        );
        res.headers_mut()
            .insert("lock-token", format!("<{token}>").parse()?);

        *res.body_mut() = body_full(format!(
            r#"<?xml version="1.0" encoding="utf-8"?>
<D:prop xmlns:D="DAV:"><D:lockdiscovery><D:activelock>
<D:locktoken><D:href>{token}</D:href></D:locktoken>
<D:lockroot><D:href>{req_path}</D:href></D:lockroot>
</D:activelock></D:lockdiscovery></D:prop>"#
        ));
        Ok(())
    }

    async fn handle_proppatch(&self, req_path: &str, res: &mut Response) -> Result<()> {
        let output = format!(
            r#"<D:response>
<D:href>{req_path}</D:href>
<D:propstat>
<D:prop>
</D:prop>
<D:status>HTTP/1.1 403 Forbidden</D:status>
</D:propstat>
</D:response>"#
        );
        res_multistatus(res, &output);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn send_index(
        &self,
        path: &Path,
        mut paths: Vec<PathItem>,
        exist: bool,
        query_params: &HashMap<String, String>,
        head_only: bool,
        user: Option<String>,
        access_paths: AccessPaths,
        res: &mut Response,
    ) -> Result<()> {
        if let Some(sort) = query_params.get("sort") {
            if sort == "name" {
                paths.sort_by(|v1, v2| v1.sort_by_name(v2))
            } else if sort == "mtime" {
                paths.sort_by(|v1, v2| v1.sort_by_mtime(v2))
            } else if sort == "size" {
                paths.sort_by(|v1, v2| v1.sort_by_size(v2))
            }
            if query_params
                .get("order")
                .map(|v| v == "desc")
                .unwrap_or_default()
            {
                paths.reverse()
            }
        } else {
            paths.sort_by(|v1, v2| v1.sort_by_name(v2))
        }
        if has_query_flag(query_params, "simple") {
            let output = paths
                .into_iter()
                .map(|v| {
                    let displayname = escape_str_pcdata(&v.name);
                    if v.is_dir() {
                        format!("{}/\n", displayname)
                    } else {
                        format!("{}\n", displayname)
                    }
                })
                .collect::<Vec<String>>()
                .join("");
            res.headers_mut()
                .typed_insert(ContentType::from(mime_guess::mime::TEXT_HTML_UTF_8));
            res.headers_mut()
                .typed_insert(ContentLength(output.len() as u64));
            *res.body_mut() = body_full(output);
            if head_only {
                return Ok(());
            }
            return Ok(());
        }
        let href = format!(
            "/{}",
            normalize_path(path.strip_prefix(&self.args.serve_path)?)
        );
        let readwrite = access_paths.perm().readwrite();
        // send_index 不是异步函数，这里直接扫描目录
        let (quota_used, quota_limit) = match &self.scope {
            Some(scope) => (Some(usage_of(&self.args.serve_path)), Some(scope.quota)),
            None => (None, None),
        };
        let data = IndexData {
            kind: DataKind::Index,
            quota_used,
            quota_limit,
            is_admin: self.scope.is_none(),
            href,
            uri_prefix: self.args.uri_prefix.clone(),
            allow_upload: self.args.allow_upload && readwrite,
            allow_delete: self.args.allow_delete && readwrite,
            allow_search: self.args.allow_search,
            allow_archive: self.args.allow_archive,
            dir_exists: exist,
            auth: self.args.auth.has_users(),
            user,
            paths,
            public_only: false,
            anonymous_scope: "none".to_string(),
            allow_direct_file_access: false,
            serve_path: self.args.serve_path.display().to_string(),
            version: env!("CARGO_PKG_VERSION").to_string(),
        };
        let output = if has_query_flag(query_params, "json") {
            res.headers_mut()
                .typed_insert(ContentType::from(mime_guess::mime::APPLICATION_JSON));
            serde_json::to_string_pretty(&data)?
        } else if has_query_flag(query_params, "noscript") {
            res.headers_mut()
                .typed_insert(ContentType::from(mime_guess::mime::TEXT_HTML_UTF_8));
            generate_noscript_html(&data)?
        } else {
            res.headers_mut()
                .typed_insert(ContentType::from(mime_guess::mime::TEXT_HTML_UTF_8));

            let index_data = STANDARD.encode(serde_json::to_string(&data)?);
            self.html
                .replace(
                    "__ASSETS_PREFIX__",
                    &format!("{}{}", self.args.uri_prefix, self.assets_prefix),
                )
                .replace("__INDEX_DATA__", &index_data)
        };
        res.headers_mut()
            .typed_insert(ContentLength(output.len() as u64));
        res.headers_mut()
            .typed_insert(CacheControl::new().with_no_cache());
        res.headers_mut().insert(
            "x-content-type-options",
            HeaderValue::from_static("nosniff"),
        );
        if head_only {
            return Ok(());
        }
        *res.body_mut() = body_full(output);
        Ok(())
    }

    fn auth_reject(&self, res: &mut Response) -> Result<()> {
        set_webdav_headers(res);

        www_authenticate(res, &self.args)?;
        *res.status_mut() = StatusCode::UNAUTHORIZED;
        Ok(())
    }

    async fn guard_root_contained(&self, path: &Path) -> bool {
        if self.args.allow_symlink {
            return false;
        }
        let path = if !fs::try_exists(path).await.unwrap_or_default() {
            match path.parent() {
                Some(parent) => parent.to_path_buf(),
                None => return true,
            }
        } else {
            path.to_path_buf()
        };
        !self.is_root_contained(path.as_path()).await
    }

    async fn is_root_contained(&self, path: &Path) -> bool {
        fs::canonicalize(path)
            .await
            .ok()
            .map(|v| v.starts_with(&self.args.serve_path))
            .unwrap_or_default()
    }

    fn extract_dest(&self, req: &Request, res: &mut Response) -> Option<PathBuf> {
        let headers = req.headers();
        let dest_path = match self
            .extract_destination_header(headers)
            .and_then(|dest| self.resolve_path(&dest))
        {
            Some(dest) => dest,
            None => {
                status_bad_request(res, "Invalid Destination");
                return None;
            }
        };

        let authorization = headers.get(AUTHORIZATION);
        // A cookie session has no header; the source was already authorized.
        if authorization.is_none() {
            return self.join_path(&dest_path);
        }
        let guard = self
            .args
            .auth
            .guard(&dest_path, req.method(), authorization, None, false);

        match guard {
            (_, Some(_)) => {}
            _ => {
                status_forbid(res);
                return None;
            }
        };

        let dest = match self.join_path(&dest_path) {
            Some(dest) => dest,
            None => {
                *res.status_mut() = StatusCode::BAD_REQUEST;
                return None;
            }
        };

        Some(dest)
    }

    fn extract_destination_header(&self, headers: &HeaderMap<HeaderValue>) -> Option<String> {
        let dest = headers.get("Destination")?.to_str().ok()?;
        let uri: Uri = dest.parse().ok()?;
        Some(uri.path().to_string())
    }

    fn resolve_path(&self, path: &str) -> Option<String> {
        let path = decode_uri(path)?;
        let path = path.trim_matches('/');
        let mut parts = vec![];
        for comp in Path::new(path).components() {
            if let Component::Normal(v) = comp {
                let v = v.to_string_lossy();
                if cfg!(windows) {
                    let chars: Vec<char> = v.chars().collect();
                    if chars.len() == 2 && chars[1] == ':' && chars[0].is_ascii_alphabetic() {
                        return None;
                    }
                }
                parts.push(v);
            } else {
                return None;
            }
        }
        let new_path = parts.join("/");
        let path_prefix = self.args.path_prefix.as_str();
        if path_prefix.is_empty() {
            return Some(new_path);
        }
        new_path
            .strip_prefix(path_prefix.trim_start_matches('/'))
            .map(|v| v.trim_matches('/').to_string())
    }

    fn join_path(&self, path: &str) -> Option<PathBuf> {
        if path.is_empty() {
            return Some(self.args.serve_path.clone());
        }
        let path = if cfg!(windows) {
            path.replace('/', "\\")
        } else {
            path.to_string()
        };
        Some(self.args.serve_path.join(path))
    }

    async fn list_dir(
        &self,
        entry_path: &Path,
        base_path: &Path,
        access_paths: AccessPaths,
    ) -> Result<Vec<PathItem>> {
        let mut paths: Vec<PathItem> = vec![];
        if access_paths.perm().indexonly() {
            for name in access_paths.child_names() {
                let entry_path = entry_path.join(name);
                self.add_pathitem(&mut paths, base_path, &entry_path).await;
            }
        } else {
            let mut rd = fs::read_dir(entry_path).await?;
            while let Ok(Some(entry)) = rd.next_entry().await {
                let entry_path = entry.path();
                self.add_pathitem(&mut paths, base_path, &entry_path).await;
            }
        }
        Ok(paths)
    }

    async fn add_pathitem(&self, paths: &mut Vec<PathItem>, base_path: &Path, entry_path: &Path) {
        let base_name = get_file_name(entry_path);
        if let Ok(Some(item)) = self.to_pathitem(entry_path, base_path).await {
            if is_hidden(&self.args.hidden, base_name, item.is_dir()) {
                return;
            }
            paths.push(item);
        }
    }

    async fn to_pathitem<P: AsRef<Path>>(&self, path: P, base_path: P) -> Result<Option<PathItem>> {
        let path = path.as_ref();
        let (meta, meta2) = tokio::join!(fs::metadata(&path), fs::symlink_metadata(&path));
        let (meta, meta2) = (meta?, meta2?);
        let is_symlink = meta2.is_symlink();
        if !self.args.allow_symlink && is_symlink && !self.is_root_contained(path).await {
            return Ok(None);
        }
        let is_dir = meta.is_dir();
        let path_type = match (is_symlink, is_dir) {
            (true, true) => PathType::SymlinkDir,
            (false, true) => PathType::Dir,
            (true, false) => PathType::SymlinkFile,
            (false, false) => PathType::File,
        };
        let mtime = match meta.modified().ok().or_else(|| meta.created().ok()) {
            Some(v) => to_timestamp(&v),
            None => 0,
        };
        let size = match path_type {
            PathType::Dir | PathType::SymlinkDir => {
                let mut count = 0;
                let mut entries = tokio::fs::read_dir(&path).await?;
                while let Some(entry) = entries.next_entry().await? {
                    let entry_path = entry.path();
                    let base_name = get_file_name(&entry_path);
                    let is_dir = entry
                        .file_type()
                        .await
                        .map(|v| v.is_dir())
                        .unwrap_or_default();
                    if is_hidden(&self.args.hidden, base_name, is_dir) {
                        continue;
                    }
                    count += 1;
                    if count >= MAX_SUBPATHS_COUNT {
                        break;
                    }
                }
                count
            }
            PathType::File | PathType::SymlinkFile => meta.len(),
        };
        let rel_path = path.strip_prefix(base_path)?;
        let name = normalize_path(rel_path);
        Ok(Some(PathItem {
            path_type,
            name,
            mtime,
            size,
        }))
    }
}

#[derive(Debug, Serialize, PartialEq)]
pub enum DataKind {
    Index,
    Edit,
    View,
    Settings,
}

#[derive(Debug, Serialize)]
pub struct IndexData {
    pub href: String,
    pub kind: DataKind,
    pub uri_prefix: String,
    pub allow_upload: bool,
    pub allow_delete: bool,
    pub allow_search: bool,
    pub allow_archive: bool,
    pub dir_exists: bool,
    pub auth: bool,
    pub user: Option<String>,
    pub paths: Vec<PathItem>,
    /// 是否处于「匿名仅可访问部分子目录」模式（前端据此引导匿名访客）
    pub public_only: bool,
    /// 当前访客可见范围：all | public | none
    pub anonymous_scope: String,
    /// 是否允许匿名直链读取文件
    pub allow_direct_file_access: bool,
    /// 服务目录与版本（设置页展示）
    pub serve_path: String,
    pub version: String,
    pub is_admin: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub quota_used: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub quota_limit: Option<u64>,
}

#[derive(Debug, Serialize, Eq, PartialEq, Ord, PartialOrd)]
pub struct PathItem {
    pub path_type: PathType,
    pub name: String,
    pub mtime: u64,
    pub size: u64,
}

impl PathItem {
    pub fn is_dir(&self) -> bool {
        self.path_type == PathType::Dir || self.path_type == PathType::SymlinkDir
    }

    pub fn to_dav_xml(&self, prefix: &str) -> String {
        let mtime = match Utc.timestamp_millis_opt(self.mtime as i64) {
            LocalResult::Single(v) => format!("{}", v.format("%a, %d %b %Y %H:%M:%S GMT")),
            _ => String::new(),
        };
        let mut href = encode_uri(&format!("{}{}", prefix, self.name));
        if self.is_dir() && !href.ends_with('/') {
            href.push('/');
        }
        let displayname = escape_str_pcdata(self.base_name());
        match self.path_type {
            PathType::Dir | PathType::SymlinkDir => format!(
                r#"<D:response>
<D:href>{href}</D:href>
<D:propstat>
<D:prop>
<D:displayname>{displayname}</D:displayname>
<D:getlastmodified>{mtime}</D:getlastmodified>
<D:resourcetype><D:collection/></D:resourcetype>
</D:prop>
<D:status>HTTP/1.1 200 OK</D:status>
</D:propstat>
</D:response>"#
            ),
            PathType::File | PathType::SymlinkFile => format!(
                r#"<D:response>
<D:href>{href}</D:href>
<D:propstat>
<D:prop>
<D:displayname>{displayname}</D:displayname>
<D:getcontentlength>{}</D:getcontentlength>
<D:getlastmodified>{mtime}</D:getlastmodified>
<D:resourcetype></D:resourcetype>
</D:prop>
<D:status>HTTP/1.1 200 OK</D:status>
</D:propstat>
</D:response>"#,
                self.size
            ),
        }
    }

    pub fn base_name(&self) -> &str {
        self.name.split('/').next_back().unwrap_or_default()
    }

    pub fn sort_by_name(&self, other: &Self) -> Ordering {
        match self.path_type.cmp(&other.path_type) {
            Ordering::Equal => {
                alphanumeric_sort::compare_str(self.name.to_lowercase(), other.name.to_lowercase())
            }
            v => v,
        }
    }

    pub fn sort_by_mtime(&self, other: &Self) -> Ordering {
        match self.path_type.cmp(&other.path_type) {
            Ordering::Equal => self.mtime.cmp(&other.mtime),
            v => v,
        }
    }

    pub fn sort_by_size(&self, other: &Self) -> Ordering {
        match self.path_type.cmp(&other.path_type) {
            Ordering::Equal => self.size.cmp(&other.size),
            v => v,
        }
    }
}

#[derive(Debug, Serialize, Clone, Copy, Eq, PartialEq)]
pub enum PathType {
    Dir,
    SymlinkDir,
    File,
    SymlinkFile,
}

impl PathType {
    pub fn is_dir(&self) -> bool {
        matches!(self, Self::Dir | Self::SymlinkDir)
    }
}

impl Ord for PathType {
    fn cmp(&self, other: &Self) -> Ordering {
        let to_value = |t: &Self| -> u8 {
            if matches!(t, Self::Dir | Self::SymlinkDir) {
                0
            } else {
                1
            }
        };
        to_value(self).cmp(&to_value(other))
    }
}
impl PartialOrd for PathType {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Serialize)]
struct EditData {
    href: String,
    kind: DataKind,
    uri_prefix: String,
    allow_upload: bool,
    allow_delete: bool,
    auth: bool,
    user: Option<String>,
    editable: bool,
}

fn to_timestamp(time: &SystemTime) -> u64 {
    time.duration_since(SystemTime::UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis() as u64
}

fn normalize_path<P: AsRef<Path>>(path: P) -> String {
    let path = path.as_ref().to_str().unwrap_or_default();
    if cfg!(windows) {
        path.replace('\\', "/")
    } else {
        path.to_string()
    }
}

async fn ensure_path_parent(path: &Path) -> Result<()> {
    if let Some(parent) = path.parent() {
        if fs::symlink_metadata(parent).await.is_err() {
            fs::create_dir_all(&parent).await?;
        }
    }
    Ok(())
}

fn add_cors(res: &mut Response) {
    res.headers_mut()
        .typed_insert(AccessControlAllowOrigin::ANY);
    res.headers_mut()
        .typed_insert(AccessControlAllowCredentials);
    res.headers_mut().insert(
        "Access-Control-Allow-Methods",
        HeaderValue::from_static("*"),
    );
    res.headers_mut().insert(
        "Access-Control-Allow-Headers",
        HeaderValue::from_static("Authorization,*"),
    );
    res.headers_mut().insert(
        "Access-Control-Expose-Headers",
        HeaderValue::from_static("Authorization,*"),
    );
}

fn res_multistatus(res: &mut Response, content: &str) {
    *res.status_mut() = StatusCode::MULTI_STATUS;
    res.headers_mut().insert(
        "content-type",
        HeaderValue::from_static("application/xml; charset=utf-8"),
    );
    *res.body_mut() = body_full(format!(
        r#"<?xml version="1.0" encoding="utf-8" ?>
<D:multistatus xmlns:D="DAV:">
{content}
</D:multistatus>"#,
    ));
}

async fn zip_dir<W: AsyncWrite + Unpin>(
    writer: &mut W,
    dir: &Path,
    access_paths: AccessPaths,
    hidden: &[String],
    compression: Compression,
    follow_symlinks: bool,
    serve_path: PathBuf,
    running: Arc<AtomicBool>,
) -> Result<()> {
    let mut writer = ZipFileWriter::with_tokio(writer);
    let hidden = Arc::new(hidden.to_vec());
    let zip_paths = tokio::task::spawn(collect_dir_entries(
        access_paths,
        running,
        dir.to_path_buf(),
        hidden,
        follow_symlinks,
        serve_path,
        move |x| x.path().symlink_metadata().is_ok() && x.file_type().is_file(),
    ))
    .await?;
    for zip_path in zip_paths.into_iter() {
        let filename = match zip_path
            .strip_prefix(dir)
            .ok()
            .and_then(|v| v.to_str())
            .map(|v| v.replace(MAIN_SEPARATOR, "/"))
        {
            Some(v) => v,
            None => continue,
        };
        let (datetime, mode) = get_file_mtime_and_mode(&zip_path).await?;
        let builder = ZipEntryBuilder::new(filename.into(), compression)
            .unix_permissions(mode)
            .last_modification_date(ZipDateTime::from_chrono(&datetime));
        let mut file = File::open(&zip_path).await?;
        let mut file_writer = writer.write_entry_stream(builder).await?.compat_write();
        io::copy(&mut file, &mut file_writer).await?;
        file_writer.into_inner().close().await?;
    }
    writer.close().await?;
    Ok(())
}

fn extract_cache_headers(meta: &Metadata) -> Option<(ETag, LastModified)> {
    let mtime = meta.modified().ok().or_else(|| meta.created().ok())?;
    let timestamp = to_timestamp(&mtime);
    let size = meta.len();
    let etag = format!(r#""{timestamp}-{size}""#).parse::<ETag>().ok()?;
    let last_modified = LastModified::from(mtime);
    Some((etag, last_modified))
}

/// 判断是否为浏览器发起的请求（页面导航、子资源加载、fetch/XHR 都会带 `Sec-Fetch-*`）。
///
/// WebDAV 客户端、curl、rclone 等不会带这些头，据此区分可保证原生认证不受影响。
fn is_browser_request(headers: &hyper::HeaderMap) -> bool {
    headers.contains_key("sec-fetch-mode")
        || headers.contains_key("sec-fetch-dest")
        || headers
            .get("user-agent")
            .and_then(|v| v.to_str().ok())
            .is_some_and(|v| v.starts_with("Mozilla/"))
}

/// 判断是否为浏览器发起的页面导航或子资源加载请求。
///
/// 浏览器在导航（document）和加载图片/脚本/样式/iframe 等子资源时会带上 `Sec-Fetch-Dest`，
/// 这类请求无法附带 `Authorization` 头，若服务器回复 401 挑战，浏览器会弹出原生登录框。
/// 前端 `fetch`/`XMLHttpRequest` 的值为 `empty`，不在返回之列（保留 401 以便前端提示登录）。
fn is_browser_navigation(headers: &hyper::HeaderMap) -> bool {
    matches!(
        headers.get("sec-fetch-dest").and_then(|v| v.to_str().ok()),
        Some("document")
            | Some("image")
            | Some("script")
            | Some("style")
            | Some("font")
            | Some("iframe")
            | Some("frame")
            | Some("audio")
            | Some("video")
            | Some("object")
            | Some("embed")
            | Some("manifest")
            | Some("track")
    )
}

fn status_forbid(res: &mut Response) {
    *res.status_mut() = StatusCode::FORBIDDEN;
    *res.body_mut() = body_full("Forbidden");
}

fn status_not_found(res: &mut Response) {
    *res.status_mut() = StatusCode::NOT_FOUND;
    *res.body_mut() = body_full("Not Found");
}

fn status_no_content(res: &mut Response) {
    *res.status_mut() = StatusCode::NO_CONTENT;
}

fn status_bad_request(res: &mut Response, body: &str) {
    *res.status_mut() = StatusCode::BAD_REQUEST;
    if !body.is_empty() {
        *res.body_mut() = body_full(body.to_string());
    }
}

fn set_content_disposition(res: &mut Response, inline: bool, filename: &str) -> Result<()> {
    let kind = if inline { "inline" } else { "attachment" };
    let filename: String = filename
        .chars()
        .map(|ch| {
            if ch.is_ascii_control() && ch != '\t' {
                ' '
            } else {
                ch
            }
        })
        .collect();
    let value = if filename.is_ascii() {
        HeaderValue::from_str(&format!("{kind}; filename=\"{filename}\"",))?
    } else {
        HeaderValue::from_str(&format!(
            "{kind}; filename=\"{}\"; filename*=UTF-8''{}",
            filename,
            encode_uri(&filename),
        ))?
    };
    res.headers_mut().insert(CONTENT_DISPOSITION, value);
    Ok(())
}

/// 从 Cookie 请求头里取出指定名称的值
fn extract_cookie(cookies: &str, name: &str) -> Option<String> {
    cookies.split(';').find_map(|part| {
        let (key, value) = part.trim().split_once('=')?;
        (key.trim() == name).then(|| value.trim().to_string())
    })
}

fn is_hidden(hidden: &[String], file_name: &str, is_dir: bool) -> bool {
    hidden.iter().any(|v| {
        if is_dir {
            if let Some(x) = v.strip_suffix('/') {
                return glob(x, file_name);
            }
        }
        glob(v, file_name)
    })
}

fn set_webdav_headers(res: &mut Response) {
    res.headers_mut().insert(
        "Allow",
        HeaderValue::from_static(
            "GET,HEAD,PUT,OPTIONS,DELETE,PATCH,PROPFIND,COPY,MOVE,CHECKAUTH,LOGOUT",
        ),
    );
    res.headers_mut()
        .insert("DAV", HeaderValue::from_static("1, 2, 3"));
}

async fn get_content_type(path: &Path) -> Result<String> {
    let mut buffer: Vec<u8> = vec![];
    fs::File::open(path)
        .await?
        .take(1024)
        .read_to_end(&mut buffer)
        .await?;
    let mime = mime_guess::from_path(path).first();
    let is_text = content_inspector::inspect(&buffer).is_text();
    let content_type = if is_text {
        let mut detector = chardetng::EncodingDetector::new(chardetng::Iso2022JpDetection::Allow);
        detector.feed(&buffer, buffer.len() < 1024);
        let enc = detector.guess(None, chardetng::Utf8Detection::Allow);
        let charset = format!("; charset={}", enc.name());
        match mime {
            Some(m) => format!("{m}{charset}"),
            None => format!("text/plain{charset}"),
        }
    } else {
        match mime {
            Some(m) => m.to_string(),
            None => "application/octet-stream".into(),
        }
    };
    Ok(content_type)
}

fn parse_upload_offset(headers: &HeaderMap<HeaderValue>, size: u64) -> Result<Option<u64>> {
    let value = match headers.get("x-update-range") {
        Some(v) => v,
        None => return Ok(None),
    };
    let err = || anyhow!("Invalid X-Update-Range Header");
    let value = value.to_str().map_err(|_| err())?;
    if value == "append" {
        return Ok(Some(size));
    }
    // use the first range
    let ranges = parse_range(value, size).ok_or_else(err)?;
    let (start, _) = ranges.first().ok_or_else(err)?;
    Ok(Some(*start))
}

async fn sha256_file(path: &Path) -> Result<String> {
    let mut file = fs::File::open(path).await?;
    let mut hasher = Sha256::new();
    let mut buffer = [0u8; 8192];

    loop {
        let bytes_read = file.read(&mut buffer).await?;
        if bytes_read == 0 {
            break;
        }
        hasher.update(&buffer[..bytes_read]);
    }

    let result = hasher.finalize();
    Ok(hex::encode(result))
}

fn has_query_flag(query_params: &HashMap<String, String>, name: &str) -> bool {
    query_params
        .get(name)
        .map(|v| v.is_empty())
        .unwrap_or_default()
}

async fn collect_dir_entries<F>(
    access_paths: AccessPaths,
    running: Arc<AtomicBool>,
    path: PathBuf,
    hidden: Arc<Vec<String>>,
    follow_symlinks: bool,
    serve_path: PathBuf,
    include_entry: F,
) -> Vec<PathBuf>
where
    F: Fn(&DirEntry) -> bool,
{
    let mut paths: Vec<PathBuf> = vec![];
    for dir in access_paths.entry_paths(&path) {
        let mut it = WalkDir::new(&dir).follow_links(true).into_iter();
        it.next();
        while let Some(entry) = it.next() {
            if !running.load(atomic::Ordering::SeqCst) {
                break;
            }
            let entry = match entry {
                Ok(v) => v,
                Err(_) => continue,
            };
            let entry_path = entry.path();
            let base_name = get_file_name(entry_path);
            let is_dir = entry.file_type().is_dir();
            if is_hidden(&hidden, base_name, is_dir) {
                if is_dir {
                    it.skip_current_dir();
                }
                continue;
            }

            if !follow_symlinks
                && !fs::canonicalize(entry_path)
                    .await
                    .ok()
                    .map(|v| v.starts_with(&serve_path))
                    .unwrap_or_default()
            {
                // We walked outside the server's root. This could only have
                // happened if we followed a symlink, and hence we only allow it
                // if allow_symlink is enabled, otherwise we skip this entry.
                if is_dir {
                    it.skip_current_dir();
                }
                continue;
            }
            if !include_entry(&entry) {
                continue;
            }
            paths.push(entry_path.to_path_buf());
        }
    }
    paths
}

async fn dir_usage(root: PathBuf) -> Result<u64> {
    let used = tokio::task::spawn_blocking(move || {
        WalkDir::new(root)
            .into_iter()
            .filter_map(|v| v.ok())
            .filter(|v| v.file_type().is_file())
            .filter_map(|v| v.metadata().ok())
            .fold(0u64, |acc, v| acc.saturating_add(v.len()))
    })
    .await?;
    Ok(used)
}

fn usage_of(root: &Path) -> u64 {
    WalkDir::new(root)
        .into_iter()
        .filter_map(|v| v.ok())
        .filter(|v| v.file_type().is_file())
        .filter_map(|v| v.metadata().ok())
        .fold(0u64, |acc, v| acc.saturating_add(v.len()))
}

fn reject(res: &mut Response, status: StatusCode, code: &'static str, message: &str) {
    *res.status_mut() = status;
    // The request body may be unread.
    res.headers_mut()
        .insert(CONNECTION, HeaderValue::from_static("close"));
    res.headers_mut()
        .insert("x-dufs-error-code", HeaderValue::from_static(code));
    *res.body_mut() = body_full(message.to_string());
}

fn reject_type(res: &mut Response) {
    reject(
        res,
        StatusCode::UNSUPPORTED_MEDIA_TYPE,
        "unsupported-type",
        &format!("Only {} files are allowed", ALLOWED_EXTENSIONS.join(", ")),
    );
}

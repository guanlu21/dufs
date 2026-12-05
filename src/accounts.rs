//! Persistent accounts of the `--user-scope` mode, managed by the admin panel.

use crate::scope::{is_valid_user_name, parse_size, DEFAULT_QUOTA};

use anyhow::{anyhow, bail, Context, Result};
use serde::{Deserialize, Serialize};
use sha_crypt::{PasswordHasher, ShaCrypt};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;
use uuid::Uuid;

const MIN_PASSWORD_LEN: usize = 6;

/// A direct link to one file, switched on by its owner.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Share {
    /// Relative to the owner's root.
    pub path: String,
    /// Unix time in milliseconds, 0 means never.
    pub expires: u64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Account {
    /// SHA-512 crypt hash (`$6$...`).
    pub password: String,
    #[serde(default)]
    pub admin: bool,
    #[serde(default)]
    pub readonly: bool,
    #[serde(default = "default_quota")]
    pub quota: u64,
    /// Signs this account's share links; replacing it revokes all of them.
    #[serde(default = "new_share_key")]
    pub share_key: String,
    /// Direct links by their id.
    #[serde(default)]
    pub shares: BTreeMap<String, Share>,
}

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct Accounts {
    pub users: BTreeMap<String, Account>,
}

/// A change requested through the admin panel.
#[derive(Debug, Deserialize)]
#[serde(tag = "action", rename_all = "lowercase")]
pub enum Change {
    Create {
        name: String,
        password: String,
        #[serde(default)]
        admin: bool,
        #[serde(default)]
        readonly: bool,
        quota: Option<String>,
    },
    Update {
        name: String,
        password: Option<String>,
        admin: Option<bool>,
        readonly: Option<bool>,
        quota: Option<String>,
    },
    Delete {
        name: String,
    },
    Revoke {
        name: String,
    },
}

pub fn default_quota() -> u64 {
    DEFAULT_QUOTA
}

pub fn new_share_key() -> String {
    Uuid::new_v4().to_string()
}

fn check_password(password: &str) -> Result<()> {
    if password.chars().count() < MIN_PASSWORD_LEN {
        bail!("Password needs at least {MIN_PASSWORD_LEN} characters");
    }
    if password.starts_with("$6$") {
        bail!("Password must not start with `$6$`");
    }
    Ok(())
}

pub fn hash_password(password: &str) -> Result<String> {
    let salt = Uuid::new_v4().simple().to_string();
    ShaCrypt::SHA512
        .hash_password_with_salt(password.as_bytes(), salt.as_bytes())
        .map(|v| v.to_string())
        .map_err(|_| anyhow!("Failed to hash password"))
}

fn parse_quota(value: &str) -> Result<u64> {
    parse_size(value).with_context(|| format!("Invalid quota `{value}`"))
}

impl Accounts {
    pub fn load(path: &Path) -> Result<Self> {
        let data = std::fs::read(path)
            .with_context(|| format!("Failed to read user db `{}`", path.display()))?;
        let accounts: Self = serde_json::from_slice(&data)
            .with_context(|| format!("Invalid user db `{}`", path.display()))?;
        accounts.validate()?;
        Ok(accounts)
    }

    /// Atomically replace the file, readable by the owner only.
    pub fn save(&self, path: &Path) -> Result<()> {
        let tmp = path.with_extension("tmp");
        let mut options = std::fs::OpenOptions::new();
        options.write(true).create(true).truncate(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut file = options.open(&tmp)?;
        file.write_all(&serde_json::to_vec_pretty(self)?)?;
        file.sync_all()?;
        drop(file);
        std::fs::rename(&tmp, path)?;
        Ok(())
    }

    pub fn validate(&self) -> Result<()> {
        let mut seen = std::collections::HashSet::new();
        for name in self.users.keys() {
            if !is_valid_user_name(name) {
                bail!("User name `{name}` can't be used as a directory name");
            }
            // Some filesystems ignore case, which would merge two scopes.
            if !seen.insert(name.to_lowercase()) {
                bail!("User names must differ by more than letter case: `{name}`");
            }
        }
        if !self.users.values().any(|v| v.admin) {
            bail!("At least one admin is required");
        }
        Ok(())
    }

    /// Apply a change requested by the admin `actor`. On error `self` may be
    /// partially modified, so apply to a copy.
    pub fn apply(&mut self, change: Change, actor: &str, quota: u64) -> Result<()> {
        match change {
            Change::Create {
                name,
                password,
                admin,
                readonly,
                quota: size,
            } => {
                if self.users.contains_key(&name) {
                    bail!("User `{name}` already exists");
                }
                check_password(&password)?;
                let quota = match size.as_deref().filter(|v| !v.is_empty()) {
                    Some(v) => parse_quota(v)?,
                    None => quota,
                };
                let account = Account {
                    password: hash_password(&password)?,
                    admin,
                    readonly: readonly && !admin,
                    quota,
                    share_key: new_share_key(),
                    shares: BTreeMap::new(),
                };
                self.users.insert(name, account);
            }
            Change::Update {
                name,
                password,
                admin,
                readonly,
                quota,
            } => {
                if name == actor && admin == Some(false) {
                    bail!("You can't remove your own admin role");
                }
                let account = self.get_mut(&name)?;
                if let Some(password) = password.filter(|v| !v.is_empty()) {
                    check_password(&password)?;
                    account.password = hash_password(&password)?;
                    account.share_key = new_share_key();
                }
                if let Some(admin) = admin {
                    // The root of the account changes, so would the links.
                    if account.admin != admin {
                        account.shares.clear();
                    }
                    account.admin = admin;
                }
                if let Some(readonly) = readonly {
                    account.readonly = readonly;
                }
                if account.admin {
                    account.readonly = false;
                }
                if let Some(quota) = quota.filter(|v| !v.is_empty()) {
                    account.quota = parse_quota(&quota)?;
                }
            }
            Change::Delete { name } => {
                if name == actor {
                    bail!("You can't delete yourself");
                }
                self.users
                    .remove(&name)
                    .ok_or_else(|| anyhow!("Unknown user `{name}`"))?;
            }
            Change::Revoke { name } => {
                self.get_mut(&name)?.shares.clear();
            }
        }
        self.validate()
    }

    fn get_mut(&mut self, name: &str) -> Result<&mut Account> {
        self.users
            .get_mut(name)
            .ok_or_else(|| anyhow!("Unknown user `{name}`"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn accounts() -> Accounts {
        let mut accounts = Accounts::default();
        accounts.users.insert(
            "admin".into(),
            Account {
                password: "secret1".into(),
                admin: true,
                readonly: false,
                quota: DEFAULT_QUOTA,
                share_key: new_share_key(),
                shares: BTreeMap::new(),
            },
        );
        accounts
    }

    fn change(json: &str) -> Change {
        serde_json::from_str(json).unwrap()
    }

    #[test]
    fn create_update_delete() {
        let mut a = accounts();
        let create = r#"{"action":"create","name":"bob","password":"secret2"}"#;
        a.apply(change(create), "admin", 100).unwrap();
        assert_eq!(a.users["bob"].quota, 100);
        let key = a.users["bob"].share_key.clone();
        let update = r#"{"action":"update","name":"bob","quota":"1k"}"#;
        a.apply(change(update), "admin", 100).unwrap();
        assert_eq!(a.users["bob"].quota, 1024);
        assert_eq!(a.users["bob"].share_key, key);
        let revoke = r#"{"action":"revoke","name":"bob"}"#;
        a.apply(change(revoke), "admin", 100).unwrap();
        assert!(a.users["bob"].shares.is_empty());
        let delete = r#"{"action":"delete","name":"bob"}"#;
        a.apply(change(delete), "admin", 100).unwrap();
        assert!(!a.users.contains_key("bob"));
    }

    #[test]
    fn rejects_unsafe_changes() {
        for json in [
            r#"{"action":"delete","name":"admin"}"#,
            r#"{"action":"update","name":"admin","admin":false}"#,
            r#"{"action":"create","name":"../x","password":"secret2"}"#,
            r#"{"action":"create","name":"ADMIN","password":"secret2"}"#,
            r#"{"action":"create","name":"bob","password":"1"}"#,
        ] {
            assert!(
                accounts().apply(change(json), "admin", 1).is_err(),
                "{json}"
            );
        }
    }
}

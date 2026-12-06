//! Rules of the per-user scope mode (`--user-scope`).
//!
//! This module only depends on `std`, so the rules can be tested in isolation.

use std::path::Path;

pub const DEFAULT_QUOTA: u64 = 10 * 1024 * 1024;
pub const ALLOWED_EXTENSIONS: [&str; 3] = ["txt", "json", "lua"];

/// Parse a size such as `10m`, `512KB`, `1g` or a plain number of bytes.
pub fn parse_size(value: &str) -> Option<u64> {
    let value = value.trim().to_ascii_lowercase();
    let value = value.strip_suffix('b').unwrap_or(&value);
    let (number, unit) = match value.chars().last()? {
        'k' => (&value[..value.len() - 1], 1u64 << 10),
        'm' => (&value[..value.len() - 1], 1u64 << 20),
        'g' => (&value[..value.len() - 1], 1u64 << 30),
        _ => (value, 1),
    };
    if number.is_empty() || !number.bytes().all(|v| v.is_ascii_digit()) {
        return None;
    }
    number.parse::<u64>().ok()?.checked_mul(unit)
}

/// Whether a user name can safely be used as a directory name.
pub fn is_valid_user_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 64
        && !name.starts_with('.')
        && !name.ends_with('.')
        && !name.starts_with("__dufs")
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.'))
}

/// Whether a regular user may create a file at `path`.
pub fn is_allowed_file(path: &Path) -> bool {
    // On NTFS `a.exe:b.txt` names a data stream of `a.exe`.
    if cfg!(windows)
        && path
            .file_name()
            .map_or(true, |v| v.to_string_lossy().contains(':'))
    {
        return false;
    }
    path.extension()
        .and_then(|v| v.to_str())
        .is_some_and(|ext| {
            ALLOWED_EXTENSIONS
                .iter()
                .any(|v| v.eq_ignore_ascii_case(ext))
        })
}

/// Whether replacing a file of `old_size` bytes with one of `new_size` bytes is
/// allowed, given the `used` bytes of the scope and its `limit`.
///
/// A change that does not grow the usage is always allowed, so a user whose
/// quota was lowered can still shrink files.
pub fn fits_quota(used: u64, old_size: u64, new_size: u64, limit: u64) -> bool {
    let after = used.saturating_sub(old_size).saturating_add(new_size);
    after <= limit || after <= used
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(parse_size("10m"), Some(DEFAULT_QUOTA));
        assert_eq!(parse_size("10MB"), Some(DEFAULT_QUOTA));
        assert_eq!(parse_size("2k"), Some(2048));
        assert_eq!(parse_size("1g"), Some(1 << 30));
        assert_eq!(parse_size("123"), Some(123));
        for bad in ["", "m", "-1", "+1", "1.5m", "10x", "99999999999999999g"] {
            assert_eq!(parse_size(bad), None, "{bad}");
        }
    }

    #[test]
    fn user_names() {
        for good in ["alice", "bob_1", "c-d.e", "张三"] {
            assert!(is_valid_user_name(good), "{good}");
        }
        for bad in [
            "",
            ".",
            "..",
            ".x",
            "x.",
            "a/b",
            "a\\b",
            "a:b",
            "__dufs_v1__",
        ] {
            assert!(!is_valid_user_name(bad), "{bad}");
        }
    }

    #[test]
    fn file_types() {
        for good in ["a.txt", "a.JSON", "d/a.lua"] {
            assert!(is_allowed_file(Path::new(good)), "{good}");
        }
        for bad in ["a", "a.exe", "a.txt.exe", ".txt", "a.", "a.html"] {
            assert!(!is_allowed_file(Path::new(bad)), "{bad}");
        }
    }

    #[test]
    fn quota() {
        assert!(fits_quota(0, 0, 10, 10));
        assert!(!fits_quota(0, 0, 11, 10));
        assert!(!fits_quota(8, 0, 3, 10));
        assert!(fits_quota(8, 8, 10, 10));
        // over quota: shrinking is fine, growing is not
        assert!(fits_quota(20, 15, 5, 10));
        assert!(!fits_quota(20, 5, 6, 10));
        assert!(!fits_quota(1, 0, u64::MAX, 10));
    }
}

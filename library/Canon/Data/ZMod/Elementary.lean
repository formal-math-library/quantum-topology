import Canon.Algebra.Group.Subgroup.Elementary
import Canon.Algebra.Ring.Elementary
import Canon.Data.Int.GCD.Algorithm
import Mathlib.Data.ZMod.QuotientRing

namespace Int

/-- The output of the source's Chinese remainder algorithm on moduli `m, n` and residues `a, b`:
with `c, d` the coefficients of the extended Euclidean algorithm, `cm + dn = gcd(m, n)`
(`c = Int.gcdA m n`), it is `x = a + (b − a)cm`. When `gcd(m, n) = 1` (the source's hypothesis,
for integers `m, n` of either sign) `x ≡ a (mod m)` and `x ≡ b (mod n)`. The value is the
unreduced integer, of either sign; it is defined for all inputs, the source's hypothesis going
to the statements about it. Nothing is claimed when `gcd(m, n) ≠ 1`: there `x ≡ a (mod m)` still
holds and `x ≡ b (mod n)` can fail (`m = 4`, `n = 6`, `a = 1`, `b = 2` give `x = −3`). For
`m = 1` it is `b`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.2.3 (Chinese Remainder Theorem).
Catalogue: nt-con-chinese-remainder-theorem-algorithm. -/
def chineseRemainderXgcd (m n a b : ℤ) : ℤ :=
  a + (b - a) * gcdA m n * m

end Int

import Canon.Algebra.Polynomial.Gcd
import Canon.Data.Int.ModEq.ResidueSystem

noncomputable section

open Polynomial

namespace RatFunc

variable {F : Type*} [Field F] [DecidableEq F]

/-- **`s mod f` for a rational function `s`.** For `s ∈ F(X)` and `f ∈ F[X]`: if `s = h / g`
with `g, f ≠ 0` and `gcd(g, f) = 1`, then `s mod f` is the unique polynomial `z` with
`g z ≡ h (mod f)` and `deg z < deg f`; in particular `g⁻¹ mod f` is the inverse of `g` modulo
`f`. Computed as `(num s · a · c⁻¹) % f`, where `denom s · a + f · b = gcd(denom s, f)` is
Mathlib's Bézout relation and `c` is the leading coefficient of that gcd (a non-zero constant
when `denom s` and `f` are coprime). On a polynomial `p` it is `p % f` (also for `f = 0`). When
`denom s` and `f` are not coprime the value is junk.
See more: shoup-computational-intro, §16.4, unnumbered (generalized mod operation for rational
functions), p. 435.
Catalogue: nt-not-s-mod-f-for-a-rational-function-s. -/
def modPoly (s : RatFunc F) (f : F[X]) : F[X] :=
  (s.num * EuclideanDomain.gcdA s.denom f *
    C (EuclideanDomain.gcd s.denom f).leadingCoeff⁻¹) % f

end RatFunc

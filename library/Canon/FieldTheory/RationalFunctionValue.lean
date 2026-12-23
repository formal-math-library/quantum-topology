/-
Values of rational functions in several variables.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Values of rational functions

A rational function is regular at a point when it has a fraction with non-vanishing denominator
there, and its value is then that of the fraction.

## Main definitions

* `MvPolynomial.IsRationalValue p x z`: `x` is regular at `p` with value `z`.
-/

namespace MvPolynomial

variable {σ k L : Type*} [Field k] [Field L] [Algebra k L]

/-- The rational function `x` is regular at the point `p` and takes there the value `z`: `x = A / B`
for polynomials `A`, `B` with `B(p) ≠ 0` and `z = A(p) / B(p)`.

See more: standard textbooks -/
def IsRationalValue (p : σ → L) (x : FractionRing (MvPolynomial σ k)) (z : L) : Prop :=
  ∃ A B : MvPolynomial σ k, aeval p B ≠ 0 ∧
    x * algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) B =
      algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) A ∧
    z * aeval p B = aeval p A

end MvPolynomial

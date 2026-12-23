/-
The sign function of the cube of resolutions in instanton Floer homology.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
# The sign function `s(v, u)`

For two points `v` and `u` of `ℤ^N`, the sign function of Kronheimer and Mrowka is the integer
`s(v, u) = (1/2) |v - u|₁ (|v - u|₁ - 1) + ∑ i, v i`, where `|x|₁ = ∑ i, |x i|` is the `ℓ¹`-norm.
It enters the differential of the cube of resolutions through the signs `(-1) ^ s(v, u)` only.

## Main definitions

* `InstantonFloer.signFunction`: the integer `s(v, u)`.
-/

namespace InstantonFloer

/-- The sign function `s(v, u) = (1/2) |v - u|₁ (|v - u|₁ - 1) + ∑ i, v i` of two points `v`
and `u` of `ℤ^N`, where `|x|₁ = ∑ i, |x i|` is the `ℓ¹`-norm of `x`.  The first term is the
integer `n (n - 1) / 2` with `n = |v - u|₁`; the product of the two consecutive integers is
even, so the division by two is exact.

See more: kronheimer-mrowka-unknot-detector p.89
See more: kronheimer-mrowka-unknot-detector p.88
See more: kronheimer-mrowka-unknot-detector p.89
Convention: the source takes `v ≥ u` in the product order of `ℤ^N`; the same formula is used here for all `v` and `u`. -/
def signFunction {N : ℕ} (v u : Fin N → ℤ) : ℤ :=
  (∑ i, |v i - u i|) * ((∑ i, |v i - u i|) - 1) / 2 + ∑ i, v i

end InstantonFloer

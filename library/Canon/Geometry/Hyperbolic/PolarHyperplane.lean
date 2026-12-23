import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# The hyperplane of hyperbolic space orthogonal to a vector of real length

In the hyperboloid model, hyperbolic space `Hⁿ` is one sheet of the set `X · X = -1` in `ℝⁿ⁺¹`
with the Lorentz form `X · Y = X₁ Y₁ + ⋯ + Xₙ Yₙ - Xₙ₊₁ Yₙ₊₁`. A vector `Y` with `Y · Y > 0` cuts
`Hⁿ` in the hyperplane of the points orthogonal to it, and points to one of its two sides.

* `Hyperboloid.lorentzInner`: the Lorentz form, with the minus sign on the last coordinate.
* `Hyperboloid.upperHyperboloid`: the sheet `Hⁿ`.
* `Hyperboloid.polarHyperplane`: the hyperplane `Y^⊥ ∩ Hⁿ` with its positive side.
-/

namespace Hyperboloid

variable {n : ℕ}

/-- The Lorentz form `X · Y = X₁ Y₁ + ⋯ + Xₙ Yₙ - Xₙ₊₁ Yₙ₊₁` on `ℝⁿ⁺¹`: the minus sign is on the
last coordinate. -/
def lorentzInner (X Y : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, X i.castSucc * Y i.castSucc - X (Fin.last n) * Y (Fin.last n)

/-- Hyperbolic space `Hⁿ` in the hyperboloid model: the points `X` of `ℝⁿ⁺¹` with `X · X = -1`
and positive last coordinate. -/
def upperHyperboloid (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {X | lorentzInner X X = -1 ∧ 0 < X (Fin.last n)}

/-- The hyperplane `Y^⊥` of hyperbolic space `Hⁿ` cut out by a vector `Y` of `ℝⁿ⁺¹`, with its
normal orientation: the first set is the hyperplane, the points `X` of `Hⁿ` with `X · Y = 0`; the
second set is its positive side, the points `X` of `Hⁿ` with `X · Y > 0`.

See more: standard textbooks
Convention: the two sets are defined for every vector `Y`; the source takes `Y · Y > 0`, and then the first set is not empty. -/
def polarHyperplane (Y : Fin (n + 1) → ℝ) :
    Set (Fin (n + 1) → ℝ) × Set (Fin (n + 1) → ℝ) :=
  ({X | X ∈ upperHyperboloid n ∧ lorentzInner X Y = 0},
    {X | X ∈ upperHyperboloid n ∧ 0 < lorentzInner X Y})

end Hyperboloid

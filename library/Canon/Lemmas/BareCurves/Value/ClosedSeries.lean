/-
Lemmas only: the value of the terms of the closed curves.
-/
import Canon.Lemmas.BareCurves.Value.Brane

/-!
# The value of the terms of the closed curves

The closed curves have the terms `± z ^ (-χ)`, without a power of `a` and without a link.

## Main definitions

* `BareCurves.closedTerm N u`: the coefficient of `z ^ N` in the term of a closed curve `u`.
* `BareCurves.IsClosedSeries 𝔰 σ J A y`: the value of the terms, a series in `z`.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff LaurentPolynomial

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The coefficient of `z ^ N` in the term `± z ^ (-χ)` of a closed curve.  The sign is the product
of the signs `(-1) ^ (g - 1)` of the components.  Curves with boundary have the term zero. -/
def closedTerm {L : Set X} (N : ℤ) (u : BareMap L) : ℚ[T;T⁻¹] := by
  classical exact if (𝓡∂ 2).boundary u.carrier = ∅ then
    (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
      (HahnSeries.single (-eulerCharacteristic u.carrier) 1 : Scalars).coeff N
    else 0

/-- The series `y` in `z` is **the value of the terms of the closed curves** of the class `A`: its
coefficients of `z ^ N` for `N < 1 - n` are the values for the curves with Euler characteristic at
least `n`. -/
def IsClosedSeries {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
    {p₀ : OrientedFrameBundle (thickeningOrientation F)} (𝔰 : SpinStructureB _ p₀)
    (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (y : Scalars) : Prop :=
  ∀ n : ℤ, IsValue (spinTest 𝔰) {A} n σ J (fun u (N : Iio (1 - n)) => closedTerm N u)
    fun N => y.coeff N

end BareCurves

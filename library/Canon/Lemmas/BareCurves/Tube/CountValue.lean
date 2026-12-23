/-
Values of functions of the curves in the standard tube, by the coefficients of the tube.
-/
import Canon.Lemmas.BareCurves.Tube.BoundaryFunctions
import Canon.Lemmas.BareCurves.Tube.Count

/-!
# Values in the standard tube

## Main results

* `BareCurves.IsTubeCount.eventually_eq`: the value of a function that is a fixed multiple of the
  coefficients of the two closed braids in the boundary of a curve.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount
open Homfly hiding thickening
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- **Values in the tube**: if a function of the curves is `A` times the coefficient of two closed
idempotents in the boundary, then its value is `A` times the coefficient of the tube. -/
theorem IsTubeCount.eventually_eq
    {closes : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
    {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} (h : IsTubeCount closes Ψ) {k : ℕ}
    {χ : Braid.BraidGroup k → YoungDiagram → ℚ⟦X⟧} (hχ : IsBraidCharacter k χ) {μ ν : YoungDiagram}
    (hμ : μ.card = k) (hν : ν.card = k) {l c c' : ℝ} (hl : 0 < l)
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} (hσ : IsProductForm c c' σ) (A : ℚ⸨X⸩)
    {F : BareMap (range tubeBrane) → ℚ⸨X⸩}
    (hF : ∀ u β β', IsClean (Fin 3 → ℂ) u → IsEdgeHolomorphic (productStructure l 1) u.toFun →
      HasBraids u β β' → F u = A * (HahnSeries.single (-eulerCharacteristic u.carrier) (1 : ℚ) *
        ((χ β μ * χ β' ν : ℚ⟦X⟧) : ℚ⸨X⸩))) (m : ℤ) :
    ∀ᶠ n in atBot, ∀ y, IsValue closes (areaClass σ (k * (2 * Real.pi * Real.log 2 * c))) n σ
      (productStructure l 1) (fun u => (F u).coeff m) y → y = (A * Ψ μ ν).coeff m := by
  obtain ⟨n₀, hn₀⟩ := h k (m + 1 - A.order)
  filter_upwards [eventually_le_atBot n₀] with n hn y hy
  obtain ⟨w, hw, -, hw'⟩ := hn₀ n hn l c c' σ hl hσ ℚ _ y hy
    (fun e β β' => (A * (HahnSeries.single (-e) (1 : ℚ) *
      ((χ β μ * χ β' ν : ℚ⟦X⟧) : ℚ⸨X⸩))).coeff m)
    fun u β β' h1 h2 _ h3 => congrArg (HahnSeries.coeff · m) (hF u β β' h1 h2 h3)
  have h1 := coeff_mul_eq_zero_of_lt (x := A) (m := m)
    (fun _ => HahnSeries.coeff_eq_zero_of_lt_order) (hw' χ hχ μ ν hμ hν) (by omega)
  rw [mul_sub, HahnSeries.coeff_sub, sub_eq_zero] at h1
  rw [← h1, hw, pairCoeff, Finsupp.mul_sum, Finsupp.sum, Finsupp.sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← HahnSeries.coeff_smul]
  congr 1
  rw [← mul_smul_comm, ← smul_mul_assoc, ← HahnSeries.single_zero_mul_eq_smul,
    HahnSeries.single_mul_single, zero_add, mul_one]

end BareCurves

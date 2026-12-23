/-
First lemmas: the equation `∂ₛ u + i ∂ₜ u + c u = f`.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.FloerApplications.Taubes.PeriodicFields

/-!
# The equation `∂ₛ u + i ∂ₜ u + c u = f`: first lemmas
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

/-- An admitted function is bounded by `C exp (-a s)` everywhere for every small positive `a`. -/
theorem exists_exp_bound {f : CylinderField} (hf : f ∈ cylinderFields) :
    ∃ δ > 0, ∀ a, 0 < a → a ≤ δ → ∃ C : ℝ, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-a * s) := by
  obtain ⟨-, -, ⟨δ, hδ, C, hC⟩, h⟩ := hf
  refine ⟨δ, hδ, fun a ha had => ?_⟩
  obtain ⟨D, hD⟩ := h a ha
  refine ⟨max (max C D) 0, fun s t => ?_⟩
  rcases le_total 0 s with hs | hs
  · refine (hC s hs t).trans (mul_le_mul (le_max_of_le_left (le_max_left _ _))
      (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (le_max_right _ _))
  · exact (hD s hs t).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _))
      (Real.exp_pos _).le)

/-- A smooth function with these bounds for all small positive `a` is admitted. -/
theorem mem_cylinderFields {f : CylinderField} (hf : IsPeriodicField f) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ a, 0 < a → a ≤ δ → ∃ C : ℝ, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-a * s)) :
    f ∈ cylinderFields := by
  obtain ⟨C, hC⟩ := h δ hδ le_rfl
  refine ⟨hf.smooth, hf.periodic, ⟨δ, hδ, C, fun s _ t => hC s t⟩, fun η hη => ?_⟩
  obtain ⟨D, hD⟩ := h (min δ η) (lt_min hδ hη) (min_le_left _ _)
  refine ⟨max D 0, fun s hs t => (hD s t).trans (mul_le_mul (le_max_left _ _)
    (Real.exp_le_exp.2 (by nlinarith [min_le_right δ η])) (Real.exp_pos _).le (le_max_right _ _))⟩

end FarFloer.Taubes

end

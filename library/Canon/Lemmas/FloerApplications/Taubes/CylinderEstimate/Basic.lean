/-
Definitions and first lemmas: the bound on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderCauchy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The bound on the cylinder: definitions and first lemmas
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

theorem mode_zero {u : ℝ → ℝ → ℂ} (s : ℝ) : mode u 0 s = ∫ t in (0 : ℝ)..1, u s t := by
  simp [mode, character]

/-- A function of the distance from `σ` over an interval avoiding `σ`. -/
theorem integral_abs_sub_le {g G : ℝ → ℝ} (hG : ∀ y, 0 < y → HasDerivAt G (g y) y)
    (hg : ContinuousOn g (Ioi 0)) {N : ℝ} (hN : ∀ x y, 0 < x → x ≤ y → G y - G x ≤ N)
    {σ c d : ℝ} (hcd : c ≤ d) (hσ : σ ∉ Icc c d) : ∫ s in c..d, g |s - σ| ≤ N := by
  have key : ∀ x y : ℝ, 0 < x → x ≤ y → ∫ r in x..y, g r ≤ N := fun x y hx hxy => by
    have hsub : uIcc x y ⊆ Ioi (0 : ℝ) := by
      rw [uIcc_of_le hxy]
      exact fun r hr => hx.trans_le hr.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hG r (hsub hr))
      (hg.mono hsub).intervalIntegrable]
    exact hN x y hx hxy
  rcases lt_or_ge σ c with h | h
  · rw [intervalIntegral.integral_congr (g := fun s => g (s - σ)) fun s hs => by
      rw [uIcc_of_le hcd] at hs
      rw [abs_of_pos (sub_pos.2 (h.trans_le hs.1) : 0 < s - σ)],
      intervalIntegral.integral_comp_sub_right g]
    exact key _ _ (sub_pos.2 h) (sub_le_sub hcd le_rfl)
  · have h' : d < σ := lt_of_not_ge fun h' => hσ ⟨h, h'⟩
    rw [intervalIntegral.integral_congr (g := fun s => g (σ - s)) fun s hs => by
      rw [uIcc_of_le hcd] at hs
      rw [abs_of_neg (sub_neg.2 (hs.2.trans_lt h') : s - σ < 0), neg_sub],
      intervalIntegral.integral_comp_sub_left g]
    exact key _ _ (sub_pos.2 h') (sub_le_sub le_rfl hcd)

/-- A weight concentrated within `η` of the circle, of mass `√η`. -/
def bandWeight (η y : ℝ) : ℝ :=
  1 / (2 * Real.sqrt y * (1 + Real.sqrt (y / η)) ^ 2)

theorem integral_bandWeight_le {η : ℝ} (hη : 0 < η) {σ c d : ℝ} (hcd : c ≤ d)
    (hσ : σ ∉ Icc c d) : ∫ s in c..d, bandWeight η |s - σ| ≤ Real.sqrt η := by
  refine integral_abs_sub_le (G := fun y => Real.sqrt y / (1 + Real.sqrt (y / η))) (fun y hy => ?_)
    ?_ (fun x y hx hxy => ?_) hcd hσ
  · have h0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
    have h1 : 0 < 1 + Real.sqrt y / Real.sqrt η := by positivity
    have he : (fun y => Real.sqrt y / (1 + Real.sqrt (y / η))) =
        fun y => Real.sqrt y / (1 + Real.sqrt y / Real.sqrt η) :=
      funext fun y => by rw [Real.sqrt_div' _ hη.le]
    rw [he]
    refine ((Real.hasDerivAt_sqrt hy.ne').fun_div
      (((Real.hasDerivAt_sqrt hy.ne').div_const (Real.sqrt η)).const_add 1) h1.ne').congr_deriv ?_
    rw [bandWeight, Real.sqrt_div' _ hη.le]
    field_simp
    exact add_sub_cancel_right _ _
  · exact continuousOn_const.div (by fun_prop) fun y hy => (by
      have : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
      positivity : (0 : ℝ) < _).ne'
  · have h0 : (0 : ℝ) ≤ Real.sqrt x / (1 + Real.sqrt (x / η)) := by positivity
    have h1 : Real.sqrt y / (1 + Real.sqrt (y / η)) ≤ Real.sqrt η := by
      rw [div_le_iff₀ (by positivity), Real.sqrt_div' _ hη.le, mul_add, mul_one,
        mul_div_cancel₀ _ (Real.sqrt_pos.2 hη).ne']
      exact le_add_of_nonneg_left (Real.sqrt_nonneg η)
    show _ - _ ≤ _
    exact sub_le_iff_le_add.2 (le_add_of_le_of_nonneg h1 h0)

end FarFloer.Taubes

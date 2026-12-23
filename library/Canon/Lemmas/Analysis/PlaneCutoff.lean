/-
Cut-off functions on the plane with small derivatives.
-/
import Canon.Lemmas.Analysis.BallCutoff
import Canon.Lemmas.Analysis.LogCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cut-off functions on the plane

For each disc of the complex plane there are functions of compact support that are one on the disc
and have small derivatives, uniformly or in square mean.

## Main results

* `PlaneCutoff.exists_integral_le`: the mean of the square of the derivative is small.
* `PlaneCutoff.exists_norm_fderiv_le`: the derivative is small.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff Real

namespace PlaneCutoff

/-- **Cut-off functions on the plane** with small derivatives in square mean. -/
theorem exists_integral_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z, ‖z‖ ≤ B → χ z = 1) ∧
      ∫ z, ‖fderiv ℝ χ z‖ ^ 2 ≤ ε := by
  obtain ⟨δ, w, hδ, -, hw, hw01, h1, h0, hd⟩ := exists_logCutoff (η := ε / (4 * π)) (by positivity)
    one_pos
  set c := δ / max B 1 ^ 2
  have hB : 0 < max B 1 := lt_max_of_lt_right one_pos
  have hc : 0 < c := by positivity
  have hφ : ContDiff ℝ ∞ fun r => w (c * r ^ 2) := hw.comp (contDiff_const.mul (contDiff_id.pow 2))
  have hd' (r : ℝ) : deriv (fun r => w (c * r ^ 2)) r = deriv w (c * r ^ 2) * (c * (2 * r)) := by
    have h2 := ((hw.differentiable (by simp) (c * r ^ 2)).hasDerivAt).comp r
      (((hasDerivAt_id r).pow 2).const_mul c)
    simpa [Function.comp_def] using h2.deriv
  have hs {r : ℝ} (hr : 1 + c⁻¹ ≤ |r|) : w (c * r ^ 2) = 0 := h0 _ (by
    have h2 : c⁻¹ ≤ r ^ 2 := by
      rw [← sq_abs]
      nlinarith [inv_pos.2 hc]
    exact (inv_le_iff_one_le_mul₀' hc).1 h2)
  have hφc : HasCompactSupport fun r => w (c * r ^ 2) :=
    .of_support_subset_isCompact (isCompact_closedBall 0 (1 + c⁻¹)) fun r hr =>
      mem_closedBall_zero_iff.2 (not_lt.1 fun h => hr (hs h.le))
  refine ⟨fun z => w (c * ‖z‖ ^ 2), hw.comp (contDiff_const.mul (contDiff_norm_sq ℝ)),
    .of_support_subset_isCompact (isCompact_closedBall 0 (1 + c⁻¹)) fun z hz =>
      mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (hs (by rw [abs_norm]; exact h.le))),
    fun z => hw01 _, fun z hz => h1 _ ?_, ?_⟩
  · have h2 : ‖z‖ ^ 2 ≤ max B 1 ^ 2 := by
      gcongr
      exact hz.trans (le_max_left _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
  · have h2 (z : ℂ) : ‖fderiv ℝ (fun z : ℂ => w (c * ‖z‖ ^ 2)) z‖ ^ 2 =
        deriv (fun r => w (c * r ^ 2)) ‖z‖ ^ 2 := by
      have h3 := ((hw.differentiable (by simp) (c * ‖z‖ ^ 2)).hasDerivAt).comp_hasFDerivAt z
        ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul c)
      rw [show fderiv ℝ (fun z : ℂ => w (c * ‖z‖ ^ 2)) z = _ from h3.fderiv, hd', norm_smul,
        norm_smul, two_nsmul, ← two_smul ℝ, norm_smul, innerSL_apply_norm,
        Real.norm_of_nonneg hc.le, Real.norm_two, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp only [h2]
    rw [integral_fun_norm_addHaar volume fun r => deriv (fun r => w (c * r ^ 2)) r ^ 2]
    have h3 (r : ℝ) (hr : r ∈ Ioi 0) : r ^ (Module.finrank ℝ ℂ - 1) •
        deriv (fun r => w (c * r ^ 2)) r ^ 2 ≤
          -(ε / (2 * π)) * deriv (fun r => w (c * r ^ 2)) r := by
      have hr : 0 < r := hr
      obtain ⟨h4, h5⟩ := hd (c * r ^ 2) (by positivity)
      have h6 : deriv w (c * r ^ 2) ≤ 0 := nonpos_of_mul_nonpos_right h5 (by positivity)
      rw [hd', finrank_real_complex, smul_eq_mul]
      have h7 := mul_le_mul_of_nonpos_right h4 (mul_nonpos_of_nonpos_of_nonneg h6
        (show 0 ≤ 4 * (c * r) by positivity))
      calc _ = c * r ^ 2 * deriv w (c * r ^ 2) * (deriv w (c * r ^ 2) * (4 * (c * r))) := by ring
        _ ≤ _ := h7
        _ = _ := by field_simp
    have h4 := hφc.integral_Ioi_deriv_eq (hφ.of_le (by simp)) 0
    have h5 := hφ.continuous_deriv (by simp)
    have h6 := setIntegral_mono_on (f := fun r : ℝ => r ^ (Module.finrank ℝ ℂ - 1) •
      deriv (fun r => w (c * r ^ 2)) r ^ 2) (s := Ioi 0) (μ := volume)
      (((continuous_id.pow _).smul (h5.pow 2)).integrable_of_hasCompactSupport
        (hφc.deriv.mono fun r hr h => hr (by simp [h]))).integrableOn
      ((h5.integrable_of_hasCompactSupport hφc.deriv).const_mul _).integrableOn measurableSet_Ioi h3
    rw [integral_const_mul, h4, h1 _ (by simpa using hδ.le)] at h6
    rw [measureReal_def, Complex.volume_ball, finrank_real_complex]
    rw [finrank_real_complex] at h6
    refine (nsmul_le_nsmul_right (smul_le_smul_of_nonneg_left h6
      ENNReal.toReal_nonneg) 2).trans_eq ?_
    simp
    field_simp

/-- Cut-off functions on the plane with small derivatives. -/
theorem exists_norm_fderiv_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧
    HasCompactSupport χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z, ‖z‖ ≤ B → χ z = 1) ∧
      ∀ z, ‖fderiv ℝ χ z‖ ≤ ε := by
  obtain ⟨η, h1, h2, h3, h4, h5⟩ := BallCutoff.exists_cutoff ℂ (r := 1 / 2) (by norm_num)
    (by norm_num)
  set l := max (2 * B) (8 / ε)
  have hl : 0 < l := (div_pos (by norm_num) hε).trans_le (le_max_right _ _)
  refine ⟨fun z => η (l⁻¹ • z), (h1.of_le (by simp)).comp (contDiff_const_smul _),
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      ((subset_tsupport η).trans h2)).comp_smul (by positivity), fun z => h3 _, fun z hz =>
      h4 _ ?_, fun z => ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
    linarith [le_max_left (2 * B) (8 / ε)]
  · rw [fderiv_comp_smul, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
    have h6 := (div_le_iff₀ hε).1 (le_max_right (2 * B) (8 / ε))
    linarith [h5 (l⁻¹ • z)]

end PlaneCutoff

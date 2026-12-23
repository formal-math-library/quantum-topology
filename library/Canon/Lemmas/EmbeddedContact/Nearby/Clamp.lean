/-
Smooth maps to a ball with a bounded slope.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth maps to a ball

For `r < r₁` there is a smooth map of a Euclidean space to the ball of radius `r₁` that does not
change the vectors of length at most `r`.  One bound for the slope of these maps serves for all `r`
and `r₁`.

## Main results

* `FloerAnalysis.exists_ball_clamp`: these maps.
-/

open Metric Set
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- Smooth functions of one variable that are bounded for positive numbers and do not change small
numbers, with one bound for the slope. -/
private theorem exists_line_clamp : ∃ C > 0, ∀ {r r₁ : ℝ}, 0 ≤ r → r < r₁ →
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∃ r' > r, ∀ t ≤ r', φ t = t) ∧ (∀ t ≥ 0, 0 ≤ φ t ∧ φ t < r₁) ∧
      ∀ t t', |φ t - φ t'| ≤ C * |t - t'| := by
  set h : ℝ → ℝ := fun u => u * Real.smoothTransition u with hh
  have h1 : ContDiff ℝ ∞ h := contDiff_id.mul Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (h1.continuous_deriv (by simp)).continuousOn
  have h2 (u : ℝ) : ‖deriv h u‖ ≤ max C 1 := by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · exact (hC u hu).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · have h3 : h =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds hu] with x hx
        simp [hh, Real.smoothTransition.zero_of_nonpos hx.le]
      rw [h3.deriv_eq]
      simp
    · have h3 : h =ᶠ[𝓝 u] fun x => x := by
        filter_upwards [eventually_gt_nhds hu] with x hx
        simp [hh, Real.smoothTransition.one_of_one_le hx.le]
      rw [h3.deriv_eq]
      simp
  have h3 (u u' : ℝ) : |h u - h u'| ≤ max C 1 * |u - u'| :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => h1.differentiable (by simp) u) (fun u _ => h2 u) (mem_univ u') (mem_univ u)
  refine ⟨1 + max C 1, by positivity, fun {r r₁} hr hr₁ => ?_⟩
  obtain ⟨r', hr', hr'₁⟩ := exists_between hr₁
  obtain ⟨r₂, hr₂, hr₂₁⟩ := exists_between hr'₁
  set δ := r₂ - r'
  have hδ : 0 < δ := sub_pos.2 hr₂
  refine ⟨fun t => t - δ * h ((t - r') / δ), ?_, ⟨r', hr', fun t ht => ?_⟩, fun t ht => ?_,
    fun t t' => ?_⟩
  · exact contDiff_id.sub (contDiff_const.mul (h1.comp (by fun_prop)))
  · have h4 : (t - r') / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hδ.le
    simp [hh, Real.smoothTransition.zero_of_nonpos h4]
  · have h4 : δ * h ((t - r') / δ) = (t - r') * Real.smoothTransition ((t - r') / δ) := by
      rw [hh]
      field_simp
    simp only [h4]
    have h5 := Real.smoothTransition.nonneg ((t - r') / δ)
    have h6 := Real.smoothTransition.le_one ((t - r') / δ)
    rcases le_total t r' with h7 | h7
    · have h8 : (t - r') / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h7) hδ.le
      rw [Real.smoothTransition.zero_of_nonpos h8]
      constructor <;> linarith
    · have h8 : (t - r') * Real.smoothTransition ((t - r') / δ) ≤ t - r' :=
        mul_le_of_le_one_right (sub_nonneg.2 h7) h6
      refine ⟨by linarith, ?_⟩
      rcases le_total t r₂ with h9 | h9
      · have := mul_nonneg (sub_nonneg.2 h7) h5
        linarith
      · have h10 : 1 ≤ (t - r') / δ := (one_le_div hδ).2 (by simp only [δ]; linarith)
        rw [Real.smoothTransition.one_of_one_le h10]
        linarith
  · have h4 := h3 ((t - r') / δ) ((t' - r') / δ)
    have h5 : (t - r') / δ - (t' - r') / δ = (t - t') / δ := by ring
    rw [h5, abs_div, abs_of_pos hδ] at h4
    have h6 : |δ * h ((t - r') / δ) - δ * h ((t' - r') / δ)| ≤ max C 1 * |t - t'| := by
      rw [← mul_sub, abs_mul, abs_of_pos hδ]
      calc _ ≤ δ * (max C 1 * (|t - t'| / δ)) := by gcongr
        _ = _ := by field_simp
    calc _ = |(t - t') - (δ * h ((t - r') / δ) - δ * h ((t' - r') / δ))| := by ring_nf
      _ ≤ |t - t'| + max C 1 * |t - t'| := (abs_sub _ _).trans (add_le_add le_rfl h6)
      _ = _ := by ring

/-- **Smooth maps to a ball** that do not change the vectors of a smaller ball, with one bound for
the slope. -/
theorem exists_ball_clamp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ C > 0, ∀ {r r₁ : ℝ}, 0 ≤ r → r < r₁ → ∃ χ : E → E, ContDiff ℝ ∞ χ ∧
      (∀ w, ‖w‖ ≤ r → χ w = w) ∧ (∀ w, ‖χ w‖ < r₁) ∧ ∀ w w', ‖χ w - χ w'‖ ≤ C * ‖w - w'‖ := by
  obtain ⟨C, hC, h⟩ := exists_line_clamp
  refine ⟨3 * C, by positivity, fun {r r₁} hr hr₁ => ?_⟩
  obtain ⟨φ, hφ, ⟨r', hr', h1⟩, h2, h3⟩ := h hr hr₁
  have h4 (w : E) (hw : ‖w‖ ≤ r') : (φ ‖w‖ / ‖w‖) • w = w := by
    rw [h1 _ hw]
    rcases eq_or_ne w 0 with rfl | h5
    · simp
    · rw [div_self (norm_ne_zero_iff.2 h5), one_smul]
  have h5 (t : ℝ) (ht : 0 ≤ t) : φ t ≤ C * t := by
    have := h3 t 0
    rw [h1 0 (hr.trans hr'.le), sub_zero, sub_zero, abs_of_nonneg ht,
      abs_of_nonneg (h2 t ht).1] at this
    exact this
  have h6 (w : E) : ‖(φ ‖w‖ / ‖w‖) • w‖ = φ ‖w‖ := by
    rcases eq_or_ne w 0 with rfl | h7
    · simp [h1 0 (hr.trans hr'.le)]
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (h2 _ (norm_nonneg w)).1 (norm_nonneg w)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h7)]
  refine ⟨fun w => (φ ‖w‖ / ‖w‖) • w, contDiff_iff_contDiffAt.2 fun w => ?_,
    fun w hw => h4 w (hw.trans hr'.le), fun w => (h6 w).trans_lt (h2 _ (norm_nonneg w)).2,
    fun w w' => ?_⟩
  · by_cases hw : ‖w‖ < r'
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hw] with x hx
      exact h4 x hx.le
    · have h7 : w ≠ 0 := norm_pos_iff.1 ((hr.trans_lt hr').trans_le (not_lt.1 hw))
      have h8 : ContDiffAt ℝ ∞ (fun w : E => ‖w‖) w := contDiffAt_norm ℝ h7
      exact ((hφ.contDiffAt.comp w h8).div h8 (norm_ne_zero_iff.2 h7)).smul contDiffAt_id
  · rcases eq_or_ne w 0 with rfl | hw
    · beta_reduce
      rw [smul_zero, zero_sub, zero_sub, norm_neg, norm_neg, h6]
      nlinarith [h5 _ (norm_nonneg w'), norm_nonneg w']
    have h7 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h8 : (φ ‖w‖ / ‖w‖) • w - (φ ‖w'‖ / ‖w'‖) • w' =
        (φ ‖w‖ / ‖w‖) • (w - w') + (φ ‖w‖ / ‖w‖ - φ ‖w'‖ / ‖w'‖) • w' := by module
    have h9 : φ ‖w‖ / ‖w‖ ≤ C := (div_le_iff₀ h7).2 (h5 _ h7.le)
    have h10 : 0 ≤ φ ‖w‖ / ‖w‖ := div_nonneg (h2 _ h7.le).1 h7.le
    have h11 : ‖(φ ‖w‖ / ‖w‖ - φ ‖w'‖ / ‖w'‖) • w'‖ ≤ 2 * C * ‖w - w'‖ := by
      rcases eq_or_ne w' 0 with rfl | hw'
      · rw [smul_zero, norm_zero]
        positivity
      have h12 : 0 < ‖w'‖ := norm_pos_iff.2 hw'
      have h13 : (φ ‖w‖ / ‖w‖ - φ ‖w'‖ / ‖w'‖) * ‖w'‖ =
          φ ‖w‖ / ‖w‖ * (‖w'‖ - ‖w‖) + (φ ‖w‖ - φ ‖w'‖) := by
        field_simp
        ring
      have h14 : |‖w'‖ - ‖w‖| ≤ ‖w - w'‖ := (abs_norm_sub_norm_le w' w).trans_eq (norm_sub_rev _ _)
      have h15 := h3 ‖w‖ ‖w'‖
      rw [abs_sub_comm ‖w‖] at h15
      rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos h12, ← abs_mul, abs_of_pos h12, h13]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h10]
      calc _ ≤ C * ‖w - w'‖ + C * ‖w - w'‖ := by
            gcongr
            exact h15.trans (by gcongr)
        _ = _ := by ring
    rw [h8]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h10]
    calc _ ≤ C * ‖w - w'‖ + 2 * C * ‖w - w'‖ := by gcongr
      _ = _ := by ring

end FloerAnalysis

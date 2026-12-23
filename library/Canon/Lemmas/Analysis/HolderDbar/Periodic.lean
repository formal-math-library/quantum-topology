/-
The growth of periodic functions on the half-plane.
-/
import Canon.Lemmas.Analysis.HolderDbar.Oscillation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The growth of periodic functions on the half-plane

A function of period `1` on the upper half-plane with a bounded derivative by `z̄` that grows at
most quadratically grows at most linearly: its mean over a period does, and at the height `y` it
oscillates by at most a multiple of `y`.

## Main result

* `HolderDbar.exists_norm_le_mul_one_add_im`
-/

open Complex MeasureTheory Metric Set
open scoped Interval

namespace HolderDbar

variable {u : ℂ → ℂ} {C K : ℝ} (hu : ContDiffOn ℝ 1 u {z | 0 < z.im})
  (hper : ∀ z : ℂ, 0 < z.im → u (z + 1) = u z)

include hu hper

/-- The mean over a period changes slowly. -/
theorem norm_integral_sub_le (hC : ∀ z : ℂ, 0 < z.im → ‖dbar u z‖ ≤ C) {y : ℝ} (hy : 1 ≤ y) :
    ‖(∫ t in (0 : ℝ)..1, u (t + (1 : ℝ) * I)) - ∫ t in (0 : ℝ)..1, u (t + y * I)‖ ≤
      C * (y - 1) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hsub : [[(I : ℂ).re, (1 + y * I).re]] ×ℂ [[(I : ℂ).im, (1 + y * I).im]] ⊆
      {z : ℂ | 0 < z.im} := fun z hz => by
    have h := hz.2
    simp only [I_im, add_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, mul_one, mul_zero,
      add_zero, zero_add, mem_preimage, uIcc_of_le hy, mem_Icc] at h
    exact one_pos.trans_le h.1
  have h := integral_boundary_rect_of_differentiableOn_real u I (1 + y * I)
    ((hu.differentiableOn one_ne_zero).mono hsub) ?_
  · simp only [I_im, I_re, add_im, one_im, mul_im, ofReal_re, ofReal_im, mul_one, mul_zero,
      add_zero, zero_add, add_re, one_re, mul_re, sub_zero] at h
    have hside : ∫ t in (1 : ℝ)..y, u ((1 : ℝ) + t * I) =
        ∫ t in (1 : ℝ)..y, u ((0 : ℝ) + t * I) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hy] at ht
      rw [← hper ((0 : ℝ) + t * I) (by simpa using one_pos.trans_le ht.1)]
      congr 1
      push_cast
      ring
    rw [hside, add_sub_cancel_right] at h
    rw [h]
    have hin : ∀ x y : ℝ, I • fderiv ℝ u (x + y * I) 1 - fderiv ℝ u (x + y * I) I =
        I * dbar u (x + y * I) := fun x y => by
      simp only [dbar, smul_eq_mul]
      linear_combination -fderiv ℝ u (x + y * I) I * I_mul_I
    have h1 : ∀ x ∈ Ι (0 : ℝ) 1, ‖∫ t in (1 : ℝ)..y, I • fderiv ℝ u (x + t * I) 1 -
        fderiv ℝ u (x + t * I) I‖ ≤ C * (y - 1) := fun x _ => by
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := y) (C := C)
        (f := fun t : ℝ => I • fderiv ℝ u (x + t * I) 1 - fderiv ℝ u (x + t * I) I) fun t ht => ?_
      · rwa [abs_of_nonneg (sub_nonneg.2 hy)] at h2
      · rw [uIoc_of_le hy] at ht
        rw [hin, norm_mul, norm_I, one_mul]
        exact hC _ (by simpa using one_pos.trans ht.1)
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    simpa using h3
  · refine ContinuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc) ?_
    have h1 := (hu.continuousOn_fderiv_of_isOpen hopen le_rfl).mono hsub
    exact ContinuousOn.sub (f := fun z => I • fderiv ℝ u z 1) (g := fun z => fderiv ℝ u z I)
      ((h1.clm_apply continuousOn_const).const_smul I) (h1.clm_apply continuousOn_const)

/-- **A periodic function of quadratic growth** with a bounded derivative by `z̄` grows at most
linearly. -/
theorem exists_norm_le_mul_one_add_im
    (hb : ∀ z : ℂ, 0 < z.im → ‖dbar u z‖ ≤ C ∧ ‖u z‖ ≤ K * (1 + ‖z‖ ^ 2)) :
    ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖u z‖ ≤ M * (1 + z.im) := by
  obtain ⟨A, hA, hosc⟩ := exists_norm_sub_le
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb I (by simp)).1
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb I (by simp)).2)
    (by positivity)
  set c := ‖∫ t in (0 : ℝ)..1, u (t + (1 : ℝ) * I)‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  refine ⟨12 * K + c + C + A * (C / 2 + 6 * K), fun z hz => ?_⟩
  set y := z.im with hy
  -- the point may be taken in a strip
  have hf : Function.Periodic (fun t : ℝ => u (t + y * I)) 1 := fun t => by
    have e : (((t + 1 : ℝ) : ℂ) + y * I) = t + y * I + 1 := by
      push_cast
      ring
    beta_reduce
    rw [e]
    exact hper _ (by simpa using hz)
  obtain ⟨t₀, ht₀, hzt⟩ := hf.exists_mem_Ico₀ one_pos z.re
  simp only [hy, re_add_im] at hzt
  rw [hzt, ← hy]
  have hnorm : ‖(t₀ + y * I : ℂ)‖ ≤ 1 + y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, norm_mul, norm_I, norm_real, mul_one, Real.norm_of_nonneg ht₀.1,
      Real.norm_of_nonneg hz.le]
    linarith [ht₀.2]
  have hA' : 0 ≤ A * (C / 2 + 6 * K) := by positivity
  rcases le_total y 8 with h8 | h8
  · calc _ ≤ K * (1 + ‖(t₀ + y * I : ℂ)‖ ^ 2) := (hb _ (by simpa using hz)).2
      _ ≤ K * (1 + (1 + y) ^ 2) := by gcongr
      _ ≤ K * (12 * (1 + y)) := by
        gcongr
        nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (add_nonneg (add_nonneg hc0 hC) hA') (by linarith : 0 ≤ 1 + y)]
  · have hpos : ∀ w ∈ ball (t₀ + y * I : ℂ) (y / 2), 0 < w.im := fun w hw => by
      have h3 := abs_le.1 ((abs_im_le_norm _).trans (mem_ball_iff_norm.1 hw).le)
      simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
        add_zero, zero_add] at h3
      linarith [h3.1]
    -- the oscillation at one height
    have hosc' : ∀ t ∈ Icc (0 : ℝ) 1, ‖u (t + y * I) - u (t₀ + y * I)‖ ≤
        A * (C / 2 + 6 * K) * y := fun t ht => by
      have hh : ‖((t - t₀ : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
      have h1 := hosc u (t₀ + y * I) (y / 2) C (3 * K * y ^ 2) (by positivity)
        (hu.mono hpos) (fun w hw => ?_) ((t - t₀ : ℝ) : ℂ) (by linarith)
      · rw [show (t₀ + y * I : ℂ) + ((t - t₀ : ℝ) : ℂ) = t + y * I by push_cast; ring] at h1
        refine h1.trans ((mul_le_mul_of_nonneg_left ?_ hA).trans_eq
          (mul_assoc A (C / 2 + 6 * K) y).symm)
        have h2 : 3 * K * y ^ 2 * ‖((t - t₀ : ℝ) : ℂ)‖ / (y / 2) ≤ 6 * K * y := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3 * K * y ^ 2)]
        linarith
      · have hw' : ‖w‖ ≤ 13 / 8 * y := by
          have := norm_sub_norm_le w (t₀ + y * I)
          have := (mem_ball_iff_norm.1 hw).le
          linarith
        refine ⟨(hb w (hpos w hw)).1, (hb w (hpos w hw)).2.trans ?_⟩
        have h2 : ‖w‖ ^ 2 ≤ (13 / 8 * y) ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left h2 hK, mul_nonneg hK (mul_nonneg hz.le hz.le),
          mul_nonneg hK (mul_nonneg (sub_nonneg.2 h8) hz.le), mul_nonneg hK (sub_nonneg.2 h8)]
    -- the mean over a period
    have hcont : Continuous fun t : ℝ => u (t + y * I) :=
      hu.continuousOn.comp_continuous (by fun_prop) fun t => by simpa using hz
    have h1 : ‖(∫ t in (0 : ℝ)..1, u (t + y * I)) - u (t₀ + y * I)‖ ≤
        A * (C / 2 + 6 * K) * y := by
      have h2 : (∫ t in (0 : ℝ)..1, u (t + y * I)) - u (t₀ + y * I) =
          ∫ t in (0 : ℝ)..1, (u (t + y * I) - u (t₀ + y * I)) := by
        rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) (by simp)]
        simp
      rw [h2]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hosc' t ?_).trans_eq
        (by simp)
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    have h2 := norm_integral_sub_le hu hper (fun z hz => (hb z hz).1) (by linarith : 1 ≤ y)
    have h3 := norm_sub_norm_le (u (t₀ + y * I)) (∫ t in (0 : ℝ)..1, u (t + y * I))
    have h4 := norm_sub_norm_le (∫ t in (0 : ℝ)..1, u (t + y * I))
      (∫ t in (0 : ℝ)..1, u (t + (1 : ℝ) * I))
    rw [norm_sub_rev] at h3 h4
    nlinarith

end HolderDbar

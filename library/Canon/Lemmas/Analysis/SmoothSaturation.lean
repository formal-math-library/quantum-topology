/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth saturation of the identity

For a positive `η` the function `Real.smoothSaturation η` is odd and smooth, is the identity on
`[-η, η]`, has a slope in `[0, 1]`, and is constantly `2 * η` from `3 * η` on.

## Main definitions

* `Real.smoothSaturation`: the function.

## Main results

* `Real.smoothSaturation.contDiff`, `Real.smoothSaturation.monotone`,
  `Real.smoothSaturation.slope_mem`: smoothness and the slope.
* `Real.smoothSaturation.of_abs_le`, `Real.smoothSaturation.of_ge`,
  `Real.smoothSaturation.of_le_neg`: the three regimes.
-/

open Set MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace Real

/-- The slope of the saturation: `1` up to `η`, `0` from `3 * η` on, in absolute value. -/
def saturationSlope (η u : ℝ) : ℝ :=
  (1 - smoothTransition ((u - η) / (2 * η))) * (1 - smoothTransition ((-u - η) / (2 * η)))

/-- **The identity, smoothly saturated.** -/
def smoothSaturation (η x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, saturationSlope η u

namespace smoothSaturation

variable {η : ℝ}

theorem contDiff_slope (η : ℝ) : ContDiff ℝ ∞ (saturationSlope η) :=
  (contDiff_const.sub (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))).mul
    (contDiff_const.sub
      (smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).div_const _)))

theorem slope_mem (η u : ℝ) : saturationSlope η u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) (sub_nonneg.2 (smoothTransition.le_one _)),
    mul_le_one₀ (sub_le_self _ (smoothTransition.nonneg _))
      (sub_nonneg.2 (smoothTransition.le_one _)) (sub_le_self _ (smoothTransition.nonneg _))⟩

theorem slope_neg (η u : ℝ) : saturationSlope η (-u) = saturationSlope η u := by
  rw [saturationSlope, saturationSlope, neg_neg, mul_comm]

theorem slope_eq (hη : 0 < η) {u : ℝ} (hu : -η ≤ u) :
    saturationSlope η u = 1 - smoothTransition ((u - η) / (2 * η)) := by
  rw [saturationSlope, smoothTransition.zero_of_nonpos (x := (-u - η) / (2 * η))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero, mul_one]

theorem slope_eq_one (hη : 0 < η) {u : ℝ} (hu : |u| ≤ η) : saturationSlope η u = 1 := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hu
  rw [slope_eq hη h₀, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

theorem slope_eq_zero (hη : 0 < η) {u : ℝ} (hu : 3 * η ≤ |u|) : saturationSlope η u = 0 := by
  wlog h : 0 ≤ u generalizing u
  · rw [← slope_neg]
    exact this (by rwa [abs_neg]) (by linarith [not_le.1 h])
  rw [abs_of_nonneg h] at hu
  rw [slope_eq hη (by linarith), smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith)), sub_self]

theorem hasDerivAt (η x : ℝ) : HasDerivAt (smoothSaturation η) (saturationSlope η x) x :=
  integral_hasDerivAt_right ((contDiff_slope η).continuous.intervalIntegrable _ _)
    ((contDiff_slope η).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_slope η).continuous.continuousAt

theorem deriv_eq (η : ℝ) : deriv (smoothSaturation η) = saturationSlope η :=
  funext fun x => (hasDerivAt η x).deriv

theorem contDiff (η : ℝ) : ContDiff ℝ ∞ (smoothSaturation η) :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt η x).differentiableAt,
    (deriv_eq η).symm ▸ contDiff_slope η⟩

theorem monotone (η : ℝ) : Monotone (smoothSaturation η) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt η x).differentiableAt) fun x => by
    rw [deriv_eq]
    exact (slope_mem η x).1

theorem neg (η x : ℝ) : smoothSaturation η (-x) = -smoothSaturation η x := by
  have h := integral_comp_neg (f := saturationSlope η) (a := (0 : ℝ)) (b := x)
  simp only [slope_neg, neg_zero] at h
  rw [smoothSaturation, smoothSaturation, h, ← integral_symm]

theorem of_abs_le (hη : 0 < η) {x : ℝ} (hx : |x| ≤ η) : smoothSaturation η x = x := by
  rw [smoothSaturation, integral_congr (g := fun _ => 1) fun u hu => slope_eq_one hη ?_]
  · simp
  · refine le_trans ?_ hx
    rcases mem_uIcc.1 hu with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rw [abs_of_nonneg h₀]
      exact h₁.trans (le_abs_self x)
    · rw [abs_of_nonpos h₁]
      exact le_trans (by linarith) (neg_le_abs x)

theorem eq_add (η a x : ℝ) :
    smoothSaturation η x = smoothSaturation η a + ∫ u in a..x, saturationSlope η u :=
  (integral_add_adjacent_intervals ((contDiff_slope η).continuous.intervalIntegrable _ _)
    ((contDiff_slope η).continuous.intervalIntegrable _ _)).symm

/-- The two halves of the drop of the slope balance. -/
theorem integral_one_sub_smoothTransition :
    ∫ u in (0 : ℝ)..1, (1 - smoothTransition u) = 1 / 2 := by
  have hsymm : ∀ u : ℝ, 1 - smoothTransition u = smoothTransition (1 - u) := fun u => by
    have := smoothTransition.pos_denom u
    simp only [smoothTransition, sub_sub_cancel]
    rw [eq_div_iff (by linarith), sub_mul, div_mul_eq_mul_div, add_comm (expNegInvGlue (1 - u)),
      mul_div_assoc, div_self this.ne']
    ring
  have h₁ : ∫ u in (0 : ℝ)..1, (1 - smoothTransition u) =
      ∫ u in (0 : ℝ)..1, smoothTransition u := by
    simp only [hsymm]
    rw [integral_comp_sub_left smoothTransition]
    norm_num
  have h₂ := integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := smoothTransition) (a := 0) (b := 1)
    (μ := volume) intervalIntegrable_const (smoothTransition.continuous.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h₂
  linarith

theorem of_ge (hη : 0 < η) {x : ℝ} (hx : 3 * η ≤ x) : smoothSaturation η x = 2 * η := by
  have h₁ : smoothSaturation η η = η := of_abs_le hη (abs_of_pos hη).le
  have h₂ : ∫ u in η..3 * η, saturationSlope η u = η := by
    rw [integral_congr (g := fun u => (fun v => 1 - smoothTransition v) (u / (2 * η) - 1 / 2))
      fun u hu => ?_]
    · rw [integral_comp_div_sub (fun v => 1 - smoothTransition v) (by linarith : (2 : ℝ) * η ≠ 0),
        show η / (2 * η) - 1 / 2 = 0 by field_simp; ring,
        show 3 * η / (2 * η) - 1 / 2 = 1 by field_simp; ring, integral_one_sub_smoothTransition,
        smul_eq_mul]
      ring
    · rw [uIcc_of_le (by linarith)] at hu
      show saturationSlope η u = 1 - smoothTransition (u / (2 * η) - 1 / 2)
      rw [slope_eq hη (by linarith [hu.1]), show (u - η) / (2 * η) = u / (2 * η) - 1 / 2 by
        field_simp]
  have h₃ : ∫ u in (3 * η)..x, saturationSlope η u = 0 := by
    rw [integral_congr (g := fun _ => 0) fun u hu => slope_eq_zero hη ?_]
    · simp
    · rw [uIcc_of_le hx] at hu
      exact hu.1.trans (le_abs_self u)
  rw [eq_add η (3 * η), eq_add η η (3 * η), h₁, h₂, h₃]
  ring

theorem of_le_neg (hη : 0 < η) {x : ℝ} (hx : x ≤ -(3 * η)) : smoothSaturation η x = -(2 * η) := by
  rw [← neg_neg x, neg, of_ge hη (by linarith)]

theorem abs_le (hη : 0 < η) (x : ℝ) : |smoothSaturation η x| ≤ 2 * η := by
  have hu : smoothSaturation η x ≤ 2 * η :=
    (monotone η (le_max_left x (3 * η))).trans (of_ge hη (le_max_right _ _)).le
  have hl : -(2 * η) ≤ smoothSaturation η x :=
    (of_le_neg hη (min_le_right x (-(3 * η)))).ge.trans (monotone η (min_le_left _ _))
  exact _root_.abs_le.2 ⟨hl, hu⟩

theorem nonneg (hη : 0 < η) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ smoothSaturation η x := by
  simpa [of_abs_le hη (show |(0 : ℝ)| ≤ η by simpa using hη.le)] using monotone η hx

theorem le_self {x : ℝ} (η : ℝ) (hx : 0 ≤ x) : smoothSaturation η x ≤ x := by
  simpa [smoothSaturation] using integral_mono_on (g := fun _ => (1 : ℝ)) hx
    ((contDiff_slope η).continuous.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
    fun u _ => (slope_mem η u).2

/-- The saturation is `1`-Lipschitz. -/
theorem sub_le (η : ℝ) {x y : ℝ} (h : x ≤ y) :
    smoothSaturation η y - smoothSaturation η x ≤ y - x := by
  rw [eq_add η x y, add_sub_cancel_left]
  simpa using integral_mono_on (g := fun _ => (1 : ℝ)) h
    ((contDiff_slope η).continuous.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
    fun u _ => (slope_mem η u).2

end smoothSaturation

end Real

end

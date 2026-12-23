/-
The radius of the line of a cap with a single top.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A line with one top

The line of depth one in a half-disc may be chosen high in the middle, so that its height
`r φ sin φ` has a single, nondegenerate, top over the centre.

## Main definitions

* `DefectTQFT.FRS.IsHandleRadius r`: the conditions.

## Main results

* `DefectTQFT.FRS.exists_handleRadius`: such a radius exists.
-/

open Set Real
open scoped ContDiff
open MonotoneInterpolation (switch switch_of_ge switch_nonneg switch_le_one contDiff_switch)

noncomputable section

namespace DefectTQFT.FRS

/-- A line of depth one whose height has a single nondegenerate top, high over the middle. -/
structure IsHandleRadius (r : ℝ → ℝ) : Prop extends IsLineRadius r where
  high : ∀ φ, |cos φ| ≤ 1 / 2 → 4 / 5 ≤ r φ
  rise : ∀ φ, 0 < cos φ → 0 < deriv (fun φ => r φ * sin φ) φ
  top : iteratedDeriv 2 (fun φ => r φ * sin φ) (π / 2) < 0

/-- **A radius with one top.** -/
theorem exists_handleRadius : ∃ r, IsHandleRadius r := by
  have hab : (1 / 5 : ℝ) < 1 / 4 := by norm_num
  set G : ℝ → ℝ := fun s => ∫ x in (1 / 4 : ℝ)..s, switch (1 / 5) (1 / 4) x with hG
  set g : ℝ → ℝ := fun s => 1 / 4 + G s with hg
  have hgd : ∀ s, HasDerivAt g (switch (1 / 5) (1 / 4) s) s := fun s => by
    have hc := (contDiff_switch (1 / 5) (1 / 4)).continuous
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have hgs : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.2 ⟨fun s => (hgd s).differentiableAt,
    by rw [show deriv g = switch (1 / 5) (1 / 4) from funext fun s => (hgd s).deriv]
       exact contDiff_switch _ _⟩
  have hg4 : g (1 / 4) = 1 / 4 := by simp [hg, hG]
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hgd fun s => switch_nonneg _ _ s
  have hge : ∀ s, 1 / 4 ≤ s → g s = s := fun s hs => by
    have h : G s = s - 1 / 4 := by
      rw [hG]
      show ∫ x in (1 / 4 : ℝ)..s, switch (1 / 5) (1 / 4) x = _
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx => switch_of_ge hab
        (by rw [uIcc_of_le hs] at hx; exact hx.1)]
      simp
    simp only [hg, h]
    ring
  have hlow : ∀ s, 0 ≤ s → 1 / 5 ≤ g s := fun s hs => by
    refine le_trans ?_ (hmono (le_trans le_rfl hs))
    have h0 : g (1 / 5) = g 0 :=
      constant_of_has_deriv_right_zero hgs.continuous.continuousOn (fun x hx => by
        have h := (hgd x).hasDerivWithinAt (s := Ici x)
        rwa [MonotoneInterpolation.switch_of_le hab hx.2.le] at h)
        _ (right_mem_Icc.2 (by norm_num))
    rw [← h0]
    have h2 : g (1 / 4) - g (1 / 5) ≤ 1 * (1 / 4 - 1 / 5) :=
      (convex_Icc (1 / 5 : ℝ) (1 / 4)).image_sub_le_mul_sub_of_deriv_le
        hgs.continuous.continuousOn (hgs.differentiable (by simp)).differentiableOn
        (fun x _ => (hgd x).deriv.le.trans (switch_le_one _ _ x))
        _ (left_mem_Icc.2 hab.le) _ (right_mem_Icc.2 hab.le) hab.le
    linarith
  have hpos : ∀ φ, 0 < g (cos φ ^ 2) := fun φ => by linarith [hlow _ (sq_nonneg (cos φ))]
  set r : ℝ → ℝ := fun φ => 2 / 5 / √(g (cos φ ^ 2)) with hr
  have hrs : ContDiff ℝ ∞ r := contDiff_const.div
    ((hgs.comp (contDiff_cos.pow 2)).sqrt fun φ => (hpos φ).ne')
    fun φ => (sqrt_pos.2 (hpos φ)).ne'
  have hz : ∀ φ, HasDerivAt (fun φ => r φ * sin φ)
      (2 / 5 * cos φ * (g (cos φ ^ 2) + sin φ ^ 2 * switch (1 / 5) (1 / 4) (cos φ ^ 2)) /
        (g (cos φ ^ 2) * √(g (cos φ ^ 2)))) φ := fun φ => by
    have h1 : HasDerivAt (fun φ => g (cos φ ^ 2))
        (switch (1 / 5) (1 / 4) (cos φ ^ 2) * (2 * cos φ * -sin φ)) φ :=
      HasDerivAt.comp (h₂ := g) φ (hgd (cos φ ^ 2))
        (show HasDerivAt (fun φ => cos φ ^ 2) (2 * cos φ * -sin φ) φ from
          ((hasDerivAt_cos φ).pow 2).congr_deriv (by simp))
    have h2 : HasDerivAt (fun φ => r φ * sin φ)
        ((0 * √(g (cos φ ^ 2)) - 2 / 5 * (switch (1 / 5) (1 / 4) (cos φ ^ 2) *
            (2 * cos φ * -sin φ) / (2 * √(g (cos φ ^ 2))))) / √(g (cos φ ^ 2)) ^ 2 * sin φ +
          2 / 5 / √(g (cos φ ^ 2)) * cos φ) φ :=
      ((hasDerivAt_const φ (2 / 5 : ℝ)).div (h1.sqrt (hpos φ).ne')
        (sqrt_pos.2 (hpos φ)).ne').mul (hasDerivAt_sin φ)
    refine h2.congr_deriv ?_
    have hs := (sqrt_pos.2 (hpos φ)).ne'
    have hgne := (hpos φ).ne'
    field_simp
    rw [sq_sqrt (hpos φ).le]
    ring
  refine ⟨r, ⟨hrs, fun φ => ?_, fun φ => ?_, fun φ => ?_, fun φ hφ => ?_⟩, fun φ hφ => ?_,
    fun φ hφ => ?_, ?_⟩
  · have h5 := hlow _ (sq_nonneg (cos φ))
    have h1 : g (cos φ ^ 2) ≤ 1 := by
      refine le_trans (hmono (cos_sq_le_one φ)) ?_
      rw [hge 1 (by norm_num)]
    refine ⟨le_div_self (by norm_num) (sqrt_pos.2 (hpos φ)) (sqrt_le_one.2 h1), ?_⟩
    rw [hr]
    show 2 / 5 / _ < 1
    rw [div_lt_one (sqrt_pos.2 (hpos φ)), lt_sqrt (by norm_num)]
    linarith
  · simp only [hr, cos_neg]
  · simp only [hr, cos_pi_sub, neg_sq]
  · have h4 : 1 / 4 ≤ cos φ ^ 2 := by nlinarith [sq_abs (cos φ)]
    simp only [hr, hge _ h4, sqrt_sq_eq_abs]
    exact div_mul_cancel₀ _ (by linarith)
  · have h4 : g (cos φ ^ 2) ≤ 1 / 4 :=
      hg4 ▸ hmono (by nlinarith [sq_abs (cos φ), abs_nonneg (cos φ)])
    show 4 / 5 ≤ 2 / 5 / _
    rw [le_div_iff₀ (sqrt_pos.2 (hpos φ))]
    have := sqrt_le_sqrt h4
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)] at this
    linarith
  · rw [(hz φ).deriv]
    exact div_pos (mul_pos (by positivity) (add_pos_of_pos_of_nonneg (hpos φ)
      (mul_nonneg (sq_nonneg _) (switch_nonneg _ _ _))))
      (mul_pos (hpos φ) (sqrt_pos.2 (hpos φ)))
  · rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun φ => (hz φ).deriv]
    set h : ℝ → ℝ := fun φ => 2 / 5 *
      (g (cos φ ^ 2) + sin φ ^ 2 * switch (1 / 5) (1 / 4) (cos φ ^ 2)) /
        (g (cos φ ^ 2) * √(g (cos φ ^ 2))) with hh
    have hgc : ContDiff ℝ ∞ fun φ => g (cos φ ^ 2) := hgs.comp (contDiff_cos.pow 2)
    have hhs : ContDiff ℝ ∞ h := (contDiff_const.mul (hgc.add ((contDiff_sin.pow 2).mul
        ((contDiff_switch _ _).comp (contDiff_cos.pow 2))))).div
      (hgc.mul (hgc.sqrt fun φ => (hpos φ).ne'))
      fun φ => (mul_pos (hpos φ) (sqrt_pos.2 (hpos φ))).ne'
    rw [show (fun φ => 2 / 5 * cos φ *
        (g (cos φ ^ 2) + sin φ ^ 2 * switch (1 / 5) (1 / 4) (cos φ ^ 2)) /
          (g (cos φ ^ 2) * √(g (cos φ ^ 2)))) = fun φ => cos φ * h φ from
      funext fun φ => by simp only [hh]; ring,
      (show HasDerivAt (fun φ => cos φ * h φ) _ (π / 2) from
        (hasDerivAt_cos _).mul (hhs.differentiable (by simp) (π / 2)).hasDerivAt).deriv]
    have h0 : 0 < h (π / 2) := div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (hpos _)
      (mul_nonneg (sq_nonneg _) (switch_nonneg _ _ _))))
      (mul_pos (hpos _) (sqrt_pos.2 (hpos _)))
    simp [h0]

end DefectTQFT.FRS

end

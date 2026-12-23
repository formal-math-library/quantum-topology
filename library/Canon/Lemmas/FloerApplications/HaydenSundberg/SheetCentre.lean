/-
The sheet of the pair near the centres of the bores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetPoints

/-!
# The sheet near the centres

At the middle of its window the rise has the slope two in the unit of the window and no second
derivative, so within `1/500` of the centre of a bore the sheet is the tangent line up to `1/2000`.

## Main results

* `FarFloer.HaydenSundberg.abs_pairX_sub_tangent_band_le`,
  `FarFloer.HaydenSundberg.abs_pairX_sub_tangent_arch_le`.
-/

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Near the middle the transition is close to its tangent. -/
theorem abs_smoothTransition_sub_tangent_le {h : ℝ} (hh : |h| ≤ 1/5000) :
    |Real.smoothTransition (1/2 + h) - (1/2 + 2 * h)| ≤ 1/2000000 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hh
  set g := 1 / (1/2 + h) - 1 / (1/2 - h) with hg
  have e : Real.smoothTransition (1/2 + h) = 1 / (1 + Real.exp g) := by
    rw [Real.smoothTransition, expNegInvGlue, expNegInvGlue, if_neg (by linarith),
      if_neg (by linarith), show (1 : ℝ) - (1/2 + h) = 1/2 - h by ring,
      show -(1/2 - h)⁻¹ = g + -(1/2 + h)⁻¹ by rw [hg, one_div, one_div]; ring, Real.exp_add,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hh2 : 0 < 1/4 - h ^ 2 := by nlinarith
  have hg' : (g + 8 * h) * (1/4 - h ^ 2) = -8 * h ^ 3 := by
    have hp : (1/2 + h : ℝ) ≠ 0 := by linarith
    have hm : (1/2 - h : ℝ) ≠ 0 := by linarith
    rw [hg, div_sub_div _ _ hp hm, show (1/4 : ℝ) - h ^ 2 = (1/2 + h) * (1/2 - h) by ring, add_mul,
      div_mul_cancel₀ _ (mul_ne_zero hp hm)]
    ring
  have hg₁ : |g + 8 * h| ≤ 1/1000000000 := by
    have hsq : h ^ 2 ≤ 1/25000000 := by nlinarith
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg h),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg h)]
  obtain ⟨a₁, a₂⟩ := abs_le.1 hg₁
  have hgle : |g| ≤ 1/600 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨g₁, g₂⟩ := abs_le.1 hgle
  have hb := Real.exp_bound (x := g) (hgle.trans (by norm_num)) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have hg3 : |g| ^ 3 ≤ 1/216000000 :=
    (pow_le_pow_left₀ (abs_nonneg g) hgle 3).trans (by norm_num)
  obtain ⟨r₁, r₂⟩ := abs_le.1 (hb.trans (mul_le_mul_of_nonneg_right hg3 (by norm_num)))
  have hg2 : g ^ 2 ≤ 1/360000 := by nlinarith
  rw [e, div_sub' (by positivity), abs_div,
    abs_of_pos (show (0 : ℝ) < 1 + Real.exp g by positivity),
    div_le_iff₀ (by positivity)]
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith

/-- The rise near the middle of its window. -/
theorem abs_rise_sub_tangent_le {c y : ℝ} (hy : |y - c| ≤ 1/500) :
    |rise (c - 5) (c + 5) y - (1/2 + (y - c) / 5)| ≤ 1/2000000 := by
  have h := abs_smoothTransition_sub_tangent_le (h := (y - c) / 10) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith)
  have e := rise_share (show c - 5 < c + 5 by linarith) (1/2 + (y - c) / 10)
  rw [show c - 5 + (1/2 + (y - c) / 10) * (c + 5 - (c - 5)) = y by ring] at e
  rwa [← e, show 2 * ((y - c) / 10) = (y - c) / 5 by ring] at h

/-- **The sheet at the centre of the bore of the band.** -/
theorem abs_pairX_sub_tangent_band_le {y : ℝ} (hy : |y - 3250| ≤ 1/500) :
    |pairX y - (803/2 + 137/5 * (y - 3250))| ≤ 1/2000 := by
  have h := abs_rise_sub_tangent_le hy
  norm_num at h
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  obtain ⟨y₁, y₂⟩ := abs_le.1 hy
  rw [pairX_band (by linarith) (by linarith)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The sheet at the centre of the bore of the arch.** -/
theorem abs_pairX_sub_tangent_arch_le {y : ℝ} (hy : |y - 3550| ≤ 1/500) :
    |pairX y - (250 + 120 * (y - 3550))| ≤ 1/2000 := by
  have h := abs_rise_sub_tangent_le hy
  norm_num at h
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  obtain ⟨y₁, y₂⟩ := abs_le.1 hy
  rw [pairX_arch (by linarith)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FarFloer.HaydenSundberg

end

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The profile of the kink

The kink goes up to the height `1/4`, back down to `-1/4` and up again, along `sin a / 4` on
`[0, 2π]` and with the heights `-∞` and `∞` at its ends.  Mixed with the sine by a weight it
becomes the profile of the round circle; the only parameters at which the height turns stay
`π/2` and `3π/2`.

## Main definitions

* `CobordismGeneral.Rotation.kinkBend`: what is added to the sine outside `[0, 2π]`.
* `CobordismGeneral.Rotation.kinkMix w`, `kinkHeight`: the heights of the mixture and of the kink.
* `CobordismGeneral.Rotation.kinkAngle`: the negative turn of the frame over `[0, 2π]`.
* `CobordismGeneral.Rotation.arcPos w`, `arcAngle w`: the position and the angle of the mixture.

## Main results

* `CobordismGeneral.Rotation.deriv_kinkMix_ne_zero`: the turning parameters.
-/

open Real

open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

/-- The product of a number with its smooth transition: zero for negative numbers and the identity
from one on. -/
def ramp (x : ℝ) : ℝ := x * smoothTransition x

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul smoothTransition.contDiff

/-- The ramp vanishes at numbers that are not positive. -/
theorem ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  simp [ramp, smoothTransition.zero_of_nonpos h]

/-- The ramp is nonnegative. -/
theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  rcases le_or_gt x 0 with h | h
  · rw [ramp_of_nonpos h]
  · exact mul_nonneg h.le (smoothTransition.nonneg x)

/-- The ramp is the identity from one on. -/
theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = x := by
  simp [ramp, smoothTransition.one_of_one_le h]

/-- The ramp is monotone. -/
theorem monotone_ramp : Monotone ramp := by
  intro x y h
  rcases le_or_gt x 0 with hx | hx
  · rw [ramp_of_nonpos hx]; exact ramp_nonneg y
  · exact mul_le_mul h (smoothTransition.monotone h) (smoothTransition.nonneg x) (hx.le.trans h)

/-- What is added to the height `sin a / 4` outside `[0, 2π]`. -/
def kinkBend (a : ℝ) : ℝ := (ramp (a - 2 * π) - ramp (-a)) / 2

/-- The mixture of the kink, at the weight zero, with the sine, at the weight one. -/
def kinkMix (w a : ℝ) : ℝ := sin a / 4 + (1 - w) * kinkBend a

/-- The height of the kink. -/
def kinkHeight (a : ℝ) : ℝ := kinkMix 0 a

/-- The bend is smooth. -/
theorem contDiff_kinkBend : ContDiff ℝ ∞ kinkBend :=
  ((contDiff_ramp.comp (contDiff_id.sub contDiff_const)).sub
    (contDiff_ramp.comp contDiff_neg)).div_const 2

/-- The bend is monotone. -/
theorem monotone_kinkBend : Monotone kinkBend := fun a b h => by
  have h1 := monotone_ramp (sub_le_sub_right h (2 * π))
  have h2 := monotone_ramp (neg_le_neg h)
  simp only [kinkBend]
  linarith

/-- The bend vanishes on `[0, 2π]`. -/
theorem kinkBend_eq_zero {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 2 * π) : kinkBend a = 0 := by
  simp [kinkBend, ramp_of_nonpos (sub_nonpos.2 h₁), ramp_of_nonpos (neg_nonpos.2 h₀)]

/-- The bend is nonpositive up to `2π`. -/
theorem kinkBend_nonpos {a : ℝ} (h : a ≤ 2 * π) : kinkBend a ≤ 0 := by
  have := ramp_nonneg (-a)
  simp only [kinkBend, ramp_of_nonpos (sub_nonpos.2 h)]
  linarith

/-- The bend is nonnegative from zero on. -/
theorem kinkBend_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ kinkBend a := by
  have := ramp_nonneg (a - 2 * π)
  simp only [kinkBend, ramp_of_nonpos (neg_nonpos.2 h)]
  linarith

/-- The bend up to `-1`. -/
theorem kinkBend_of_le {a : ℝ} (h : a ≤ -1) : kinkBend a = a / 2 := by
  rw [kinkBend, ramp_of_one_le (le_neg.1 h), ramp_of_nonpos (by linarith [pi_pos])]
  ring

/-- The bend from `2π + 1` on. -/
theorem kinkBend_of_ge {a : ℝ} (h : 2 * π + 1 ≤ a) : kinkBend a = (a - 2 * π) / 2 := by
  rw [kinkBend, ramp_of_one_le (by linarith), ramp_of_nonpos (by linarith [pi_pos]), sub_zero]

/-- The slope of the bend below `-1`, above `2π + 1` and between `0` and `2π`. -/
theorem deriv_kinkBend (a : ℝ) :
    (a < -1 → deriv kinkBend a = 1 / 2) ∧ (2 * π + 1 < a → deriv kinkBend a = 1 / 2) ∧
      (0 < a → a < 2 * π → deriv kinkBend a = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h₀ h₁ => ?_⟩
  · have e : kinkBend =ᶠ[𝓝 a] fun b => b / 2 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun b hb => kinkBend_of_le (le_of_lt hb)
    rw [e.deriv_eq]
    simp
  · have e : kinkBend =ᶠ[𝓝 a] fun b => (b - 2 * π) / 2 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun b hb => kinkBend_of_ge (le_of_lt hb)
    rw [e.deriv_eq]
    simp
  · have e : kinkBend =ᶠ[𝓝 a] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds h₀ h₁) fun b hb =>
        kinkBend_eq_zero hb.1.le hb.2.le
    rw [e.deriv_eq, deriv_const]

/-- Up to `2π` the mixture is at most a quarter of the sine. -/
theorem kinkMix_le {w a : ℝ} (hw : w ≤ 1) (h : a ≤ 2 * π) : kinkMix w a ≤ sin a / 4 := by
  have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw) (kinkBend_nonpos h)
  simp only [kinkMix]
  linarith

/-- From zero on the mixture is at least a quarter of the sine. -/
theorem le_kinkMix {w a : ℝ} (hw : w ≤ 1) (h : 0 ≤ a) : sin a / 4 ≤ kinkMix w a := by
  have := mul_nonneg (sub_nonneg.2 hw) (kinkBend_nonneg h)
  simp only [kinkMix]
  linarith

/-- On `[0, 2π]` every mixture is a quarter of the sine. -/
theorem kinkMix_of_mem {w a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 2 * π) : kinkMix w a = sin a / 4 := by
  simp [kinkMix, kinkBend_eq_zero h₀ h₁]

/-- The height of the kink below `-1`. -/
theorem kinkHeight_le {a : ℝ} (h : a ≤ -1) : kinkHeight a ≤ (1 + 2 * a) / 4 := by
  have := sin_le_one a
  rw [kinkHeight, kinkMix, kinkBend_of_le h]
  linarith

/-- The height of the kink above `2π + 1`. -/
theorem le_kinkHeight {a : ℝ} (h : 2 * π + 1 ≤ a) :
    (2 * (a - 2 * π) - 1) / 4 ≤ kinkHeight a := by
  have := neg_one_le_sin a
  rw [kinkHeight, kinkMix, kinkBend_of_ge h]
  linarith

/-- The slope of the mixture. -/
theorem deriv_kinkMix (w a : ℝ) :
    deriv (kinkMix w) a = cos a / 4 + (1 - w) * deriv kinkBend a :=
  (((hasDerivAt_sin a).div_const 4).add
    (((contDiff_kinkBend.differentiable (by simp) a).hasDerivAt).const_mul (1 - w))).deriv

/-- Away from `π/2` and `3π/2` the mixture has a slope, at every parameter for the kink itself
and within one turn for every weight. -/
theorem deriv_kinkMix_ne_zero {w a : ℝ} (hw : w ≤ 1)
    (h : w = 0 ∨ a ∈ Set.Ioo (-(π / 2)) (5 * π / 2))
    (h₁ : a ≠ π / 2) (h₂ : a ≠ 3 * π / 2) : deriv (kinkMix w) a ≠ 0 := by
  rw [deriv_kinkMix]
  have hm := mul_nonneg (sub_nonneg.2 hw) (monotone_kinkBend.deriv_nonneg (x := a))
  obtain ⟨hd₁, hd₂, hd₃⟩ := deriv_kinkBend a
  have hπ := pi_gt_three
  rcases lt_or_ge (π / 2) a with hl | hl
  · rcases lt_or_ge a (3 * π / 2) with hr | hr
    · rw [hd₃ (by linarith) (by linarith), mul_zero, add_zero]
      exact div_ne_zero (cos_neg_of_pi_div_two_lt_of_lt hl (by linarith)).ne four_ne_zero
    · have hr' : 3 * π / 2 < a := lt_of_le_of_ne hr h₂.symm
      rcases lt_or_ge a (5 * π / 2) with hu | hu
      · have hc : 0 < cos (a - 2 * π) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [cos_sub_two_pi] at hc
        linarith
      · have h0 : w = 0 := h.resolve_right fun h' => absurd h'.2 (not_lt.2 hu)
        rw [h0, hd₂ (by linarith)]
        linarith [neg_one_le_cos a]
  · have hl' : a < π / 2 := lt_of_le_of_ne hl h₁
    rcases lt_or_ge (-(π / 2)) a with hu | hu
    · linarith [cos_pos_of_mem_Ioo (x := a) ⟨hu, hl'⟩]
    · have h0 : w = 0 := h.resolve_right fun h' => absurd h'.1 (not_lt.2 hu)
      rw [h0, hd₁ (by linarith)]
      linarith [neg_one_le_cos a]

/-- The sine at three quarters of a turn. -/
theorem sin_three_pi_div_two : sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]

/-- The first turning value. -/
theorem kinkMix_pi_div_two (w : ℝ) : kinkMix w (π / 2) = 1 / 4 := by
  rw [kinkMix_of_mem (by positivity) (by linarith [pi_pos]), sin_pi_div_two]

/-- The second turning value. -/
theorem kinkMix_three_pi_div_two (w : ℝ) : kinkMix w (3 * π / 2) = -(1 / 4) := by
  rw [kinkMix_of_mem (by positivity) (by linarith [pi_pos]), sin_three_pi_div_two]
  norm_num

/-- The angle of the frame along the kink: one negative turn over `[0, 2π]`. -/
def kinkAngle : C(ℝ, ℝ) := ⟨fun a => -max 0 (min a (2 * π)), by fun_prop⟩

/-- The position on the way from the kink (`w = 0`) to the round circle (`w = 1`). -/
def arcPos (w a : ℝ) : Fin 2 → ℝ := ![-(w * cos a / 4), (1 - w) * a]

/-- The angle on the way from the kink to the round circle. -/
def arcAngle (w : ℝ) : C(ℝ, ℝ) := ⟨fun a => (1 - w) * kinkAngle a - w * a, by fun_prop⟩

/-- The position is smooth. -/
theorem contDiff_arcPos (w : ℝ) : ContDiff ℝ ∞ (arcPos w) := by
  refine contDiff_pi.2 fun c => ?_
  fin_cases c
  · exact ((contDiff_const.mul contDiff_cos).div_const 4).neg
  · exact contDiff_const.mul contDiff_id

end CobordismGeneral.Rotation

end

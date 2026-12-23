import Canon.Lemmas.CobordismGeneral.Rotation.KinkProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The monotone pieces of a kink

The profile of the kink and the heights mixing it with a quarter of the sine are monotone between
their two turning parameters. This file locates where they are small and extends each monotone
piece near such a place to an increasing function on the whole line.

## Main definitions

* `CobordismGeneral.Rotation.bandHeight m w`, `lowHeight`, `highHeight`: increasing extensions.

## Main results

* `CobordismGeneral.Rotation.kinkMix_band`, `eq_of_abs_bandHeight_le`: where the heights are
  small.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

/-! ### The slope of the ramp -/

/-- The ramp is differentiable. -/
theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (deriv ramp x) x :=
  (contDiff_ramp.differentiable (by simp) x).hasDerivAt

/-- The slope of the ramp is at least the transition. -/
theorem smoothTransition_le_deriv_ramp (x : ℝ) : Real.smoothTransition x ≤ deriv ramp x := by
  rcases le_or_gt x 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    exact monotone_ramp.deriv_nonneg
  · have hT : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
    have hd : deriv ramp x = Real.smoothTransition x + x * deriv Real.smoothTransition x :=
      ((hasDerivAt_id x).mul hT).deriv.trans (by simp)
    rw [hd]
    exact le_add_of_nonneg_right (mul_nonneg h.le Real.smoothTransition.monotone.deriv_nonneg)

/-- The slope of the ramp is nonnegative. -/
theorem deriv_ramp_nonneg (x : ℝ) : 0 ≤ deriv ramp x := monotone_ramp.deriv_nonneg

/-- The slope of the ramp is at least `1` from `1` on. -/
theorem one_le_deriv_ramp {x : ℝ} (hx : 1 ≤ x) : 1 ≤ deriv ramp x := by
  simpa [Real.smoothTransition.one_of_one_le hx] using smoothTransition_le_deriv_ramp x

/-! ### The heights and the angle -/

/-- The heights are smooth in both variables. -/
theorem contDiff_kinkMix : ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkMix p.1 p.2 :=
  ((Real.contDiff_sin.comp contDiff_snd).div_const 4).add
    ((contDiff_const.sub contDiff_fst).mul (contDiff_kinkBend.comp contDiff_snd))

/-- The height of the kink is smooth. -/
theorem contDiff_kinkHeight : ContDiff ℝ ∞ kinkHeight :=
  ((Real.contDiff_sin.div_const 4).add (contDiff_const.mul contDiff_kinkBend) :
    ContDiff ℝ ∞ fun a => Real.sin a / 4 + (1 - 0) * kinkBend a)

/-- The slope of the bend. -/
theorem hasDerivAt_kinkBend (a : ℝ) :
    HasDerivAt kinkBend ((deriv ramp (a - 2 * Real.pi) + deriv ramp (-a)) / 2) a := by
  have h1 := (hasDerivAt_ramp (a - 2 * Real.pi)).comp a ((hasDerivAt_id a).sub_const (2 * Real.pi))
  have h2 := (hasDerivAt_ramp (-a)).comp a (hasDerivAt_id a).neg
  exact ((h1.sub h2).div_const 2).congr_deriv (by ring)

/-- The slope of the bend is nonnegative. -/
theorem deriv_kinkBend_nonneg (a : ℝ) : 0 ≤ deriv kinkBend a := monotone_kinkBend.deriv_nonneg

/-- The slope of a height. -/
theorem hasDerivAt_kinkMix (w a : ℝ) :
    HasDerivAt (kinkMix w) (Real.cos a / 4 + (1 - w) * deriv kinkBend a) a :=
  ((Real.hasDerivAt_sin a).div_const 4).add
    ((contDiff_kinkBend.differentiable (by simp) a).hasDerivAt.const_mul (1 - w))

/-- The heights increase where the cosine is positive. -/
theorem deriv_kinkMix_pos {w a : ℝ} (hw : w ≤ 1) (ha : 0 < Real.cos a) :
    0 < deriv (kinkMix w) a := by
  rw [(hasDerivAt_kinkMix w a).deriv]
  nlinarith [deriv_kinkBend_nonneg a]

/-- The height of the kink increases before `π/2`. -/
theorem deriv_kinkHeight_pos_left {a : ℝ} (ha : a < Real.pi / 2) : 0 < deriv kinkHeight a := by
  by_cases hc : -(Real.pi / 2) < a
  · exact deriv_kinkMix_pos zero_le_one (Real.cos_pos_of_mem_Ioo ⟨hc, ha⟩)
  · rw [show kinkHeight = kinkMix 0 from rfl, (hasDerivAt_kinkMix 0 a).deriv,
      (hasDerivAt_kinkBend a).deriv]
    have h1 : (1 : ℝ) ≤ deriv ramp (-a) := one_le_deriv_ramp (by linarith [Real.pi_gt_three])
    linarith [deriv_ramp_nonneg (a - 2 * Real.pi), Real.neg_one_le_cos a]

/-- The height of the kink increases after `3π/2`. -/
theorem deriv_kinkHeight_pos_right {a : ℝ} (ha : 3 * Real.pi / 2 < a) :
    0 < deriv kinkHeight a := by
  by_cases hc : a < 5 * Real.pi / 2
  · refine deriv_kinkMix_pos zero_le_one ?_
    rw [← Real.cos_sub_two_pi a]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  · rw [show kinkHeight = kinkMix 0 from rfl, (hasDerivAt_kinkMix 0 a).deriv,
      (hasDerivAt_kinkBend a).deriv]
    have h1 : (1 : ℝ) ≤ deriv ramp (a - 2 * Real.pi) :=
      one_le_deriv_ramp (by linarith [Real.pi_gt_three])
    linarith [deriv_ramp_nonneg (-a), Real.neg_one_le_cos a]

/-- A sine at most `1/4` on a quarter turn has its parameter below `1/2`. -/
theorem lt_half_of_sin_le {b : ℝ} (hb : b ≤ Real.pi / 2) (hs : Real.sin b ≤ 1 / 4) : b < 1 / 2 := by
  by_contra hc
  push Not at hc
  have h2 : Real.sin (1 / 2 : ℝ) ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hc
  linarith [Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num)]

/-- Near the start of the period a small height lies within `1/2` of it. -/
theorem kinkMix_band {w a : ℝ} (hw : w ≤ 1) (h0 : -(Real.pi / 2) ≤ a) (h1 : a ≤ Real.pi / 2)
    (ha : |kinkMix w a| ≤ 1 / 16) : -(1 / 2) < a ∧ a < 1 / 2 := by
  obtain ⟨hl, hr⟩ := abs_le.1 ha
  have hp := Real.pi_pos
  rcases le_total a 0 with h | h
  · have hs : -(1 / 4) ≤ Real.sin a := by
      have := kinkBend_nonpos (a := a) (by linarith)
      simp only [kinkMix] at hl
      nlinarith
    have hn : -a < 1 / 2 := lt_half_of_sin_le (by linarith) (by rw [Real.sin_neg]; linarith)
    constructor <;> linarith
  · have hs : Real.sin a ≤ 1 / 4 := by
      simp only [kinkMix, kinkBend_eq_zero h (by linarith)] at hr
      linarith
    exact ⟨by linarith, lt_half_of_sin_le h1 hs⟩

/-- Near the end of the period a small height lies within `1/2` of it. -/
theorem kinkMix_band_two_pi {w a : ℝ} (hw : w ≤ 1) (h0 : 3 * Real.pi / 2 ≤ a)
    (h1 : a ≤ 5 * Real.pi / 2) (ha : |kinkMix w a| ≤ 1 / 16) :
    2 * Real.pi - 1 / 2 < a ∧ a < 2 * Real.pi + 1 / 2 := by
  obtain ⟨hl, hr⟩ := abs_le.1 ha
  have hp := Real.pi_pos
  have hsin : Real.sin a = Real.sin (a - 2 * Real.pi) := (Real.sin_sub_two_pi a).symm
  rcases le_total a (2 * Real.pi) with h | h
  · have hs : -(1 / 4) ≤ Real.sin (a - 2 * Real.pi) := by
      simp only [kinkMix, kinkBend_eq_zero (by linarith : 0 ≤ a) h] at hl
      linarith
    have hn : -(a - 2 * Real.pi) < 1 / 2 :=
      lt_half_of_sin_le (by linarith) (by rw [Real.sin_neg]; linarith)
    constructor <;> linarith
  · have hs : Real.sin (a - 2 * Real.pi) ≤ 1 / 4 := by
      have := kinkBend_nonneg (a := a) (by linarith)
      simp only [kinkMix] at hr
      nlinarith
    have hn : a - 2 * Real.pi < 1 / 2 := lt_half_of_sin_le (by linarith) hs
    constructor <;> linarith

/-! ### Increasing extensions -/

/-- A bend upwards after `c`. -/
def rightBend (c a : ℝ) : ℝ := ramp (2 * (a - c)) / 4

/-- A bend downwards before `c`. -/
def leftBend (c a : ℝ) : ℝ := -ramp (2 * (c - a)) / 4

/-- The increasing extension of the heights around the parameter `m`. -/
def bandHeight (m w a : ℝ) : ℝ :=
  kinkMix w a + leftBend (m - 1 / 2) a + rightBend (m + 1 / 2) a

/-- The increasing extension of the kink before `π/2`. -/
def lowHeight (a : ℝ) : ℝ := kinkHeight a + rightBend (1 / 2) a

/-- The increasing extension of the kink after `3π/2`. -/
def highHeight (a : ℝ) : ℝ := kinkHeight a + leftBend (2 * Real.pi - 1 / 2) a

/-- The slope of a bend upwards. -/
theorem hasDerivAt_rightBend (c a : ℝ) :
    HasDerivAt (rightBend c) (deriv ramp (2 * (a - c)) / 2) a := by
  have h : HasDerivAt (fun b => 2 * (b - c)) (2 * 1) a :=
    ((hasDerivAt_id a).sub_const c).const_mul 2
  exact (((hasDerivAt_ramp _).comp a h).div_const 4).congr_deriv (by ring)

/-- The slope of a bend downwards. -/
theorem hasDerivAt_leftBend (c a : ℝ) :
    HasDerivAt (leftBend c) (deriv ramp (2 * (c - a)) / 2) a := by
  have h : HasDerivAt (fun b => 2 * (c - b)) (2 * -1) a :=
    ((hasDerivAt_id a).const_sub c).const_mul 2
  exact ((((hasDerivAt_ramp _).comp a h).neg).div_const 4).congr_deriv (by ring)

/-- The extensions around a parameter are smooth in all variables. -/
theorem contDiff_bandHeight (m : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => bandHeight m p.1 p.2 :=
  (contDiff_kinkMix.add
    ((contDiff_ramp.comp (contDiff_const.mul (contDiff_const.sub contDiff_snd))).neg.div_const
      4)).add ((contDiff_ramp.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const))).div_const
        4)

/-- The extension before `π/2` is smooth. -/
theorem contDiff_lowHeight : ContDiff ℝ ∞ lowHeight :=
  contDiff_kinkHeight.add
    ((contDiff_ramp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 4)

/-- The extension after `3π/2` is smooth. -/
theorem contDiff_highHeight : ContDiff ℝ ∞ highHeight :=
  contDiff_kinkHeight.add
    ((contDiff_ramp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).neg.div_const 4)

/-- Around a parameter with the cosine of `0` the extensions increase. -/
theorem deriv_bandHeight_pos {m w : ℝ} (hm : ∀ a, Real.cos (a - m) = Real.cos a) (hw : w ≤ 1)
    (a : ℝ) : 0 < deriv (bandHeight m w) a := by
  have hd : HasDerivAt (bandHeight m w) (Real.cos a / 4 + (1 - w) * deriv kinkBend a +
      deriv ramp (2 * (m - 1 / 2 - a)) / 2 + deriv ramp (2 * (a - (m + 1 / 2))) / 2) a :=
    ((hasDerivAt_kinkMix w a).add (hasDerivAt_leftBend _ a)).add (hasDerivAt_rightBend _ a)
  rw [hd.deriv]
  have hb : 0 ≤ (1 - w) * deriv kinkBend a :=
    mul_nonneg (sub_nonneg.2 hw) (deriv_kinkBend_nonneg a)
  have hl := deriv_ramp_nonneg (2 * (m - 1 / 2 - a))
  have hr := deriv_ramp_nonneg (2 * (a - (m + 1 / 2)))
  have hp := Real.pi_gt_three
  rcases lt_or_ge (-(Real.pi / 2)) (a - m) with h | h
  · rcases lt_or_ge (a - m) (Real.pi / 2) with h' | h'
    · linarith [hm a ▸ Real.cos_pos_of_mem_Ioo ⟨h, h'⟩]
    · linarith [one_le_deriv_ramp (x := 2 * (a - (m + 1 / 2))) (by linarith),
        Real.neg_one_le_cos a]
  · linarith [one_le_deriv_ramp (x := 2 * (m - 1 / 2 - a)) (by linarith),
      Real.neg_one_le_cos a]

/-- The extension before `π/2` increases. -/
theorem deriv_lowHeight_pos (a : ℝ) : 0 < deriv lowHeight a := by
  have hd : HasDerivAt lowHeight (deriv kinkHeight a + deriv ramp (2 * (a - 1 / 2)) / 2) a :=
    ((contDiff_kinkHeight.differentiable (by simp) a).hasDerivAt).add (hasDerivAt_rightBend _ a)
  rw [hd.deriv]
  rcases lt_or_ge a (Real.pi / 2) with h | h
  · linarith [deriv_kinkHeight_pos_left h, deriv_ramp_nonneg (2 * (a - 1 / 2))]
  · rw [show kinkHeight = kinkMix 0 from rfl, (hasDerivAt_kinkMix 0 a).deriv]
    linarith [one_le_deriv_ramp (x := 2 * (a - 1 / 2)) (by linarith [Real.pi_gt_three]),
      deriv_kinkBend_nonneg a, Real.neg_one_le_cos a]

/-- The extension after `3π/2` increases. -/
theorem deriv_highHeight_pos (a : ℝ) : 0 < deriv highHeight a := by
  have hd : HasDerivAt highHeight
      (deriv kinkHeight a + deriv ramp (2 * (2 * Real.pi - 1 / 2 - a)) / 2) a :=
    ((contDiff_kinkHeight.differentiable (by simp) a).hasDerivAt).add (hasDerivAt_leftBend _ a)
  rw [hd.deriv]
  rcases lt_or_ge (3 * Real.pi / 2) a with h | h
  · linarith [deriv_kinkHeight_pos_right h, deriv_ramp_nonneg (2 * (2 * Real.pi - 1 / 2 - a))]
  · rw [show kinkHeight = kinkMix 0 from rfl, (hasDerivAt_kinkMix 0 a).deriv]
    linarith [one_le_deriv_ramp (x := 2 * (2 * Real.pi - 1 / 2 - a))
      (by linarith [Real.pi_gt_three]), deriv_kinkBend_nonneg a, Real.neg_one_le_cos a]

/-- Within `1/2` of the parameter the extension is the height. -/
theorem bandHeight_eq {m w a : ℝ} (h0 : m - 1 / 2 ≤ a) (h1 : a ≤ m + 1 / 2) :
    bandHeight m w a = kinkMix w a := by
  simp only [bandHeight, leftBend, rightBend,
    ramp_of_nonpos (by linarith : 2 * (m - 1 / 2 - a) ≤ 0),
    ramp_of_nonpos (by linarith : 2 * (a - (m + 1 / 2)) ≤ 0)]
  ring

/-- Up to `1/2` the extension before `π/2` is the height of the kink. -/
theorem lowHeight_eq {a : ℝ} (h : a ≤ 1 / 2) : lowHeight a = kinkHeight a := by
  simp only [lowHeight, rightBend, ramp_of_nonpos (by linarith : 2 * (a - 1 / 2) ≤ 0)]
  ring

/-- From `2π - 1/2` on the extension after `3π/2` is the height of the kink. -/
theorem highHeight_eq {a : ℝ} (h : 2 * Real.pi - 1 / 2 ≤ a) : highHeight a = kinkHeight a := by
  simp only [highHeight, leftBend,
    ramp_of_nonpos (by linarith : 2 * (2 * Real.pi - 1 / 2 - a) ≤ 0)]
  ring

/-- A function beyond lines of slope `1/2` outside a bounded interval tends to both
infinities. -/
theorem tendsto_atTop_atBot_of_le {f : ℝ → ℝ} {C : ℝ} (hr : ∀ a, C ≤ a → (a - C) / 2 - C ≤ f a)
    (hl : ∀ a, a ≤ -C → f a ≤ (a + C) / 2 + C) :
    Tendsto f atTop atTop ∧ Tendsto f atBot atBot := by
  constructor
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (2 * b + 3 * C)] with a h1 h2
    linarith [hr a h1]
  · refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_le_atBot (-C), eventually_le_atBot (2 * b - 3 * C)] with a h1 h2
    linarith [hl a h1]

/-- The extensions around a parameter in the period tend to both infinities. -/
theorem tendsto_bandHeight {m w : ℝ} (hm : 0 ≤ m ∧ m ≤ 2 * Real.pi) (hw : w ≤ 1) :
    Tendsto (bandHeight m w) atTop atTop ∧ Tendsto (bandHeight m w) atBot atBot := by
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  refine tendsto_atTop_atBot_of_le (C := 12) (fun a ha => ?_) fun a ha => ?_
  · have hb : 0 ≤ (1 - w) * kinkBend a :=
      mul_nonneg (sub_nonneg.2 hw) (kinkBend_nonneg (by linarith))
    simp only [bandHeight, kinkMix, leftBend, rightBend,
      ramp_of_nonpos (by linarith : 2 * (m - 1 / 2 - a) ≤ 0),
      ramp_of_one_le (by linarith : 1 ≤ 2 * (a - (m + 1 / 2)))]
    linarith [Real.neg_one_le_sin a]
  · have hb : (1 - w) * kinkBend a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw) (kinkBend_nonpos (by linarith))
    simp only [bandHeight, kinkMix, leftBend, rightBend,
      ramp_of_nonpos (by linarith : 2 * (a - (m + 1 / 2)) ≤ 0),
      ramp_of_one_le (by linarith : 1 ≤ 2 * (m - 1 / 2 - a))]
    linarith [Real.sin_le_one a]

/-- The extension before `π/2` tends to both infinities. -/
theorem tendsto_lowHeight : Tendsto lowHeight atTop atTop ∧ Tendsto lowHeight atBot atBot := by
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  refine tendsto_atTop_atBot_of_le (C := 12) (fun a ha => ?_) fun a ha => ?_
  · simp only [lowHeight, kinkHeight, kinkMix, rightBend,
      ramp_of_one_le (by linarith : 1 ≤ 2 * (a - 1 / 2))]
    linarith [Real.neg_one_le_sin a, kinkBend_nonneg (a := a) (by linarith)]
  · simp only [lowHeight, kinkHeight, kinkMix, kinkBend, rightBend,
      ramp_of_nonpos (by linarith : 2 * (a - 1 / 2) ≤ 0),
      ramp_of_nonpos (by linarith : a - 2 * Real.pi ≤ 0),
      ramp_of_one_le (by linarith : 1 ≤ -a)]
    linarith [Real.sin_le_one a]

/-- The extension after `3π/2` tends to both infinities. -/
theorem tendsto_highHeight :
    Tendsto highHeight atTop atTop ∧ Tendsto highHeight atBot atBot := by
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  refine tendsto_atTop_atBot_of_le (C := 12) (fun a ha => ?_) fun a ha => ?_
  · simp only [highHeight, kinkHeight, kinkMix, kinkBend, leftBend,
      ramp_of_nonpos (by linarith : 2 * (2 * Real.pi - 1 / 2 - a) ≤ 0),
      ramp_of_nonpos (by linarith : -a ≤ 0),
      ramp_of_one_le (by linarith : 1 ≤ a - 2 * Real.pi)]
    linarith [Real.neg_one_le_sin a]
  · simp only [highHeight, kinkHeight, kinkMix, leftBend,
      ramp_of_one_le (by linarith : 1 ≤ 2 * (2 * Real.pi - 1 / 2 - a))]
    linarith [Real.sin_le_one a, kinkBend_nonpos (a := a) (by linarith)]

/-- Within `1/2` of `0` and of `2π` the heights at the ends are beyond `±1/16`. -/
theorem sixteenth_lt_abs_kinkMix_ends {w : ℝ} (hw : w ≤ 1) :
    kinkMix w (-(1 / 2)) < -(1 / 16) ∧ 1 / 16 < kinkMix w (1 / 2) ∧
      kinkMix w (2 * Real.pi - 1 / 2) < -(1 / 16) ∧ 1 / 16 < kinkMix w (2 * Real.pi + 1 / 2) := by
  have hp := Real.pi_gt_three
  have hs : 1 / 4 < Real.sin (1 / 2 : ℝ) := by
    linarith [Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num)]
  have h1 : (1 - w) * kinkBend (-(1 / 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw) (kinkBend_nonpos (by linarith))
  have h2 : 0 ≤ (1 - w) * kinkBend (2 * Real.pi + 1 / 2) :=
    mul_nonneg (sub_nonneg.2 hw) (kinkBend_nonneg (by linarith))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kinkMix, Real.sin_neg]
    linarith
  · rw [kinkMix, kinkBend_eq_zero (by norm_num) (by linarith)]
    linarith
  · rw [kinkMix, kinkBend_eq_zero (by linarith) (by linarith), Real.sin_two_pi_sub]
    linarith
  · rw [kinkMix, add_comm (2 * Real.pi), Real.sin_add_two_pi]
    rw [add_comm (2 * Real.pi)] at h2
    linarith

/-- Where an extension around `0` or `2π` is small the parameter is within `1/2` of it, so that
there the extension is the height. -/
theorem eq_of_abs_bandHeight_le {m w a : ℝ} (hm : m = 0 ∨ m = 2 * Real.pi) (hw : w ≤ 1)
    (ha : |bandHeight m w a| ≤ 1 / 16) :
    m - 1 / 2 < a ∧ a < m + 1 / 2 ∧ bandHeight m w a = kinkMix w a := by
  obtain ⟨hl, hr⟩ := abs_le.1 ha
  have hcos : ∀ b, Real.cos (b - m) = Real.cos b := by
    rcases hm with rfl | rfl <;> simp [Real.cos_sub_two_pi]
  have hmono : Monotone (bandHeight m w) :=
    (strictMono_of_deriv_pos (deriv_bandHeight_pos hcos hw)).monotone
  obtain ⟨e1, e2, e3, e4⟩ := sixteenth_lt_abs_kinkMix_ends hw
  have h0 : m - 1 / 2 < a := by
    by_contra hc
    have h := hmono (not_lt.1 hc)
    rw [bandHeight_eq le_rfl (by linarith) (a := m - 1 / 2)] at h
    rcases hm with rfl | rfl
    · rw [zero_sub] at h
      linarith
    · linarith
  have h1 : a < m + 1 / 2 := by
    by_contra hc
    have h := hmono (not_lt.1 hc)
    rw [bandHeight_eq (by linarith) le_rfl (a := m + 1 / 2)] at h
    rcases hm with rfl | rfl
    · rw [zero_add] at h
      linarith
    · linarith
  exact ⟨h0, h1, bandHeight_eq h0.le h1.le⟩

/-- Where the extension before `π/2` is at most `1/16` it is the height of the kink. -/
theorem eq_of_lowHeight_le {a : ℝ} (ha : lowHeight a ≤ 1 / 16) :
    a < 1 / 2 ∧ lowHeight a = kinkHeight a := by
  have h0 : a < 1 / 2 := by
    by_contra hc
    have h := (strictMono_of_deriv_pos deriv_lowHeight_pos).monotone (not_lt.1 hc)
    rw [lowHeight_eq le_rfl, kinkHeight] at h
    linarith [(sixteenth_lt_abs_kinkMix_ends zero_le_one).2.1]
  exact ⟨h0, lowHeight_eq h0.le⟩

/-- Where the extension after `3π/2` is at least `-1/16` it is the height of the kink. -/
theorem eq_of_le_highHeight {a : ℝ} (ha : -(1 / 16) ≤ highHeight a) :
    2 * Real.pi - 1 / 2 < a ∧ highHeight a = kinkHeight a := by
  have h0 : 2 * Real.pi - 1 / 2 < a := by
    by_contra hc
    have h := (strictMono_of_deriv_pos deriv_highHeight_pos).monotone (not_lt.1 hc)
    rw [highHeight_eq le_rfl, kinkHeight] at h
    linarith [(sixteenth_lt_abs_kinkMix_ends zero_le_one).2.2.1]
  exact ⟨h0, highHeight_eq h0.le⟩

/-- The kink before `π/2` is at most `1/16` only before `1/2`. -/
theorem lt_half_of_kinkHeight_le {a : ℝ} (h : a ≤ Real.pi / 2) (ha : kinkHeight a ≤ 1 / 16) :
    a < 1 / 2 := by
  rcases le_or_gt a 0 with h0 | h0
  · linarith
  · rw [kinkHeight, kinkMix, kinkBend_eq_zero h0.le (by linarith [Real.pi_pos])] at ha
    exact lt_half_of_sin_le h (by linarith)

/-- The kink after `3π/2` is at least `-1/16` only after `2π - 1/2`. -/
theorem sub_half_lt_of_le_kinkHeight {a : ℝ} (h : 3 * Real.pi / 2 ≤ a)
    (ha : -(1 / 16) ≤ kinkHeight a) : 2 * Real.pi - 1 / 2 < a := by
  rcases le_or_gt (2 * Real.pi) a with h0 | h0
  · linarith
  · rw [kinkHeight, kinkMix, kinkBend_eq_zero (by linarith [Real.pi_pos]) h0.le] at ha
    have := lt_half_of_sin_le (b := 2 * Real.pi - a) (by linarith)
      (by rw [Real.sin_two_pi_sub]; linarith)
    linarith

end CobordismGeneral.Rotation

end

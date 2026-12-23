/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Gauge

/-!
# The radial move of a star onto a smaller one

Two sizes `u < r` about one point and a core `r ≤ κ` within the unit of `r`.  Along each ray the
level of a point runs from `0` on the core to `1` where `u = 1`.  The move at the time `s` fixes
the core and takes the point of level `1` linearly in `s` to where `r = 1`, affinely in the level.
Together with the weight `(1 - s) (1 - level)` it is injective, and it reaches every weight up to
that of the point itself.

## Main definitions

* `FieldTheoryResults.PinchCollar.radialLevel`: the level.
* `FieldTheoryResults.PinchCollar.radialPush`: the move.

## Main results

* `FieldTheoryResults.PinchCollar.radialPush_injective`: with the weight the move is injective.
* `FieldTheoryResults.PinchCollar.exists_radialPush_eq`: it reaches every weight up to that of the point.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model (IsSize)

noncomputable section

namespace FieldTheoryResults.PinchCollar

/-- The level of a point between the core and the unit of `u`. -/
def radialLevel (κ : ℝ) (r u : ℂ → ℝ) (v : ℂ) : ℝ :=
  max 0 (r v - κ) * u v / (r v - κ * u v)

/-- The factor by which the move at the time `1` shrinks a point. -/
def radialScale (κ : ℝ) (r u : ℂ → ℝ) (v : ℂ) : ℝ :=
  (κ + radialLevel κ r u v * (1 - κ)) / max (r v) κ

/-- The move at the time `s`. -/
def radialPush (κ : ℝ) (r u : ℂ → ℝ) (s : ℝ) (v : ℂ) : ℂ :=
  ((1 - s) + s * radialScale κ r u v) • v

variable {κ : ℝ} {r u : ℂ → ℝ} (hr : IsSize r) (hu : IsSize u)
  (hlt : ∀ v, v ≠ 0 → u v < r v) (h₀ : 0 < κ) (h₁ : κ < 1)

/-- On the core the level is zero. -/
theorem radialLevel_of_le {v : ℂ} (h : r v ≤ κ) : radialLevel κ r u v = 0 := by
  simp [radialLevel, max_eq_left (sub_nonpos.2 h)]

include hu hlt h₁ in
/-- Off the centre the smaller size times `κ` is below the larger. -/
theorem radial_denom_pos {v : ℂ} (hv : v ≠ 0) : 0 < r v - κ * u v := by
  have := hlt v hv
  have := mul_lt_mul_of_pos_right h₁ (hu.pos v hv)
  linarith

include hr hu hlt h₀ h₁ in
/-- The level is continuous. -/
theorem continuous_radialLevel : Continuous (radialLevel κ r u) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hr.continuous.continuousAt.eventually_lt continuousAt_const
      (show r 0 < κ by rw [hr.map_zero]; exact h₀)] with w hw
    exact (radialLevel_of_le hw.le).symm
  · exact ((continuous_const.max (hr.continuous.sub continuous_const)).mul
      hu.continuous).continuousAt.div
        (hr.continuous.sub (continuous_const.mul hu.continuous)).continuousAt
        (radial_denom_pos hu hlt h₁ hv).ne'

include hr hu hlt h₀ h₁

/-- Outside the core the level times the thickness of the ray is the distance from the core. -/
theorem radialLevel_mul {v : ℂ} (h : κ ≤ r v) :
    radialLevel κ r u v * (r v / u v - κ) = r v - κ := by
  have hv : v ≠ 0 := fun e => by rw [e, hr.map_zero] at h; linarith
  rw [radialLevel, max_eq_right (sub_nonneg.2 h), div_sub' (hu.pos v hv).ne']
  field_simp [(radial_denom_pos hu hlt h₁ hv).ne', (hu.pos v hv).ne']

/-- The level is not negative. -/
theorem radialLevel_nonneg (v : ℂ) : 0 ≤ radialLevel κ r u v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [radialLevel_of_le (hr.map_zero.trans_le h₀.le)]
  · exact div_nonneg (mul_nonneg (le_max_left _ _) (hu.nonneg v))
      (radial_denom_pos hu hlt h₁ hv).le

/-- The level vanishes on the core alone. -/
theorem radialLevel_eq_zero_iff {v : ℂ} : radialLevel κ r u v = 0 ↔ r v ≤ κ := by
  refine ⟨fun h => not_lt.1 fun hκ => ?_, radialLevel_of_le⟩
  have := radialLevel_mul hr hu hlt h₀ h₁ hκ.le
  rw [h, zero_mul] at this
  linarith

/-- **The level is at most one exactly in the unit of `u`**, and one exactly on its edge. -/
theorem radialLevel_le_one_iff (v : ℂ) :
    (radialLevel κ r u v ≤ 1 ↔ u v ≤ 1) ∧ (radialLevel κ r u v = 1 ↔ u v = 1) := by
  rcases le_or_gt (r v) κ with h | h
  · have hlow : u v < 1 := by
      rcases eq_or_ne v 0 with rfl | hv
      · rw [hu.map_zero]; exact one_pos
      · linarith [hlt v hv]
    rw [radialLevel_of_le h]
    exact ⟨iff_of_true zero_le_one hlow.le, iff_of_false zero_ne_one hlow.ne⟩
  · have hv : v ≠ 0 := fun e => by rw [e, hr.map_zero] at h; linarith
    have hd := radial_denom_pos hu hlt h₁ hv
    rw [radialLevel, max_eq_right (sub_nonneg.2 h.le), div_le_one hd, div_eq_one_iff_eq hd.ne']
    have hpos : 0 < r v := h₀.trans h
    constructor <;> constructor <;> intro e <;> nlinarith

/-- The level is below one exactly inside. -/
theorem radialLevel_lt_one_iff (v : ℂ) : radialLevel κ r u v < 1 ↔ u v < 1 := by
  obtain ⟨a, b⟩ := radialLevel_le_one_iff hr hu hlt h₀ h₁ v
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, a, ne_eq, b]

/-- The move is continuous in time and place. -/
theorem continuous_radialPush :
    Continuous fun x : ℝ × ℂ => radialPush κ r u x.1 x.2 := by
  have hs : Continuous (radialScale κ r u) :=
    (continuous_const.add ((continuous_radialLevel hr hu hlt h₀ h₁).mul continuous_const)).div
      (hr.continuous.max continuous_const) fun v => (h₀.trans_le (le_max_right _ _)).ne'
  exact ((continuous_const.sub continuous_fst).add
    (continuous_fst.mul (hs.comp continuous_snd))).smul continuous_snd

omit hr hu hlt h₁ in
/-- **The core stands still.** -/
theorem radialPush_of_le {v : ℂ} (h : r v ≤ κ) (s : ℝ) : radialPush κ r u s v = v := by
  rw [radialPush, radialScale, radialLevel_of_le h, max_eq_right h, zero_mul, add_zero,
    div_self h₀.ne', mul_one, sub_add_cancel, one_smul]

omit hr hu hlt h₀ h₁ in
/-- At the time `0` nothing moves. -/
theorem radialPush_zero (v : ℂ) : radialPush κ r u 0 v = v := by
  simp [radialPush]

/-- The factor of the move is positive and at most one. -/
theorem radialFactor_mem (v : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (1 - s) + s * radialScale κ r u v ∧ (1 - s) + s * radialScale κ r u v ≤ 1 := by
  have hl := radialLevel_nonneg hr hu hlt h₀ h₁ v
  have hm : 0 < max (r v) κ := h₀.trans_le (le_max_right _ _)
  have hpos : 0 < radialScale κ r u v :=
    div_pos (add_pos_of_pos_of_nonneg h₀ (mul_nonneg hl (by linarith))) hm
  have hle : radialScale κ r u v ≤ 1 := by
    refine (div_le_one hm).2 ?_
    rcases le_or_gt (r v) κ with h | h
    · rw [radialLevel_of_le h, max_eq_right h]
      linarith
    · have e := radialLevel_mul hr hu hlt h₀ h₁ h.le
      have hv0 : v ≠ 0 := fun e => by rw [e, hr.map_zero] at h; linarith
      have hC : 1 ≤ r v / u v := (one_le_div (hu.pos v hv0)).2 (hlt v hv0).le
      rw [max_eq_left h.le]
      nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hC κ) hl]
  refine ⟨?_, ?_⟩
  · rcases hs.2.lt_or_eq with h | rfl
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hs.1 hpos.le)
    · simpa using hpos
  · nlinarith [hs.1, mul_le_mul_of_nonneg_left hle hs.1]

/-- After the time `0` a point outside the core moves inwards. -/
theorem radialFactor_lt_one {v : ℂ} (h : κ < r v) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (1 - s) + s * radialScale κ r u v < 1 := by
  have hv : v ≠ 0 := fun e => by rw [e, hr.map_zero] at h; linarith
  have e := radialLevel_mul hr hu hlt h₀ h₁ h.le
  have hl : 0 < radialLevel κ r u v :=
    (radialLevel_nonneg hr hu hlt h₀ h₁ v).lt_of_ne' fun e =>
      h.not_ge ((radialLevel_eq_zero_iff hr hu hlt h₀ h₁).1 e)
  have hC : 1 < r v / u v := (one_lt_div (hu.pos v hv)).2 (hlt v hv)
  have : radialScale κ r u v < 1 := by
    rw [radialScale, max_eq_left h.le, div_lt_one (h₀.trans h)]
    nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hC κ) hl]
  nlinarith [hs.1]

/-- The size of a moved point outside the core. -/
theorem size_radialPush {v : ℂ} (h : κ ≤ r v) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    r (radialPush κ r u s v) = (1 - s) * r v + s * (κ + radialLevel κ r u v * (1 - κ)) := by
  have hr0 : r v ≠ 0 := (h₀.trans_le h).ne'
  rw [radialPush, hr.smul _ (radialFactor_mem hr hu hlt h₀ h₁ v hs).1.le, radialScale,
    max_eq_left h]
  field_simp

/-- The distance from the core of a moved point, by the level and the thickness of the ray. -/
theorem size_radialPush_sub {v : ℂ} (h : κ ≤ r v) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : r (radialPush κ r u s v) - κ =
      radialLevel κ r u v * ((r v / u v - κ) - s * (r v / u v - 1)) := by
  have e := radialLevel_mul hr hu hlt h₀ h₁ h
  rw [size_radialPush hr hu hlt h₀ h₁ h hs]
  linear_combination (s - 1) * e

/-- **At the time `1` the unit of `u` goes onto that of `r`**, edge to edge. -/
theorem size_radialPush_one {v : ℂ} (hv : u v ≤ 1) :
    r (radialPush κ r u 1 v) ≤ 1 ∧ (r (radialPush κ r u 1 v) = 1 ↔ u v = 1) := by
  obtain ⟨a, b⟩ := radialLevel_le_one_iff hr hu hlt h₀ h₁ v
  rcases le_or_gt (r v) κ with h | h
  · rw [radialPush_of_le h₀ h, ← b, radialLevel_of_le h]
    exact ⟨by linarith, iff_of_false (by linarith) zero_ne_one⟩
  · rw [size_radialPush hr hu hlt h₀ h₁ h.le ⟨zero_le_one, le_rfl⟩, sub_self, zero_mul,
      zero_add, one_mul, ← b]
    have hl := a.2 hv
    refine ⟨by nlinarith, fun e => ?_, fun e => by rw [e]; ring⟩
    exact mul_right_cancel₀ (sub_ne_zero.2 h₁.ne')
      (by linarith : radialLevel κ r u v * (1 - κ) = 1 * (1 - κ))

/-- A point on the edge does not pass the edge of `r` before the time `1`. -/
theorem one_le_size_radialPush {v : ℂ} (hv : u v = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ r (radialPush κ r u s v) := by
  have hv0 : v ≠ 0 := fun e => by rw [e, hu.map_zero] at hv; exact zero_ne_one hv
  have hrv : 1 < r v := hv ▸ hlt v hv0
  rw [size_radialPush hr hu hlt h₀ h₁ (h₁.trans hrv).le hs,
    ((radialLevel_le_one_iff hr hu hlt h₀ h₁ v).2).2 hv]
  nlinarith [hs.1, hs.2]

/-- The smaller size only falls, strictly after the time `0` from the edge. -/
theorem size_radialPush_le (v : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u (radialPush κ r u s v) ≤ u v := by
  obtain ⟨hp, hle⟩ := radialFactor_mem hr hu hlt h₀ h₁ v hs
  rw [radialPush, hu.smul _ hp.le]
  exact mul_le_of_le_one_left (hu.nonneg v) hle

/-- **With the weight the move is injective.** -/
theorem radialPush_injective {v w : ℂ} (hv : u v ≤ 1) (hw : u w ≤ 1) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : radialPush κ r u s v = radialPush κ r u t w)
    (hm : (1 - s) * (1 - radialLevel κ r u v) = (1 - t) * (1 - radialLevel κ r u w)) :
    v = w ∧ s = t := by
  have core : ∀ {v w : ℂ} {s t : ℝ}, u v ≤ 1 → u w ≤ 1 → s ∈ Icc (0 : ℝ) 1 →
      t ∈ Icc (0 : ℝ) 1 → radialPush κ r u s v = radialPush κ r u t w → r v ≤ κ → r w ≤ κ := by
    intro v w s t hv hw hs ht he h
    by_contra h'
    push Not at h'
    have hw0 : w ≠ 0 := fun e => by rw [e, hr.map_zero] at h'; linarith
    have hlw := radialLevel_nonneg hr hu hlt h₀ h₁ w
    have hlw' : radialLevel κ r u w ≠ 0 := fun e =>
      h'.not_ge ((radialLevel_eq_zero_iff hr hu hlt h₀ h₁).1 e)
    have e := size_radialPush_sub hr hu hlt h₀ h₁ h'.le ht
    rw [← he, radialPush_of_le h₀ h] at e
    have hC : 1 < r w / u w := (one_lt_div (hu.pos w hw0)).2 (hlt w hw0)
    nlinarith [mul_pos (lt_of_le_of_ne hlw (Ne.symm hlw'))
      (show 0 < (r w / u w - κ) - t * (r w / u w - 1) by nlinarith [ht.2])]
  rcases le_or_gt (r v) κ with h | h
  · have h' := core hv hw hs ht he h
    rw [radialPush_of_le h₀ h, radialPush_of_le h₀ h'] at he
    subst he
    rw [radialLevel_of_le h] at hm
    exact ⟨rfl, by linarith⟩
  have h' : κ < r w := not_le.1 fun h' => h.not_ge (core hw hv ht hs he.symm h')
  have hw0 : w ≠ 0 := fun e => by rw [e, hr.map_zero] at h'; linarith
  obtain ⟨pv, -⟩ := radialFactor_mem hr hu hlt h₀ h₁ v hs
  obtain ⟨pw, -⟩ := radialFactor_mem hr hu hlt h₀ h₁ w ht
  set a := (1 - s) + s * radialScale κ r u v
  set b := (1 - t) + t * radialScale κ r u w
  have hab : v = (b / a) • w := by
    rw [div_eq_inv_mul, mul_smul, show b • w = a • v from he.symm, inv_smul_smul₀ pv.ne']
  have hC : r v / u v = r w / u w := by
    rw [hab, hr.smul _ (by positivity), hu.smul _ (by positivity),
      mul_div_mul_left _ _ (by positivity)]
  have e₁ := size_radialPush_sub hr hu hlt h₀ h₁ h.le hs
  have e₂ := size_radialPush_sub hr hu hlt h₀ h₁ h'.le ht
  rw [he, e₂, hC] at e₁
  have hC1 : 1 < r w / u w := (one_lt_div (hu.pos w hw0)).2 (hlt w hw0)
  generalize r w / u w = C at e₁ hC1
  have hl : ∀ x, u x ≤ 1 → κ < r x →
      0 < radialLevel κ r u x ∧ radialLevel κ r u x ≤ 1 := fun x hx hκ =>
    ⟨(radialLevel_nonneg hr hu hlt h₀ h₁ x).lt_of_ne' fun e =>
      hκ.not_ge ((radialLevel_eq_zero_iff hr hu hlt h₀ h₁).1 e),
      (radialLevel_le_one_iff hr hu hlt h₀ h₁ x).1.2 hx⟩
  obtain ⟨lv, lv'⟩ := hl v hv h
  obtain ⟨lw, lw'⟩ := hl w hw h'
  -- a later time needs a higher level, and leaves less weight
  have key : ∀ {s t A B : ℝ}, s < t → t ≤ 1 → 0 < A → A ≤ 1 → 0 < B → B ≤ 1 →
      A * ((C - κ) - s * (C - 1)) = B * ((C - κ) - t * (C - 1)) →
      (1 - s) * (1 - A) ≠ (1 - t) * (1 - B) := by
    intro s t A B hst ht' hA hA' hB hB' e hm
    have hd : 0 < (C - κ) - t * (C - 1) := by nlinarith
    have hAB : A < B := lt_of_not_ge fun hle => by
      nlinarith [mul_lt_mul_of_pos_left
        (show (C - κ) - t * (C - 1) < (C - κ) - s * (C - 1) by nlinarith) hA,
        mul_le_mul_of_nonneg_right hle hd.le]
    have : (1 - t) * (1 - B) < (1 - s) * (1 - A) := by
      nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 (hAB.trans_le hB')),
        mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 hAB.le)]
    linarith
  obtain rfl : s = t := by
    rcases lt_trichotomy s t with l | e | l
    · exact absurd hm (key l ht.2 lv lv' lw lw' e₁.symm)
    · exact e
    · exact absurd hm.symm (key l hs.2 lw lw' lv lv' e₁)
  have hpos : 0 < (C - κ) - s * (C - 1) := by nlinarith [hs.2]
  have hlev : radialLevel κ r u w = radialLevel κ r u v := mul_right_cancel₀ hpos.ne' e₁
  have m₁ := radialLevel_mul hr hu hlt h₀ h₁ h.le
  rw [hC, ← hlev, radialLevel_mul hr hu hlt h₀ h₁ h'.le] at m₁
  refine ⟨?_, rfl⟩
  have hba : b / a = 1 := by
    have : r v = b / a * r w := by rw [hab, hr.smul _ (by positivity)]
    exact mul_right_cancel₀ (h₀.trans h').ne' (by linarith : b / a * r w = 1 * r w)
  rw [hab, hba, one_smul]

/-- **Every weight up to that of a point is reached there.** -/
theorem exists_radialPush_eq {z : ℂ} (hz : u z ≤ 1) {m : ℝ} (hm₀ : 0 ≤ m)
    (hm : m ≤ 1 - radialLevel κ r u z) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ v, u v ≤ 1 ∧
      radialPush κ r u s v = z ∧ (1 - s) * (1 - radialLevel κ r u v) = m := by
  rcases le_or_gt (r z) κ with h | h
  · rw [radialLevel_of_le h, sub_zero] at hm
    refine ⟨1 - m, ⟨by linarith, by linarith⟩, z, hz, radialPush_of_le h₀ h _, ?_⟩
    rw [radialLevel_of_le h]
    ring
  have hz0 : z ≠ 0 := fun e => by rw [e, hr.map_zero] at h; linarith
  have hu0 := hu.pos z hz0
  have hlz := radialLevel_mul hr hu hlt h₀ h₁ h.le
  have hC1 : 1 < r z / u z := (one_lt_div hu0).2 (hlt z hz0)
  have hl1 := (radialLevel_le_one_iff hr hu hlt h₀ h₁ z).1.2 hz
  have hl0 := radialLevel_nonneg hr hu hlt h₀ h₁ z
  set C := r z / u z
  set A := r z - κ
  have hA : A ≤ C - κ := by nlinarith
  set e := min 1 ((C - κ - A) / (C - 1))
  have he₀ : 0 ≤ e := le_min zero_le_one (div_nonneg (by linarith) (by linarith))
  have hden : ∀ s ≤ e, A ≤ (C - κ) - s * (C - 1) ∧ 0 < (C - κ) - s * (C - 1) := by
    intro s hs
    have := (le_div_iff₀ (sub_pos.2 hC1)).1 (hs.trans (min_le_right _ _))
    constructor <;> nlinarith [hs.trans (min_le_left _ _)]
  set f : ℝ → ℝ := fun s => (1 - s) * (1 - A / ((C - κ) - s * (C - 1))) with hf
  have hcont : ContinuousOn f (Icc 0 e) :=
    (continuousOn_const.sub continuousOn_id).mul (continuousOn_const.sub
      (continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        fun s hs => (hden s hs.2).2.ne'))
  have hf₀ : f 0 = 1 - radialLevel κ r u z := by
    have hCκ : C - κ ≠ 0 := by linarith
    simp only [hf, zero_mul, sub_zero, one_mul]
    rw [← hlz, mul_div_assoc, div_self hCκ, mul_one]
  have hfe : f e = 0 := by
    rcases min_choice 1 ((C - κ - A) / (C - 1)) with h' | h'
    · simp [hf, show e = 1 from h']
    · have hz' : A = (C - κ) - e * (C - 1) := by
        rw [show e = _ from h', div_mul_cancel₀ _ (sub_ne_zero.2 hC1.ne')]
        ring
      simp only [hf]
      rw [← hz', div_self (by linarith [h]), sub_self, mul_zero]
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' he₀ hcont
    (show m ∈ Icc (f e) (f 0) from ⟨hfe.trans_le hm₀, hm.trans_eq hf₀.symm⟩)
  obtain ⟨hAd, hd⟩ := hden s hs.2
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  set l := A / ((C - κ) - s * (C - 1))
  have hl : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hrz : 0 < r z := h₀.trans h
  set a := (κ + l * (C - κ)) / r z
  have ha : 0 < a := div_pos (add_pos_of_pos_of_nonneg h₀ (mul_nonneg hl (by linarith))) hrz
  set v := a • z
  have hrv : r v = κ + l * (C - κ) := by rw [hr.smul _ ha.le, div_mul_cancel₀ _ hrz.ne']
  have hκv : κ ≤ r v := by rw [hrv]; nlinarith
  have hCv : r v / u v = C := by rw [hr.smul _ ha.le, hu.smul _ ha.le, mul_div_mul_left _ _ ha.ne']
  have hlv : radialLevel κ r u v = l := by
    have := radialLevel_mul hr hu hlt h₀ h₁ hκv
    rw [hCv, hrv, add_sub_cancel_left] at this
    exact mul_right_cancel₀ (by linarith : C - κ ≠ 0) this
  have hv1 : u v ≤ 1 :=
    (radialLevel_le_one_iff hr hu hlt h₀ h₁ v).1.1 (hlv.trans_le ((div_le_one hd).2 hAd))
  refine ⟨s, hs1, v, hv1, ?_, by rw [hlv]; exact hfs⟩
  obtain ⟨hp, -⟩ := radialFactor_mem hr hu hlt h₀ h₁ v hs1
  have hsize := size_radialPush_sub hr hu hlt h₀ h₁ hκv hs1
  rw [hlv, hCv, div_mul_cancel₀ _ hd.ne'] at hsize
  have hsame : r (radialPush κ r u s v) = r z := by linarith
  rw [radialPush, hr.smul _ hp.le, hr.smul _ ha.le] at hsame
  rw [radialPush, smul_smul, show ((1 - s) + s * radialScale κ r u v) * a = 1 from
    mul_right_cancel₀ hrz.ne' (by linarith : _ * a * r z = 1 * r z), one_smul]

end FieldTheoryResults.PinchCollar

end

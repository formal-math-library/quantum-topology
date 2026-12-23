/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.BoxFace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.CutPoint

/-!
# The two sheets over a coupon in the drawn book

At the two ends of the times of a turn the rectangle of a coupon less its holes opens and pushes
onto the halves of the box of the coupon and of the tubes of the arcs at its slots, by the formula
in the coordinates of the boxes.

## Main definitions

* `FieldTheoryResults.CutExterior.sheetTime`: the time of a sheet.

## Main results

* `FieldTheoryResults.CutExterior.Layout.pushMove_opened_far`, `pushMove_opened_port`,
  `pushMove_opened_tube`: the three pieces of a sheet.
* `FieldTheoryResults.CutExterior.drawnCoupon_couponBox`, `drawnArc_eq`: boxes in the drawn book.
-/

open Set Complex
open FieldTheoryResults.SurgeryHQFT (spacePoint drawnCoupon drawnArc drawnPoint drawnAngle)
open DefectTQFT.SurgeryHQFT.OpenBook (norm_add_nine_lt_of_safe)

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The time of a sheet: `0` for the inputs, `1` for the outputs. -/
def sheetTime (b : Bool) : ℤ :=
  cond b 1 0

/-- The sign of a sheet is `1` or `-1`. -/
theorem sheetSign_eq (b : Bool) : sheetSign b = 1 ∨ sheetSign b = -1 := by
  cases b <;> simp [sheetSign]

/-- The strip at an end of an arc: next to the hole its point goes to the end of the tube, beyond
to the box. -/
theorem open_side {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ stripWidth) {e : ℝ} (he : e = 1 ∨ e = -1) :
    (s ≤ stripWidth / 2 → openU s (e * s) = 0 ∧ openV s (e * s) = 2 * e * s / stripWidth) ∧
      (stripWidth / 2 ≤ s → openU s (e * s) = 2 * s - stripWidth ∧ openV s (e * s) = e) := by
  have hy : |e * s| = s := by rcases he with rfl | rfl <;> simp [abs_of_nonneg hs₀]
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨by rw [openU, hy, max_eq_left] <;> linarith, ?_⟩
    rw [openV, clip_of_abs_le (by rw [hy]; linarith)]
    ring
  · refine ⟨by rw [openU, hy, max_eq_right]; linarith, ?_⟩
    rw [openV, div_eq_iff hw.ne']
    rcases he with rfl | rfl
    · rw [clip_of_le (by linarith) (by linarith)]
      ring
    · rw [clip_of_le_neg (by linarith) (by linarith)]
      ring

/-- At the hole the times are those of the box of the arc. -/
theorem mixTime_zero (r : ℕ) (v : ℝ) : mixTime r 0 v = arcTime r v := by
  simp [mixTime]

/-- The point of space under a point of the box of a drawn coupon. -/
theorem drawnCoupon_eq (f r : ℕ) (q : ℝ × ℝ × ℝ) :
    drawnCoupon n f r q = spacePoint n
      ((f : ℂ) + (((-3 / 8 + q.1 * ((r : ℝ) - 1 / 4) : ℝ) : ℂ) - (q.2.2 / 8 : ℝ) * I))
      (2 * Real.pi * ((1 - 2 * q.2.1) / 8)) := by
  rw [drawnCoupon]
  congr 1
  · push_cast
    ring
  · ring

/-- The drawn coupon in the coordinates of its box. -/
theorem drawnCoupon_couponBox {r : ℕ} (hr : 0 < r) (f : ℕ) (x : ℂ × ℝ) :
    drawnCoupon n f r (couponBox r x) = spacePoint n ((f : ℂ) + x.1) (2 * Real.pi * x.2) := by
  have : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have e₁ : -3 / 8 + (couponBox r x).1 * ((r : ℝ) - 1 / 4) = x.1.re := by
    rw [couponBox, div_mul_cancel₀ _ (show ((r : ℝ) - 1 / 4) ≠ 0 by linarith)]
    ring
  have e₂ : (couponBox r x).2.2 / 8 = -x.1.im := by
    simp only [couponBox]
    ring
  have e₃ : (1 - 2 * (couponBox r x).2.1) / 8 = x.2 := by
    simp only [couponBox]
    ring
  rw [drawnCoupon_eq, e₁, e₂, e₃, Complex.ofReal_neg, neg_mul, sub_neg_eq_add, Complex.re_add_im]

/-- The point of space under a point of the box of a drawn arc. -/
theorem drawnArc_eq (k : Fin n) (r : ℕ) (q : ℝ × ℝ × ℝ) :
    drawnArc w k r q = spacePoint n
      (strandAt w k (arcTime r (1 - 2 * q.2.1)) +
        ((((q.1 - 1 / 2) / 4 : ℝ) : ℂ) - (q.2.2 / 8 : ℝ) * I))
      (2 * Real.pi * arcTime r (1 - 2 * q.2.1)) := by
  have e : 2 * Real.pi * arcTime r (1 - 2 * q.2.1) = drawnAngle r (1 - q.2.1) := by
    rw [arcTime, show (1 - 2 * q.2.1 + 1) / 2 = 1 - q.2.1 by ring]
    field_simp
  rw [drawnArc, strandAt, e, add_sub_assoc]

/-- An arc in the coordinates of its tube. -/
theorem drawnArc_tubeBox (k : Fin n) (r : ℕ) (b : Bool) (o : ℂ) :
    drawnArc w k r (tubeBox b o) = spacePoint n
      (strandAt w k (arcTime r (2 * -sheetSign b * (‖o‖ - 1 / 20) / stripWidth)) + squared o)
      (2 * Real.pi * arcTime r (2 * -sheetSign b * (‖o‖ - 1 / 20) / stripWidth)) := by
  rw [drawnArc_eq]
  have e : 1 - 2 * (tubeBox b o).2.1 = 2 * -sheetSign b * (‖o‖ - 1 / 20) / stripWidth := by
    simp only [tubeBox]
    ring
  have e' : ((((tubeBox b o).1 - 1 / 2) / 4 : ℝ) : ℂ) - ((tubeBox b o).2.2 / 8 : ℝ) * I =
      squared o := by
    refine Complex.ext ?_ ?_
    · simp [tubeBox]
    · simp [tubeBox]
      ring
  rw [e, e']

/-- The drawn coordinates of a point of the box of a coupon. -/
theorem abs_le_of_couponBox_mem {r : ℕ} (hr : 0 < r) {x : ℂ × ℝ}
    (h : couponBox r x ∈ SurgeryHQFT.box) :
    x.1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |x.1.im| ≤ 1 / 8 ∧ |x.2| ≤ 1 / 8 := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := h
  simp only [couponBox] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [le_div_iff₀ (by linarith), zero_mul] at h₁
  rw [div_le_one (by linarith)] at h₂
  exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

namespace Layout

variable (L : Layout w)

/-- The place of the slot of an input. -/
theorem coe_slot (a : L.Arc) :
    (((L.slot a).val : ℕ) : ℂ) = (L.first a.1 : ℂ) + ((a.2 : ℕ) : ℂ) := by
  simp [slot]

/-- The rectangle of a coupon seen from its first slot. -/
theorem mem_rect_first_add {c : Fin L.coupons} {z : ℂ} :
    (L.first c : ℂ) + z ∈ L.rect c ↔
      z.re ∈ Icc (-3 / 8 : ℝ) (L.size c - 5 / 8) ∧ |z.im| ≤ 1 / 8 := by
  rw [L.mem_rect]
  simp only [add_re, natCast_re, add_im, natCast_im, zero_add, mem_Icc, abs_le]
  constructor
  · rintro ⟨a, b, c', d⟩
    exact ⟨⟨by linarith, by linarith⟩, c', d⟩
  · rintro ⟨⟨a, b⟩, c', d⟩
    exact ⟨by linarith, by linarith, c', d⟩

/-- A point in the box of a coupon is one of the boxes and tubes. -/
theorem mem_fullSet_of_couponBox (c : Fin L.coupons) {x : ℂ × ℝ}
    (h : couponBox (L.size c) x ∈ SurgeryHQFT.box) (j : ℤ) :
    ((L.first c : ℂ) + x.1, x.2 + j) ∈ L.fullSet := by
  obtain ⟨h₁, h₂, h₃⟩ := abs_le_of_couponBox_mem (L.size_pos c) h
  exact Or.inl ⟨c, L.mem_rect_first_add.2 ⟨h₁, h₂⟩, timeDist_le_iff.2 ⟨j, by simpa using h₃⟩⟩

/-- Along an arc the push only makes squares of the circles. -/
theorem pushMove_arc (a : L.Arc) {T : ℝ} (hT : T ∈ Icc (1 / 8 : ℝ) (L.turns a - 1 / 8)) {o : ℂ}
    (ho : ‖o‖ = 1 / 20) :
    L.pushMove (strandAt w (L.slot a) T + o, T) = (strandAt w (L.slot a) T + squared o, T) := by
  have hk := L.slot_mem_arcSlots a
  rcases le_or_gt (1 / 8) (timeDist T) with ht | ht
  · exact L.pushMove_disc hk ht ho
  obtain ⟨h₁, h₂⟩ := abs_le.1 (show |T - round T| ≤ 1 / 8 from ht.le)
  obtain ⟨h₁', h₂'⟩ := abs_lt.1 (show |T - round T| < 1 / 8 from ht)
  have hm₀ : (0 : ℤ) < round T := by
    exact_mod_cast show (0 : ℝ) < round T by linarith [hT.1]
  have hm₁ : round T < (L.turns a : ℤ) := by
    exact_mod_cast show (round T : ℝ) < (L.turns a : ℝ) by linarith [hT.2]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm₀.le
  have hst : strandAt w (L.slot a) T = (((Braid.strandPerm w ^ m) (L.slot a)).val : ℕ) := by
    rw [strandAt_of_timeDist_le w _ (ht.le.trans (by norm_num)), hm, zpow_natCast]
  have h : ‖(strandAt w (L.slot a) T + o, T).1 -
      strandAt w (L.slot a) (strandAt w (L.slot a) T + o, T).2‖ ≤ 1 / 20 := by
    simp [ho]
  rw [L.pushMove_apply, L.spreadCoupons_near h, L.squareArcs_near hk (h.trans_lt (by norm_num))]
  simp only [add_sub_cancel_left, squareMove_eq_squared ho]
  refine L.lowerCoupons_eq_self (Or.inr (Or.inr (Or.inl fun c =>
    L.notMem_strip_of_near (δ := 1 / 4) le_rfl
      (k := ((Braid.strandPerm w ^ m) (L.slot a)).val) ?_ ?_)))
  · by_contra hne
    exact L.slot_between a (i := m) (by omega) (by omega)
      ⟨c, ⟨((Braid.strandPerm w ^ m) (L.slot a)).val - L.first c, by omega⟩⟩
      (Fin.ext (show _ = L.first c + (_ - L.first c) by omega))
  · show ‖strandAt w (L.slot a) T + squared o - _‖ ≤ 1 / 4
    have hsq := (squareMove_mem_square_iff o).2 ho.le
    rw [squareMove_eq_squared ho] at hsq
    obtain ⟨a₁, a₂⟩ := mem_square_iff.1 hsq
    rw [← hst, add_sub_cancel_left]
    linarith [Complex.norm_le_abs_re_add_abs_im (squared o)]

/-- The arc at a slot of a sheet. -/
def endArc (b : Bool) (a : L.Arc) : L.Arc :=
  cond b (L.next.symm a) a

/-- The turn of the arc at a sheet. -/
def endLeg (b : Bool) (a : L.Arc) : L.Leg :=
  ⟨L.endArc b a, ⟨cond b (L.turns (L.endArc b a) - 1) 0, by
    cases b <;> simp only [cond_true, cond_false] <;> have := L.turns_pos (L.endArc true a) <;>
      first | exact L.turns_pos _ | omega⟩⟩

/-- The time along an arc at a sheet. -/
theorem endLeg_time (b : Bool) (a : L.Arc) :
    (sheetTime b : ℝ) + ((L.endLeg b a).2 : ℕ) = cond b (L.turns (L.endArc b a) : ℝ) 0 := by
  cases b
  · simp [endLeg, sheetTime]
  · have := L.turns_pos (L.endArc true a)
    simp [endLeg, sheetTime, Nat.cast_sub (show 1 ≤ L.turns (L.endArc true a) by omega)]

/-- The offset at a sheet from the arc at a slot is that from the slot. -/
theorem holeAt_endLeg (b : Bool) (a : L.Arc) (q : ℂ) :
    L.holeAt (L.endLeg b a) (q, (sheetTime b : ℝ)) = q - (L.slot a).val := by
  cases b
  · show q - strandAt w (L.slot a) (((sheetTime false : ℤ) : ℝ) + ((0 : ℕ) : ℝ)) = _
    rw [strandAt_of_still w (L.slot a) (j := 0) (by simp [sheetTime])]
    simp
  · have e : ((sheetTime true : ℤ) : ℝ) + ((L.endLeg true a).2 : ℕ) =
        ((L.turns (L.endArc true a) : ℤ) : ℝ) := by
      simpa using L.endLeg_time true a
    show q - strandAt w _ (((sheetTime true : ℤ) : ℝ) + _) = _
    rw [e, strandAt_of_still w _ (j := (L.turns (L.endArc true a) : ℤ)) (by simp), zpow_natCast]
    show q - (((Braid.strandPerm w ^ L.turns (L.endArc true a)) (L.slot (L.endArc true a))).val : ℂ)
        = _
    rw [L.slot_turns, endArc, cond_true, Equiv.apply_symm_apply]

/-- Away from the slots of a coupon no strip of an arc meets its sheets. -/
theorem far_of_sheet {c : Fin L.coupons} {q : ℂ} (hq : q ∈ L.rect c) (b : Bool)
    (h : ∀ j : Fin (L.size c), 1 / 16 < ‖q - (L.slot ⟨c, j⟩).val‖) (p : L.Leg) :
    1 / 16 < ‖L.holeAt p (q, (sheetTime b : ℝ))‖ := by
  by_contra hle
  have hn := not_lt.1 hle
  rw [L.holeAt_eq, strandAt_of_still w _ (j := sheetTime b) (by simp)] at hn
  set m := (Braid.strandPerm w ^ sheetTime b) ((Braid.strandPerm w ^ (p.2 : ℕ)) (L.slot p.1))
  by_cases hm : ∃ a, L.slot a = m
  · obtain ⟨⟨c', j⟩, hm⟩ := hm
    rw [← hm] at hn
    obtain rfl : c' = c :=
      L.rect_unique (L.openRect_subset_rect _ (L.plateau (a := ⟨c', j⟩) hn).1) hq
    exact (h j).not_ge hn
  · push Not at hm
    exact L.notMem_rect_of_near hn hm c hq

/-- **Off the holes a sheet goes to the box.** -/
theorem pushMove_opened_far {c : Fin L.coupons} {q : ℂ} (hq : q ∈ L.rect c) (b : Bool)
    (h : ∀ j : Fin (L.size c), 1 / 16 < ‖q - (L.slot ⟨c, j⟩).val‖) :
    L.pushMove (L.opened (q, (sheetTime b : ℝ))) =
      ((L.first c : ℂ) + (farPush (L.size c) b (q - L.first c)).1,
        (farPush (L.size c) b (q - L.first c)).2 + sheetTime b) := by
  rw [L.opened_of_far (L.far_of_sheet hq b h)]
  have hR : L.totalRamp q = couponRamp (L.size c) (q - L.first c) :=
    (L.totalRamp_eq hq).trans (L.ramp_eq_couponRamp c q)
  have ht : shiftTime (L.totalRamp q) 1 (sheetTime b : ℝ) =
      sheetSign b * (couponRamp (L.size c) (q - L.first c) / 8) + sheetTime b := by
    rw [hR]
    cases b
    · simp [sheetTime, sheetSign, shiftTime_zero]
    · simp only [sheetTime, sheetSign, cond_true, Int.cast_one]
      rw [shiftTime_end le_rfl]
      ring
  have hT : |sheetSign b * (couponRamp (L.size c) (q - L.first c) / 8)| ≤ 1 / 8 := by
    have h₀ := L.totalRamp_mem q
    rw [hR] at h₀
    rw [abs_sheetSign_mul b (by linarith [h₀.1])]
    linarith [h₀.2]
  dsimp only
  rw [ht, show q = (L.first c : ℂ) + (q - L.first c) from (add_sub_cancel _ _).symm,
    L.pushMove_add_int (_, sheetSign b * (couponRamp (L.size c)
      ((L.first c : ℂ) + (q - L.first c) - L.first c) / 8)),
    L.pushMove_local c (by rw [add_sub_cancel]; exact hq) (by rw [add_sub_cancel_left]; exact hT)]
  simp [farPush]

/-- The strip of the arc at a slot, read at a sheet. -/
theorem stripY_endLeg (b : Bool) (a : L.Arc) (q : ℂ) :
    L.stripY (L.endLeg b a) (q, (sheetTime b : ℝ)) =
      -sheetSign b * (‖q - (L.slot a).val‖ - 1 / 20) := by
  rw [stripY, stripS, L.holeAt_endLeg]
  show _ * (2 * ((sheetTime b : ℝ) + ((L.endLeg b a).2 : ℕ)) / (L.turns (L.endArc b a) : ℝ) - 1) = _
  rw [L.endLeg_time]
  have : (0 : ℝ) < L.turns (L.endArc b a) := by exact_mod_cast L.turns_pos _
  cases b
  · simp [sheetSign]
  · simp only [sheetSign, cond_true]
    field_simp
    ring

/-- **Next to a hole a sheet goes to the tube of the arc.** -/
theorem pushMove_opened_tube (b : Bool) (a : L.Arc) {q : ℂ}
    (h₀ : 1 / 20 ≤ ‖q - (L.slot a).val‖)
    (h₁ : ‖q - (L.slot a).val‖ ≤ 1 / 20 + stripWidth / 2) :
    let T := arcTime (L.turns (L.endArc b a))
      (2 * -sheetSign b * (‖q - (L.slot a).val‖ - 1 / 20) / stripWidth)
    T ∈ Icc (1 / 8 : ℝ) (L.turns (L.endArc b a) - 1 / 8) ∧ ∃ j : ℤ,
      L.pushMove (L.opened (q, (sheetTime b : ℝ))) =
        (strandAt w (L.slot (L.endArc b a)) T + squared (q - (L.slot a).val), T + j) := by
  intro T
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  set o := q - (L.slot a).val with ho
  set p := L.endLeg b a
  have hhole : L.holeAt p (q, (sheetTime b : ℝ)) = o := L.holeAt_endLeg b a q
  have he : -sheetSign b = 1 ∨ -sheetSign b = -1 := by
    rcases sheetSign_eq b with h | h <;> simp [h]
  obtain ⟨hU, hV⟩ := (open_side (s := ‖o‖ - 1 / 20) (by linarith) (by linarith) he).1 (by linarith)
  have hv : |2 * -sheetSign b * (‖o‖ - 1 / 20) / stripWidth| ≤ 1 := by
    rw [hw, abs_le]
    rcases he with e | e <;> rw [e] <;> constructor <;> linarith
  have hT : T ∈ Icc (1 / 8 : ℝ) (L.turns (L.endArc b a) - 1 / 8) := by
    have := mixTime_mem (L.turns_pos (L.endArc b a)) (μ := 0) ⟨le_rfl, zero_le_one⟩ hv
    rwa [mixTime_zero] at this
  refine ⟨hT, -((p.2 : ℕ) : ℤ), ?_⟩
  rw [L.opened_of_near (p := p) (by rw [hhole]; linarith)]
  have hlt : L.legTime p (q, (sheetTime b : ℝ)) = T := by
    rw [legTime, stripS, L.stripY_endLeg, hhole, ← ho, hU, hV, zero_div, mixTime_zero]
    rfl
  have hlp : L.legPoint p (q, (sheetTime b : ℝ)) =
      (strandAt w (L.slot (L.endArc b a)) T + ((1 / 20) / ‖o‖) • o,
          T + (-((p.2 : ℕ) : ℤ) : ℤ)) := by
    rw [legPoint, hlt, stripS, L.stripY_endLeg, hhole, ← ho, hU, add_zero]
    simp [p, endLeg, sub_eq_add_neg]
  have hn : ‖((1 / 20 : ℝ) / ‖o‖) • o‖ = 1 / 20 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (by linarith)]
  rw [hlp, L.pushMove_add_int (_, T), L.pushMove_arc _ hT hn,
    squared_smul (div_pos (by norm_num) (by linarith))]
  simp

/-- **In the outer half of a strip a sheet goes to the port.** -/
theorem pushMove_opened_port (b : Bool) (a : L.Arc) {q : ℂ}
    (h₀ : 1 / 20 + stripWidth / 2 ≤ ‖q - (L.slot a).val‖)
    (h₁ : ‖q - (L.slot a).val‖ ≤ 1 / 16) :
    L.pushMove (L.opened (q, (sheetTime b : ℝ))) =
      ((L.first a.1 : ℂ) + (portPush (L.size a.1) b a.2 (q - (L.slot a).val)).1,
        (portPush (L.size a.1) b a.2 (q - (L.slot a).val)).2 + sheetTime b) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  set o := q - (L.slot a).val with ho
  set p := L.endLeg b a
  set r := L.turns (L.endArc b a)
  have hhole : L.holeAt p (q, (sheetTime b : ℝ)) = o := L.holeAt_endLeg b a q
  have he : -sheetSign b = 1 ∨ -sheetSign b = -1 := by
    rcases sheetSign_eq b with h | h <;> simp [h]
  obtain ⟨hU, hV⟩ := (open_side (s := ‖o‖ - 1 / 20) (by linarith) (by linarith) he).2 (by linarith)
  rw [L.opened_of_near (p := p) (by rw [hhole]; exact h₁)]
  have ht := L.endLeg_time b a
  have hT : L.legTime p (q, (sheetTime b : ℝ)) =
      (sheetTime b : ℝ) + (p.2 : ℕ) + sheetSign b * (1 / 8) := by
    rw [legTime, stripS, L.stripY_endLeg, hhole, ← ho, hV, ht]
    cases b <;> simp only [sheetSign, cond_true, cond_false, neg_neg]
    · rw [(mixTime_ends (L.turns_pos _) _).1]
      ring
    · rw [(mixTime_ends (L.turns_pos _) _).2]
      show (r : ℝ) - 1 / 8 = (r : ℝ) + -1 * (1 / 8)
      ring
  have hst : strandAt w (L.slot (L.endArc b a)) (L.legTime p (q, (sheetTime b : ℝ))) =
      (L.slot a).val := by
    have e := L.holeAt_endLeg b a q
    have hd : |((sheetTime b : ℝ) + (p.2 : ℕ) + sheetSign b * (1 / 8)) -
        ((sheetTime b + (p.2 : ℕ) : ℤ) : ℝ)| ≤ 1 / 4 := by
      push_cast
      rw [add_sub_cancel_left, abs_sheetSign_mul b (by norm_num)]
      norm_num
    have hd' : |((sheetTime b : ℝ) + (p.2 : ℕ)) -
        ((sheetTime b + (p.2 : ℕ) : ℤ) : ℝ)| ≤ 1 / 4 := by
      norm_num
    have e₀ : strandAt w (L.slot (L.endArc b a)) ((sheetTime b : ℝ) + (p.2 : ℕ)) =
        (L.slot a).val := sub_right_inj.1 e
    rw [hT, strandAt_of_still w _ hd, ← strandAt_of_still w _ hd', e₀]
  have hlp : L.legPoint p (q, (sheetTime b : ℝ)) =
      ((L.first a.1 : ℂ) + (((a.2 : ℕ) : ℂ) + ((2 * ‖o‖ - 1 / 20 - stripWidth) / ‖o‖) • o),
        sheetSign b * (1 / 8) + (sheetTime b : ℝ)) := by
    refine Prod.ext ?_ ?_
    · show strandAt w (L.slot (L.endArc b a)) _ + _ = _
      rw [hst, stripS, L.stripY_endLeg, hhole, ← ho, hU, L.coe_slot, add_assoc,
        show 1 / 20 + (2 * (‖o‖ - 1 / 20) - stripWidth) = 2 * ‖o‖ - 1 / 20 - stripWidth by ring]
    · show L.legTime p _ - ((p.2 : ℕ) : ℝ) = _
      rw [hT]
      ring
  rw [hlp, L.pushMove_add_int (_, sheetSign b * (1 / 8)),
    L.pushMove_local a.1 ?_ (abs_sheetSign_mul b (by norm_num)).le]
  · simp [portPush]
  have hnp : ‖((2 * ‖o‖ - 1 / 20 - stripWidth) / ‖o‖) • o‖ = 2 * ‖o‖ - 1 / 20 - stripWidth := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
      div_mul_cancel₀ _ (by linarith)]
  refine L.openRect_subset_rect _ (L.plateau (a := a) ?_).1
  rw [L.coe_slot, ← add_assoc, add_sub_cancel_left, hnp]
  linarith

end Layout

end FieldTheoryResults.CutExterior

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plans

/-!
# The numbers of the drawings of the pattern `{0, 1}`

In the plan of `{0, 1}` two legs turn at each of three coupons and the direction of the column
turns in one gap only.  Two verticals of one side are seen at one place at one share of that turn,
on the side of three cells.

## Main results

* `DefectTQFT.MoveBall.isTurned_zeroOnePlan`: the legs that turn.
* `DefectTQFT.MoveBall.endLevel_zeroOnePlan`, `DefectTQFT.MoveBall.faceSpot_zeroOnePlan`,
  `DefectTQFT.MoveBall.faceOffset_zeroOnePlan`: the ends, spots and offsets of the legs.
* `DefectTQFT.MoveBall.isApart_zeroOnePlan`: bands and legs stay apart.
* `DefectTQFT.MoveBall.gapTime_of_same_place_zeroOne`: the crossing of two verticals.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)

/-- The ends of the legs of `{0, 1}`. -/
def zeroOneEnd : Fin 5 → Fin 4 → ℝ :=
  ![![2, 1 / 4, 1 / 4, 15 / 4], ![2, 15 / 4, 1 / 4, 15 / 4], ![1 / 4, 15 / 4, 4 / 5, 16 / 5],
    ![1 / 4, 1 / 4, 4 / 5, 2], ![15 / 4, 15 / 4, 16 / 5, 2]]

/-- The spots of the legs of `{0, 1}`. -/
def zeroOneSpot : Fin 5 → Fin 4 → ℝ × ℝ :=
  ![![(0, 0), (-2 / 3, 4 / 3), (4 / 3, 1 / 3), (4 / 3, 7 / 3)],
    ![(0, 0), (-2 / 3, -4 / 3), (4 / 3, -7 / 3), (4 / 3, -1 / 3)],
    ![(-2 / 3, 4 / 3), (-2 / 3, -4 / 3), (2 / 3, -1), (2 / 3, 1)],
    ![(4 / 3, 1 / 3), (4 / 3, -7 / 3), (2 / 3, -1), (8 / 3, 0)],
    ![(4 / 3, 7 / 3), (4 / 3, -1 / 3), (2 / 3, 1), (8 / 3, 0)]]

/-- The offsets of the faces of `{0, 1}` from left to right. -/
def zeroOneOffset : Fin 5 → Fin 4 → ℝ :=
  ![![-4, 4, -5, 5], ![5 / 2, -29 / 6, -17 / 6, 31 / 6], ![10 / 3, -22 / 3, -2, 6],
    ![23 / 4, -91 / 12, 5 / 12, 17 / 12], ![35 / 6, -29 / 6, -3 / 2, 1 / 2]]

/-- Whether the face of a leg of `{0, 1}` is above its coupon. -/
def zeroOneUp : Fin 5 → Fin 4 → Bool :=
  ![![true, false, false, true], ![false, true, false, true], ![false, true, false, true],
    ![false, false, true, true], ![true, true, false, false]]

/-- Whether a leg of `{0, 1}` turns. -/
def zeroOneTurned : Fin 5 → Fin 4 → Bool :=
  ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false],
    ![true, false, false, true], ![true, false, false, true]]

theorem isUpper_zeroOneSlots (k : Fin 5) (j : Fin 4) :
    DualModel.isUpper (zeroOneSlots k j) = zeroOneUp k j := by
  revert k j
  decide

theorem slotSign_zeroOnePlan (k : Fin 5) (j : Fin 4) :
    zeroOnePlan.slotSign k j = outward (zeroOneUp k j) := by
  rw [PatternPlan.slotSign, hasSlots_zeroOnePlan.faceSlot_eq, isUpper_zeroOneSlots]

/-- **The legs of `{0, 1}` that turn.** -/
theorem isTurned_zeroOnePlan (k : Fin 5) (j : Fin 4) :
    zeroOnePlan.IsTurned k j ↔ zeroOneTurned k j = true := by
  rw [hasSlots_zeroOnePlan.isTurned_iff, isUpper_zeroOneSlots]
  fin_cases k <;> fin_cases j <;>
    simp [zeroOnePlan, zeroOneUp, zeroOneTurned, DualModel.isUpper, outward] <;> norm_num

theorem faceSpot_zeroOnePlan (k : Fin 5) (j : Fin 4) :
    zeroOnePlan.faceSpot k j = zeroOneSpot k j := by
  rw [PatternPlan.faceSpot, hasSlots_zeroOnePlan.faceShift_eq, place_zero_eq, add_sub_cancel]
  fin_cases k <;> fin_cases j <;>
    simp [zeroOnePlan, zeroOneSlots, shadowMiddle, zeroOneSpot]

theorem faceOffset_zeroOnePlan (k : Fin 5) (j : Fin 4) :
    zeroOnePlan.faceOffset k j = zeroOneOffset k j := by
  rw [PatternPlan.faceOffset, hasSlots_zeroOnePlan.faceShift_eq]
  fin_cases k <;> fin_cases j <;>
    simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm, zeroOneOffset] <;>
    norm_num

theorem endLevel_zeroOnePlan {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) i) (j : Fin 4) :
    zeroOnePlan.endLevel {0, 1} i k j = zeroOneEnd k j := by
  have hmem : ∀ i, ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) i, ∀ j,
      (k.succAbove j ∈ sideSet ({0, 1} : Finset (Fin 5)) i ↔
        (![![true, false, false, false], ![true, false, false, false],
          ![false, false, true, true], ![false, false, true, true],
          ![false, false, true, true]] : Fin 5 → Fin 4 → Bool) k j = true) := by decide
  rw [PatternPlan.endLevel, faceLevel_eq_table, hasSlots_zeroOnePlan.faceSlot_eq,
    isUpper_zeroOneSlots]
  simp only [hmem i k hk]
  fin_cases k <;> fin_cases j <;> simp [zeroOnePlan, zeroOneSlots, shadowLevel, zeroOneEnd,
    zeroOneUp]

/-- **The pairing with the direction of the column of `{0, 1}`.** -/
theorem along_zeroOnePlan (z : ℝ) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_zeroOnePlan).along z v =
      (5 * gapTime 1 z - 2) * v.1 + (5 - gapTime 1 z) * v.2 := by
  simp [Bands.along, Bands.dirAt, PatternPlan.bands, zeroOnePlan, bandPos, gapTime,
    Fin.sum_univ_four]
  ring

/-- **The pairing at a right angle.** -/
theorem aside_zeroOnePlan (z : ℝ) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_zeroOnePlan).aside z v =
      (5 - gapTime 1 z) * v.1 - (5 * gapTime 1 z - 2) * v.2 := by
  simp [Bands.aside, Bands.dirAt, PatternPlan.bands, zeroOnePlan, bandPos, gapTime,
    Fin.sum_univ_four]
  ring

/-- The turn of the column of `{0, 1}` by height. -/
theorem gapTime_one_cases (z : ℝ) :
    (z ≤ 13 / 10 ∧ gapTime 1 z = 0) ∨
      ((13 / 10 < z ∧ z < 17 / 10) ∧ gapTime 1 z ∈ Icc (0 : ℝ) 1) ∨
      (17 / 10 ≤ z ∧ gapTime 1 z = 1) := by
  rcases le_or_gt z (13 / 10) with h | h
  · exact Or.inl ⟨h, smoothStep_of_le (gapLow_lt_gapHigh 1) (by norm_num [gapLow]; linarith)⟩
  rcases lt_or_ge z (17 / 10) with h' | h'
  · exact Or.inr (Or.inl ⟨⟨h, h'⟩, gapTime_mem 1 z⟩)
  · exact Or.inr (Or.inr ⟨h',
      smoothStep_of_ge (gapLow_lt_gapHigh 1) (by norm_num [gapHigh]; linarith)⟩)

set_option maxHeartbeats 4000000 in
/-- **Bands and legs of `{0, 1}` stay apart.** -/
theorem isApart_zeroOnePlan (i : Bool) : zeroOnePlan.IsApart {0, 1} i where
  face k hk j hj := by
    rw [endLevel_zeroOnePlan hk]
    cases i <;> fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases j <;> first
          | exact absurd hj (by decide)
          | (simp [zeroOnePlan, zeroOneEnd, middleLevel]; norm_num [abs_of_pos, abs_of_neg]))
  band k hk k' hk' hne j j' := by
    rw [endLevel_zeroOnePlan hk', slotSign_zeroOnePlan, faceSpot_zeroOnePlan,
      hasSlots_zeroOnePlan.faceShift_eq, place_zero_eq]
    cases i <;> fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases k' <;> first
          | exact absurd hk' (by decide)
          | exact absurd rfl hne
          | (fin_cases j' <;>
              simp [zeroOnePlan, zeroOneEnd, zeroOneUp, middleLevel, outward] <;> norm_num <;>
              fin_cases j <;>
              simp [zeroOneSlots, zeroOneSpot, shadowMiddle, quadMiddle, planForm] <;> norm_num))

/-- Three times the coordinates of the spots of the legs of `{0, 1}`, and a hundred times the
lowest and highest height at which a leg passes over its spot. -/
def zeroOneSpan : Fin 5 → Fin 4 → (ℤ × ℤ) × ℤ × ℤ :=
  ![![((0, 0), 102, 200), ((-2, 4), 25, 98), ((4, 1), 25, 98), ((4, 7), 102, 375)],
    ![((0, 0), 200, 298), ((-2, -4), 302, 375), ((4, -7), 25, 298), ((4, -1), 302, 375)],
    ![((-2, 4), 25, 198), ((-2, -4), 202, 375), ((2, -3), 80, 198), ((2, 3), 202, 320)],
    ![((4, 1), 25, 48), ((4, -7), 25, 48), ((2, -3), 52, 80), ((8, 0), 52, 200)],
    ![((4, 7), 352, 375), ((4, -1), 352, 375), ((2, 3), 320, 348), ((8, 0), 200, 348)]]

theorem spot_zeroOneSpan (k : Fin 5) (j : Fin 4) : zeroOneSpot k j =
    (((zeroOneSpan k j).1.1 : ℝ) / 3, ((zeroOneSpan k j).1.2 : ℝ) / 3) := by
  fin_cases k <;> fin_cases j <;> simp [zeroOneSpot, zeroOneSpan]

theorem passes_zeroOneSpan {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) i) {j : Fin 4} {z : ℝ}
    (h : zeroOnePlan.Passes {0, 1} i k j z) :
    ((zeroOneSpan k j).2.1 : ℝ) ≤ 100 * z ∧ 100 * z ≤ ((zeroOneSpan k j).2.2 : ℝ) := by
  simp only [PatternPlan.Passes, endLevel_zeroOnePlan hk, slotSign_zeroOnePlan] at h
  obtain ⟨h₀, h₁⟩ := h
  fin_cases k <;> fin_cases j <;>
    simp [zeroOnePlan, zeroOneEnd, zeroOneUp, middleLevel, outward] at h₀ h₁ <;>
    simp [zeroOneSpan] <;> constructor <;> linarith

/-- Where two legs pass at one height the pairing of their spots keeps off zero before and after
the turn, and in it on the side of two cells. -/
theorem zeroOneSpan_regimes :
    ∀ i, ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) i, ∀ k' ∈ sideSet ({0, 1} : Finset (Fin 5)) i,
    ∀ j j', (zeroOneSpan k j).1 ≠ (zeroOneSpan k' j').1 →
      let x := (zeroOneSpan k j).1.1 - (zeroOneSpan k' j').1.1
      let y := (zeroOneSpan k j).1.2 - (zeroOneSpan k' j').1.2
      let lo := max (zeroOneSpan k j).2.1 (zeroOneSpan k' j').2.1
      let hi := min (zeroOneSpan k j).2.2 (zeroOneSpan k' j').2.2
      hi < lo ∨ ((130 < lo ∨ 5 * y - 2 * x ≠ 0) ∧
        (hi ≤ 130 ∨ 170 ≤ lo ∨ (0 < 5 * y - 2 * x ∧ 0 < 3 * x + 4 * y) ∨
          (5 * y - 2 * x < 0 ∧ 3 * x + 4 * y < 0) ∨ i = true) ∧
        (hi < 170 ∨ 3 * x + 4 * y ≠ 0)) := by
  decide +kernel

/-- **The crossing of `{0, 1}`**: two legs of one side that pass a height over two spots are seen
at one place there only in the turn of the column, on the side of three cells. -/
theorem gapTime_of_same_place_zeroOne {i : Bool} {k k' : Fin 5}
    (hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) i)
    (hk' : k' ∈ sideSet ({0, 1} : Finset (Fin 5)) i) {j j' : Fin 4}
    (hne : zeroOnePlan.faceSpot k j ≠ zeroOnePlan.faceSpot k' j') {z : ℝ}
    (h₁ : zeroOnePlan.Passes {0, 1} i k j z) (h₂ : zeroOnePlan.Passes {0, 1} i k' j' z)
    (he : (PatternPlan.bands isTurning_zeroOnePlan).along z
      (zeroOnePlan.faceSpot k j - zeroOnePlan.faceSpot k' j') = 0) :
    i = true ∧ z ∈ Ioo (13 / 10 : ℝ) (17 / 10) := by
  rw [faceSpot_zeroOnePlan, faceSpot_zeroOnePlan, spot_zeroOneSpan, spot_zeroOneSpan] at hne he
  rw [along_zeroOnePlan] at he
  obtain ⟨p₀, p₁⟩ := passes_zeroOneSpan hk h₁
  obtain ⟨q₀, q₁⟩ := passes_zeroOneSpan hk' h₂
  have key := zeroOneSpan_regimes i k hk k' hk' j j' fun e => hne (by rw [e])
  simp only [Prod.fst_sub, Prod.snd_sub] at key he
  set x := (zeroOneSpan k j).1.1 - (zeroOneSpan k' j').1.1 with hx
  set y := (zeroOneSpan k j).1.2 - (zeroOneSpan k' j').1.2 with hy
  set lo := max (zeroOneSpan k j).2.1 (zeroOneSpan k' j').2.1 with hlo
  set hi := min (zeroOneSpan k j).2.2 (zeroOneSpan k' j').2.2 with hhi
  have zl : (lo : ℝ) ≤ 100 * z := by rw [hlo, Int.cast_max]; exact max_le p₀ q₀
  have zh : 100 * z ≤ (hi : ℝ) := by rw [hhi, Int.cast_min]; exact le_min p₁ q₁
  have he' : (5 * gapTime 1 z - 2) * (x : ℝ) + (5 - gapTime 1 z) * (y : ℝ) = 0 := by
    rw [hx, hy]
    push_cast
    linarith
  have cast0 : ∀ {n : ℤ}, (n : ℝ) = 0 → n = 0 := fun h => Int.cast_eq_zero.1 h
  rcases key with h | ⟨r₁, r₂, r₃⟩
  · exact absurd (zl.trans zh) (not_le.2 (Int.cast_lt.2 h))
  rcases gapTime_one_cases z with ⟨hz, ha⟩ | ⟨⟨hz, hz'⟩, g₀, g₁⟩ | ⟨hz, ha⟩
  · exfalso
    rw [ha] at he'
    rcases r₁ with h | h
    · have := (Int.cast_lt (R := ℝ)).2 h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))
  · rcases r₂ with h | h | h | h | h
    · exfalso; have := (Int.cast_le (R := ℝ)).2 h; norm_num at this; linarith
    · exfalso; have := (Int.cast_le (R := ℝ)).2 h; norm_num at this; linarith
    · exfalso
      have hp := (Int.cast_pos (R := ℝ)).2 h.1
      have hq := (Int.cast_pos (R := ℝ)).2 h.2
      push_cast at hp hq
      rcases g₀.lt_or_eq with g' | g'
      · nlinarith
      · rw [← g'] at he'; linarith
    · exfalso
      have hp := (Int.cast_lt_zero (R := ℝ)).2 h.1
      have hq := (Int.cast_lt_zero (R := ℝ)).2 h.2
      push_cast at hp hq
      rcases g₀.lt_or_eq with g' | g'
      · nlinarith
      · rw [← g'] at he'; linarith
    · exact ⟨h, hz, hz'⟩
  · exfalso
    rw [ha] at he'
    rcases r₃ with h | h
    · have := (Int.cast_lt (R := ℝ)).2 h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))

end DefectTQFT.MoveBall

end

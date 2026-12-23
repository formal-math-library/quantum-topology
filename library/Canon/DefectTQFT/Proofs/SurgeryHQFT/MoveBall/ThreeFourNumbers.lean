/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFourNumbers
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanEndData
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltOrder

/-!
# The numbers of the drawings of the pattern `{3, 4}`

The middles, ends and offsets of the legs of the plan of `{3, 4}`, the legs that turn and how far
their loops reach.  Bands and legs stay apart, the direction of the column turns in the two upper
gaps only, and two verticals are seen at one place once, at the share `3 / 14` of the third gap.

## Main results

* `DefectTQFT.MoveBall.isTurned_threeFourPlan`, `DefectTQFT.MoveBall.outgoing_threeFourPlan`:
  the legs.
* `DefectTQFT.MoveBall.isApart_threeFourPlan`: bands and legs apart.
* `DefectTQFT.MoveBall.gapTime_of_same_place_threeFour`: the crossing of two verticals.
* `DefectTQFT.MoveBall.peak_threeFourPlan`: the loops.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (IsRunning tiltEnds)

/-- The ends of the legs of `{3, 4}`. -/
def threeFourEnd : Fin 5 → Fin 4 → ℝ :=
  ![![2, 4 / 5, 1 / 4, 1 / 4], ![2, 16 / 5, 15 / 4, 15 / 4], ![4 / 5, 16 / 5, 1 / 4, 15 / 4],
    ![1 / 4, 15 / 4, 1 / 4, 2], ![1 / 4, 15 / 4, 15 / 4, 2]]

/-- The spots of the legs of `{3, 4}`. -/
def threeFourSpot : Fin 5 → Fin 4 → ℝ × ℝ :=
  ![![(8 / 3, 0), (2 / 3, -1), (4 / 3, 1 / 3), (4 / 3, -7 / 3)],
    ![(8 / 3, 0), (2 / 3, 1), (4 / 3, 7 / 3), (4 / 3, -1 / 3)],
    ![(2 / 3, -1), (2 / 3, 1), (-2 / 3, 4 / 3), (-2 / 3, -4 / 3)],
    ![(4 / 3, 1 / 3), (4 / 3, 7 / 3), (-2 / 3, 4 / 3), (0, 0)],
    ![(4 / 3, -7 / 3), (4 / 3, -1 / 3), (-2 / 3, -4 / 3), (0, 0)]]

/-- The offsets of the spots of `{3, 4}` in the bands of their cells. -/
def threeFourOffset : Fin 5 → Fin 4 → ℝ :=
  ![![5 / 12, -7 / 12, -5 / 4, 17 / 12], ![3 / 4, -1 / 4, -19 / 12, 13 / 12],
    ![5 / 3, -1 / 3, -2, 2 / 3], ![3 / 2, -1 / 2, -3 / 2, 1 / 2],
    ![19 / 6, -17 / 6, 13 / 6, -5 / 2]]

/-- Whether a leg of `{3, 4}` leaves its coupon upwards. -/
def threeFourUp : Fin 5 → Fin 4 → Bool :=
  ![![false, true, false, true], ![true, false, true, false], ![false, true, false, true],
    ![false, true, false, true], ![true, false, true, false]]

/-- Whether a leg of `{3, 4}` turns. -/
def threeFourBend : Fin 5 → Fin 4 → Bool :=
  ![![true, false, false, true], ![true, false, false, true], ![false, false, false, false],
    ![false, false, false, false], ![true, true, false, false]]

/-- The middle levels of the cells of `{3, 4}`. -/
def threeFourMiddle : Fin 5 → ℝ :=
  ![1 / 2, 7 / 2, 2, 1, 3]

theorem middleLevel_threeFourPlan (k : Fin 5) :
    middleLevel (threeFourPlan.places.symm k) = threeFourMiddle k := by
  fin_cases k <;> simp [threeFourPlan, middleLevel, threeFourMiddle]

/-- **The legs of `{3, 4}` leave upwards or downwards.** -/
theorem outgoing_threeFourPlan {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({3, 4} : Finset (Fin 5)) i) (j : Fin 4) :
    ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true i).outgoing
      (slot hk, j) = threeFourUp k j := by
  have key : ∀ i, ∀ k ∈ sideSet ({3, 4} : Finset (Fin 5)) i, ∀ j,
      (cellSign true i k == DualModel.isUpper j) = threeFourUp k j := by
    unfold cellSign
    decide
  show (cellSign true i (missed {3, 4} i (slot hk)) == DualModel.isUpper j) = _
  rw [missed_slot]
  exact key i k hk j

theorem slotSign_threeFourPlan (k : Fin 5) (j : Fin 4) :
    threeFourPlan.slotSign k j = outward (DualModel.isUpper (threeFourSlots k j)) := by
  rw [PatternPlan.slotSign, hasSlots_threeFourPlan.faceSlot_eq]

/-- **The legs of `{3, 4}` that turn.** -/
theorem isTurned_threeFourPlan (k : Fin 5) (j : Fin 4) :
    threeFourPlan.IsTurned k j ↔ threeFourBend k j = true := by
  rw [hasSlots_threeFourPlan.isTurned_iff]
  fin_cases k <;> fin_cases j <;>
    simp [threeFourPlan, threeFourSlots, threeFourBend, DualModel.isUpper, outward] <;> norm_num

theorem faceSpot_threeFourPlan (k : Fin 5) (j : Fin 4) :
    threeFourPlan.faceSpot k j = threeFourSpot k j := by
  rw [hasSlots_threeFourPlan.faceSpot_eq]
  fin_cases k <;> fin_cases j <;>
    simp [threeFourPlan, threeFourSlots, shadowMiddle, threeFourSpot]

theorem faceOffset_threeFourPlan (k : Fin 5) (j : Fin 4) :
    threeFourPlan.faceOffset k j = threeFourOffset k j := by
  rw [PatternPlan.faceOffset, hasSlots_threeFourPlan.faceShift_eq]
  fin_cases k <;> fin_cases j <;>
    simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm, threeFourOffset] <;>
    norm_num

/-- The farthest offset of each cell of `{3, 4}`. -/
def threeFourReach : Fin 5 → ℝ :=
  ![17 / 12, 19 / 12, 2, 3 / 2, 19 / 6]

theorem abs_faceOffset_threeFourPlan (k : Fin 5) (a : Fin 4) :
    |threeFourPlan.faceOffset k a| ≤ threeFourReach k := by
  rw [faceOffset_threeFourPlan, abs_le]
  fin_cases k <;> fin_cases a <;>
    simp [threeFourOffset, threeFourReach] <;> norm_num

theorem endLevel_threeFourPlan {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({3, 4} : Finset (Fin 5)) i) (j : Fin 4) :
    threeFourPlan.endLevel {3, 4} i k j = threeFourEnd k j := by
  have hmem : ∀ i, ∀ k ∈ sideSet ({3, 4} : Finset (Fin 5)) i, ∀ j,
      (k.succAbove j ∈ sideSet ({3, 4} : Finset (Fin 5)) i ↔
        (![![true, true, false, false], ![true, true, false, false], ![true, true, false, false],
          ![false, false, false, true], ![false, false, false, true]] :
            Fin 5 → Fin 4 → Bool) k j = true) := by decide
  rw [PatternPlan.endLevel, faceLevel_eq_table, hasSlots_threeFourPlan.faceSlot_eq]
  simp only [hmem i k hk]
  fin_cases k <;> fin_cases j <;>
    simp [threeFourPlan, threeFourSlots, shadowLevel, threeFourEnd, DualModel.isUpper]

/-- **The pairing with the direction of the column of `{3, 4}`.** -/
theorem along_threeFourPlan (z : ℝ) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_threeFourPlan).along z v =
      (1 - 2 * gapTime 2 z + gapTime 3 z) * v.1 +
        (-1 - 2 * gapTime 2 z + 2 * gapTime 3 z) * v.2 := by
  simp [Bands.along, Bands.dirAt, PatternPlan.bands, threeFourPlan, bandPos, gapTime,
    Fin.sum_univ_four]
  ring

/-- **The pairing at a right angle.** -/
theorem aside_threeFourPlan (z : ℝ) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_threeFourPlan).aside z v =
      (-1 - 2 * gapTime 2 z + 2 * gapTime 3 z) * v.1 -
        (1 - 2 * gapTime 2 z + gapTime 3 z) * v.2 := by
  simp [Bands.aside, Bands.dirAt, PatternPlan.bands, threeFourPlan, bandPos, gapTime,
    Fin.sum_univ_four]
  ring

/-- The two turns of the column of `{3, 4}` by height. -/
theorem threeFourGaps_cases (z : ℝ) :
    (z ≤ 23 / 10 ∧ gapTime 2 z = 0 ∧ gapTime 3 z = 0) ∨
      ((23 / 10 ≤ z ∧ z ≤ 27 / 10) ∧ gapTime 2 z ∈ Icc (0 : ℝ) 1 ∧ gapTime 3 z = 0) ∨
      ((27 / 10 ≤ z ∧ z ≤ 31 / 10) ∧ gapTime 2 z = 1 ∧ gapTime 3 z = 0) ∨
      ((31 / 10 ≤ z ∧ z ≤ 17 / 5) ∧ gapTime 2 z = 1 ∧ gapTime 3 z ∈ Icc (0 : ℝ) 1) ∨
      (17 / 5 ≤ z ∧ gapTime 2 z = 1 ∧ gapTime 3 z = 1) := by
  have h₃ : ∀ w : ℝ, w ≤ 31 / 10 → gapTime 3 w = 0 := fun w h =>
    gapTime_eq_zero (h.trans (by simp [gapLow]))
  have h₂ : ∀ w : ℝ, 27 / 10 ≤ w → gapTime 2 w = 1 := fun w h =>
    gapTime_eq_one (le_trans (by simp [gapHigh]) h)
  rcases le_total z (23 / 10) with h | h
  · exact Or.inl ⟨h, gapTime_eq_zero (h.trans (by simp [gapLow])), h₃ z (by linarith)⟩
  rcases le_total z (27 / 10) with h' | h'
  · exact Or.inr (Or.inl ⟨⟨h, h'⟩, gapTime_mem 2 z, h₃ z (by linarith)⟩)
  rcases le_total z (31 / 10) with h'' | h''
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h', h''⟩, h₂ z h', h₃ z h''⟩))
  rcases le_total z (17 / 5) with h₄ | h₄
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h'', h₄⟩, h₂ z h', gapTime_mem 3 z⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₄, h₂ z h',
      gapTime_eq_one (le_trans (by simp [gapHigh]) h₄)⟩)))

set_option maxHeartbeats 4000000 in
/-- **Bands and legs of `{3, 4}` stay apart.** -/
theorem isApart_threeFourPlan (i : Bool) : threeFourPlan.IsApart {3, 4} i where
  face k hk j hj := by
    rw [endLevel_threeFourPlan hk, middleLevel_threeFourPlan]
    cases i <;> fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases j <;> first
          | exact absurd hj (by decide)
          | (simp [threeFourEnd, threeFourMiddle, lt_abs]; norm_num))
  band k hk k' hk' hne j j' := by
    have hF := faceOffset_threeFourPlan k j
    rw [PatternPlan.faceOffset] at hF
    rw [endLevel_threeFourPlan hk', slotSign_threeFourPlan, faceSpot_threeFourPlan,
      middleLevel_threeFourPlan, middleLevel_threeFourPlan, hF, place_zero_eq]
    refine fun h₀ h₁ => lt_of_le_of_lt (b := threeFourReach k) ?_ ?_
    · rw [← faceOffset_threeFourPlan]
      exact abs_faceOffset_threeFourPlan k j
    cases i <;> fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases k' <;> first
          | exact absurd hk' (by decide)
          | exact absurd rfl hne
          | (fin_cases j' <;> revert h₀ h₁ <;>
              simp [threeFourPlan, threeFourEnd, threeFourMiddle, threeFourSlots, threeFourSpot,
                threeFourReach, quadMiddle, planForm, DualModel.isUpper, outward, lt_abs] <;>
              norm_num))

/-- Three times the coordinates of the spots of the legs of `{3, 4}`, and a hundred times the
lowest and highest height at which a leg passes over its spot. -/
def threeFourSpan : Fin 5 → Fin 4 → (ℤ × ℤ) × ℤ × ℤ :=
  ![![((8, 0), 52, 200), ((2, -3), 52, 80), ((4, 1), 25, 48), ((4, -7), 25, 48)],
    ![((8, 0), 200, 348), ((2, 3), 320, 348), ((4, 7), 352, 375), ((4, -1), 352, 375)],
    ![((2, -3), 80, 198), ((2, 3), 202, 320), ((-2, 4), 25, 198), ((-2, -4), 202, 375)],
    ![((4, 1), 25, 98), ((4, 7), 102, 375), ((-2, 4), 25, 98), ((0, 0), 102, 200)],
    ![((4, -7), 25, 298), ((4, -1), 302, 375), ((-2, -4), 302, 375), ((0, 0), 200, 298)]]

theorem spot_threeFourSpan (k : Fin 5) (j : Fin 4) : threeFourSpot k j =
    (((threeFourSpan k j).1.1 : ℝ) / 3, ((threeFourSpan k j).1.2 : ℝ) / 3) := by
  fin_cases k <;> fin_cases j <;> simp [threeFourSpot, threeFourSpan]

theorem passes_threeFourSpan {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({3, 4} : Finset (Fin 5)) i) {j : Fin 4} {z : ℝ}
    (h : threeFourPlan.Passes {3, 4} i k j z) :
    ((threeFourSpan k j).2.1 : ℝ) ≤ 100 * z ∧ 100 * z ≤ ((threeFourSpan k j).2.2 : ℝ) := by
  simp only [PatternPlan.Passes, endLevel_threeFourPlan hk, slotSign_threeFourPlan,
    middleLevel_threeFourPlan] at h
  obtain ⟨h₀, h₁⟩ := h
  fin_cases k <;> fin_cases j <;>
    simp [threeFourEnd, threeFourMiddle, threeFourSlots, DualModel.isUpper, outward] at h₀ h₁ <;>
    simp [threeFourSpan] <;> constructor <;> linarith

/-- Where two legs pass at one height the pairing of their spots keeps off zero in each regime of
the two turns, but once in the third gap on the side of three cells. -/
theorem span_regimes :
    ∀ i, ∀ k ∈ sideSet ({3, 4} : Finset (Fin 5)) i, ∀ k' ∈ sideSet ({3, 4} : Finset (Fin 5)) i,
    ∀ j j', (threeFourSpan k j).1 ≠ (threeFourSpan k' j').1 →
      let x := (threeFourSpan k j).1.1 - (threeFourSpan k' j').1.1
      let y := (threeFourSpan k j).1.2 - (threeFourSpan k' j').1.2
      let lo := max (threeFourSpan k j).2.1 (threeFourSpan k' j').2.1
      let hi := min (threeFourSpan k j).2.2 (threeFourSpan k' j').2.2
      hi < lo ∨ ((230 < lo ∨ x - y ≠ 0) ∧
        (hi < 230 ∨ 270 < lo ∨ (0 < x - y ∧ 0 < -x - 3 * y) ∨ (x - y < 0 ∧ -x - 3 * y < 0) ∨
          (i = true ∧ 8 * x = 20 * y ∧ x + y ≠ 0)) ∧
        (hi < 270 ∨ 310 < lo ∨ -x - 3 * y ≠ 0) ∧
        (hi < 310 ∨ 340 < lo ∨ (0 < -x - 3 * y ∧ 0 < -y) ∨ (-x - 3 * y < 0 ∧ -y < 0)) ∧
        (hi < 340 ∨ -y ≠ 0)) := by
  decide +kernel

/-- A point between two numbers of one strict sign is not zero. -/
theorem combination_ne_zero {g p q : ℝ} (hg : g ∈ Icc (0 : ℝ) 1)
    (h : (0 < p ∧ 0 < q) ∨ (p < 0 ∧ q < 0)) : (1 - g) * p + g * q ≠ 0 := by
  obtain ⟨g₀, g₁⟩ := hg
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> intro e <;>
    rcases lt_or_eq_of_le g₀ with g₀' | rfl <;> nlinarith

/-- **The crossing of two verticals of `{3, 4}`**: two legs of one side that pass a height over
two spots are seen at one place there only at one share of the third gap, on the side of three
cells. -/
theorem gapTime_of_same_place_threeFour {i : Bool} {k k' : Fin 5}
    (hk : k ∈ sideSet ({3, 4} : Finset (Fin 5)) i)
    (hk' : k' ∈ sideSet ({3, 4} : Finset (Fin 5)) i) {j j' : Fin 4}
    (hne : threeFourPlan.faceSpot k j ≠ threeFourPlan.faceSpot k' j') {z : ℝ}
    (h₁ : threeFourPlan.Passes {3, 4} i k j z) (h₂ : threeFourPlan.Passes {3, 4} i k' j' z)
    (he : (PatternPlan.bands isTurning_threeFourPlan).along z
      (threeFourPlan.faceSpot k j - threeFourPlan.faceSpot k' j') = 0) :
    i = true ∧ gapTime 2 z = 3 / 14 := by
  rw [faceSpot_threeFourPlan, faceSpot_threeFourPlan, spot_threeFourSpan,
    spot_threeFourSpan] at hne he
  rw [along_threeFourPlan] at he
  obtain ⟨p₀, p₁⟩ := passes_threeFourSpan hk h₁
  obtain ⟨q₀, q₁⟩ := passes_threeFourSpan hk' h₂
  have key := span_regimes i k hk k' hk' j j' fun e => hne (by rw [e])
  simp only [Prod.fst_sub, Prod.snd_sub] at key he
  set x := (threeFourSpan k j).1.1 - (threeFourSpan k' j').1.1 with hx
  set y := (threeFourSpan k j).1.2 - (threeFourSpan k' j').1.2 with hy
  set lo := max (threeFourSpan k j).2.1 (threeFourSpan k' j').2.1 with hlo
  set hi := min (threeFourSpan k j).2.2 (threeFourSpan k' j').2.2 with hhi
  have zl : (lo : ℝ) ≤ 100 * z := by rw [hlo, Int.cast_max]; exact max_le p₀ q₀
  have zh : 100 * z ≤ (hi : ℝ) := by rw [hhi, Int.cast_min]; exact le_min p₁ q₁
  have he' : (1 - 2 * gapTime 2 z + gapTime 3 z) * (x : ℝ) +
      (-1 - 2 * gapTime 2 z + 2 * gapTime 3 z) * (y : ℝ) = 0 := by
    rw [hx, hy]
    push_cast
    linarith
  have above : ∀ {n : ℤ}, n < lo → (n : ℝ) < 100 * z := fun h => (Int.cast_lt.2 h).trans_le zl
  have below : ∀ {n : ℤ}, hi < n → 100 * z < (n : ℝ) := fun h => zh.trans_lt (Int.cast_lt.2 h)
  have cast0 : ∀ {n : ℤ}, (n : ℝ) = 0 → n = 0 := fun h => Int.cast_eq_zero.1 h
  rcases key with h | ⟨r₁, r₂, r₃, r₄, r₅⟩
  · exact absurd (zl.trans zh) (not_le.2 (Int.cast_lt.2 h))
  rcases threeFourGaps_cases z with ⟨hz, ha, hb⟩ | ⟨⟨hz, hz'⟩, hg, hb⟩ | ⟨⟨hz, hz'⟩, ha, hb⟩ |
    ⟨⟨hz, hz'⟩, ha, hg⟩ | ⟨hz, ha, hb⟩
  · exfalso
    rw [ha, hb] at he'
    rcases r₁ with h | h
    · have := above h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))
  · rw [hb] at he'
    rcases r₂ with h | h | h | h | ⟨hi', h, hxy⟩
    · exfalso; have := below h; norm_num at this; linarith
    · exfalso; have := above h; norm_num at this; linarith
    · exact absurd (by push_cast; linarith) (combination_ne_zero hg (p := ((x - y : ℤ) : ℝ))
        (q := ((-x - 3 * y : ℤ) : ℝ)) (Or.inl ⟨Int.cast_pos.2 h.1, Int.cast_pos.2 h.2⟩))
    · exact absurd (by push_cast; linarith) (combination_ne_zero hg (p := ((x - y : ℤ) : ℝ))
        (q := ((-x - 3 * y : ℤ) : ℝ)) (Or.inr ⟨Int.cast_lt_zero.2 h.1, Int.cast_lt_zero.2 h.2⟩))
    · refine ⟨hi', mul_right_cancel₀ (fun e => hxy (cast0 e)) ?_⟩
      have h' : (8 : ℝ) * x = 20 * y := by exact_mod_cast h
      push_cast
      linarith
  · exfalso
    rw [ha, hb] at he'
    rcases r₃ with h | h | h
    · have := below h; norm_num at this; linarith
    · have := above h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))
  · exfalso
    rw [ha] at he'
    rcases r₄ with h | h | h | h
    · have := below h; norm_num at this; linarith
    · have := above h; norm_num at this; linarith
    · exact combination_ne_zero hg (p := ((-x - 3 * y : ℤ) : ℝ)) (q := ((-y : ℤ) : ℝ))
        (Or.inl ⟨Int.cast_pos.2 h.1, Int.cast_pos.2 h.2⟩) (by push_cast; linarith)
    · exact combination_ne_zero hg (p := ((-x - 3 * y : ℤ) : ℝ)) (q := ((-y : ℤ) : ℝ))
        (Or.inr ⟨Int.cast_lt_zero.2 h.1, Int.cast_lt_zero.2 h.2⟩) (by push_cast; linarith)
  · exfalso
    rw [ha, hb] at he'
    rcases r₅ with h | h
    · have := below h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))

/-- How far the loops of the cells of `{3, 4}` reach at least. -/
def threeFourLoop : Fin 5 → ℝ :=
  ![9 / 5000, 47 / 12500, 0, 0, 17 / 5000]

/-- **The loops of `{3, 4}`.** -/
theorem peak_threeFourPlan {k : Fin 5} {j : Fin 4} (hn : threeFourPlan.IsTurned k j) :
    threeFourPlan.loopHeight k j (threeFourPlan.turnTime k j) ∈
      Icc (threeFourLoop k) (1 / 160) := by
  have hc := isCoreTilt_threeFourPlan
  have hs := isSteep_threeFourPlan
  refine ⟨?_, PatternPlan.loopHeight_turnTime_le hc hs hn⟩
  have hb := (isTurned_threeFourPlan k j).1 hn
  have key : ∀ c : ℝ, c ∈ Icc (18 / 1000 : ℝ) (199 / 200) →
      threeFourPlan.turnProfile k c ≤ threeFourPlan.loopHeight k j (threeFourPlan.turnTime k j) :=
    fun c hm => PatternPlan.turnProfile_le_peak hc hs hn hm
  fin_cases k
  · exact profile_threeFour_zero.2.trans (key _ ⟨by norm_num, by norm_num⟩)
  · exact profile_threeFour_one.2.ge.trans (key _ ⟨by norm_num, by norm_num⟩)
  · exact absurd hb (by fin_cases j <;> simp [threeFourBend])
  · exact absurd hb (by fin_cases j <;> simp [threeFourBend])
  · exact profile_threeFour_four.ge.trans (key _ ⟨by norm_num, by norm_num⟩)

/-- A turn of `{3, 4}` is at its peak. -/
theorem legZ_turn_threeFour {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({3, 4} : Finset (Fin 5)) i) {j : Fin 4}
    (hn : threeFourPlan.IsTurned k j)
    {cut : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      i).card × Fin 4 → ℝ}
    (hrun : IsRunning threeFour_places_mem true i cut) :
    threeFourPlan.legZ k j (threeFourPlan.turnTime k j) = threeFourMiddle k +
      outward (threeFourUp k j) * threeFourPlan.loopHeight k j (threeFourPlan.turnTime k j) := by
  have h := PatternPlan.legZ_turnTime threeFour_places_mem hrun (c := (slot hk, j))
    (by simpa [missed_slot] using hn) (threeFourPlan.turnTime k j)
  simp only [missed_slot, middleLevel_threeFourPlan, outgoing_threeFourPlan hk] at h
  exact h

end DefectTQFT.MoveBall

end

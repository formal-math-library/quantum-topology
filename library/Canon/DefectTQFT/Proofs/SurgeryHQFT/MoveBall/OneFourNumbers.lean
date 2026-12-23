/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plans

/-!
# The numbers of the drawings of the pattern `{1, 4}`

The legs of the plan of `{1, 4}` run in their directions and the direction of its column turns in
two gaps only.  Two verticals are seen at one
place in three of the turns only, all on the side of two cells.

## Main results

* `DefectTQFT.MoveBall.outgoing_oneFourPlan`: the directions.
* `DefectTQFT.MoveBall.endLevel_oneFourPlan`, `DefectTQFT.MoveBall.faceSpot_oneFourPlan`: the ends
  and spots of the legs.
* `DefectTQFT.MoveBall.along_oneFourPlan`, `DefectTQFT.MoveBall.aside_oneFourPlan`: the pairings.
* `DefectTQFT.MoveBall.gapTime_of_same_place_oneFour`: the crossings.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)

/-- The ends of the legs of `{1, 4}`. -/
def oneFourEnd : Fin 5 → Fin 4 → ℝ :=
  ![![15 / 4, 4 / 5, 16 / 5, 1 / 4], ![15 / 4, 1 / 4, 15 / 4, 2], ![4 / 5, 1 / 4, 2, 1 / 4],
    ![16 / 5, 15 / 4, 2, 15 / 4], ![1 / 4, 2, 1 / 4, 15 / 4]]

/-- The spots of the legs of `{1, 4}`. -/
def oneFourSpot : Fin 5 → Fin 4 → ℝ × ℝ :=
  ![![(-2 / 3, -4 / 3), (2 / 3, -1), (2 / 3, 1), (-2 / 3, 4 / 3)],
    ![(-2 / 3, -4 / 3), (4 / 3, -7 / 3), (4 / 3, -1 / 3), (0, 0)],
    ![(2 / 3, -1), (4 / 3, -7 / 3), (8 / 3, 0), (4 / 3, 1 / 3)],
    ![(2 / 3, 1), (4 / 3, -1 / 3), (8 / 3, 0), (4 / 3, 7 / 3)],
    ![(-2 / 3, 4 / 3), (0, 0), (4 / 3, 1 / 3), (4 / 3, 7 / 3)]]

/-- Whether a leg of `{1, 4}` runs up. -/
def oneFourUp : Fin 5 → Fin 4 → Bool :=
  ![![true, false, true, false], ![true, false, true, false], ![true, false, true, false],
    ![false, true, false, true], ![false, true, false, true]]

theorem isUpper_oneFourSlots (k : Fin 5) (j : Fin 4) :
    DualModel.isUpper (oneFourSlots k j) = oneFourUp k j := by
  revert k j
  decide

theorem slotSign_oneFourPlan (k : Fin 5) (j : Fin 4) :
    oneFourPlan.slotSign k j = outward (oneFourUp k j) := by
  rw [PatternPlan.slotSign, hasSlots_oneFourPlan.faceSlot_eq, isUpper_oneFourSlots]

/-- **The legs of `{1, 4}` run in their directions.** -/
theorem outgoing_oneFourPlan (i : Bool)
    (t : Fin ((squeezedCells oneFourPlan.isTilt_tiltMap oneFour_places_mem).system false i).card)
    (j : Fin 4) :
    outward (((squeezedCells oneFourPlan.isTilt_tiltMap oneFour_places_mem).system false i).outgoing
      (t, j)) = oneFourPlan.slotSign (missed {1, 4} i t) j := by
  rw [slotSign_oneFourPlan]
  refine congrArg outward ?_
  have key : ∀ i, ∀ k ∈ sideSet ({1, 4} : Finset (Fin 5)) i, ∀ j,
      (cellSign false i k == DualModel.isUpper j) = oneFourUp k j := by
    unfold cellSign
    decide
  exact key i _ (missed_mem _ i t) j

theorem faceSpot_oneFourPlan (k : Fin 5) (j : Fin 4) :
    oneFourPlan.faceSpot k j = oneFourSpot k j := by
  rw [hasSlots_oneFourPlan.faceSpot_eq]
  fin_cases k <;> fin_cases j <;>
    simp [oneFourPlan, oneFourSlots, shadowMiddle, oneFourSpot]

theorem endLevel_oneFourPlan {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({1, 4} : Finset (Fin 5)) i) (j : Fin 4) :
    oneFourPlan.endLevel {1, 4} i k j = oneFourEnd k j := by
  have hmem : ∀ i, ∀ k ∈ sideSet ({1, 4} : Finset (Fin 5)) i, ∀ j,
      (k.succAbove j ∈ sideSet ({1, 4} : Finset (Fin 5)) i ↔
        (![![false, true, true, false], ![false, false, false, true],
          ![true, false, true, false], ![true, false, true, false],
          ![false, true, false, false]] : Fin 5 → Fin 4 → Bool) k j = true) := by decide
  rw [PatternPlan.endLevel, faceLevel_eq_table, hasSlots_oneFourPlan.faceSlot_eq,
    isUpper_oneFourSlots]
  simp only [hmem i k hk]
  fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, shadowLevel, oneFourEnd,
    oneFourUp]

/-- **The pairing with the direction of the column of `{1, 4}`.** -/
theorem along_oneFourPlan (z : ℝ) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_oneFourPlan).along z v =
      -(1 + 2 * gapTime 1 z) * v.1 + (1 - 2 * gapTime 1 z + 2 * gapTime 3 z) * v.2 := by
  simp [Bands.along, Bands.dirAt, PatternPlan.bands, oneFourPlan, bandPos, gapTime,
    Fin.sum_univ_four]
  ring

/-- **The pairing at a right angle.** -/
theorem aside_oneFourPlan (z : ℝ) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_oneFourPlan).aside z v =
      (1 - 2 * gapTime 1 z + 2 * gapTime 3 z) * v.1 + (1 + 2 * gapTime 1 z) * v.2 := by
  simp [Bands.aside, Bands.dirAt, PatternPlan.bands, oneFourPlan, bandPos, gapTime,
    Fin.sum_univ_four]
  ring

theorem gapTime_eq_zero {k : Fin 4} {z : ℝ} (h : z ≤ gapLow k) : gapTime k z = 0 :=
  smoothStep_of_le (gapLow_lt_gapHigh k) h

theorem gapTime_eq_one {k : Fin 4} {z : ℝ} (h : gapHigh k ≤ z) : gapTime k z = 1 :=
  smoothStep_of_ge (gapLow_lt_gapHigh k) h

/-- The two turns of the column of `{1, 4}` by height. -/
theorem gapTimes_cases (z : ℝ) :
    (z ≤ 13 / 10 ∧ gapTime 1 z = 0 ∧ gapTime 3 z = 0) ∨
      ((13 / 10 ≤ z ∧ z ≤ 17 / 10) ∧ gapTime 1 z ∈ Icc (0 : ℝ) 1 ∧ gapTime 3 z = 0) ∨
      ((17 / 10 ≤ z ∧ z ≤ 31 / 10) ∧ gapTime 1 z = 1 ∧ gapTime 3 z = 0) ∨
      ((31 / 10 ≤ z ∧ z ≤ 17 / 5) ∧ gapTime 1 z = 1 ∧ gapTime 3 z ∈ Icc (0 : ℝ) 1) ∨
      (17 / 5 ≤ z ∧ gapTime 1 z = 1 ∧ gapTime 3 z = 1) := by
  rcases le_total z (13 / 10) with h | h
  · exact Or.inl ⟨h, gapTime_eq_zero (by norm_num [gapLow]; linarith),
      gapTime_eq_zero (le_trans (by linarith : z ≤ 31 / 10) (by simp [gapLow]))⟩
  rcases le_total z (17 / 10) with h' | h'
  · exact Or.inr (Or.inl ⟨⟨h, h'⟩, gapTime_mem 1 z,
      gapTime_eq_zero (le_trans (by linarith : z ≤ 31 / 10) (by simp [gapLow]))⟩)
  rcases le_total z (31 / 10) with h'' | h''
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h', h''⟩, gapTime_eq_one (by norm_num [gapHigh]; linarith),
      gapTime_eq_zero (le_trans (by linarith : z ≤ 31 / 10) (by simp [gapLow]))⟩))
  have ha : gapTime 1 z = 1 := gapTime_eq_one (by norm_num [gapHigh]; linarith)
  rcases le_total z (17 / 5) with h₃ | h₃
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h'', h₃⟩, ha, gapTime_mem 3 z⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₃, ha,
      gapTime_eq_one (le_trans (by simp [gapHigh]) h₃)⟩)))

/-- Three times the coordinates of the spots of the legs of `{1, 4}`, and a hundred times the
lowest and highest height at which a leg passes over its spot. -/
def oneFourSpan : Fin 5 → Fin 4 → (ℤ × ℤ) × ℤ × ℤ :=
  ![![((-2, -4), 202, 375), ((2, -3), 80, 198), ((2, 3), 202, 320), ((-2, 4), 25, 198)],
    ![((-2, -4), 302, 375), ((4, -7), 25, 298), ((4, -1), 302, 375), ((0, 0), 200, 298)],
    ![((2, -3), 52, 80), ((4, -7), 25, 48), ((8, 0), 52, 200), ((4, 1), 25, 48)],
    ![((2, 3), 320, 348), ((4, -1), 352, 375), ((8, 0), 200, 348), ((4, 7), 352, 375)],
    ![((-2, 4), 25, 98), ((0, 0), 102, 200), ((4, 1), 25, 98), ((4, 7), 102, 375)]]

theorem spot_oneFourSpan (k : Fin 5) (j : Fin 4) : oneFourSpot k j =
    (((oneFourSpan k j).1.1 : ℝ) / 3, ((oneFourSpan k j).1.2 : ℝ) / 3) := by
  fin_cases k <;> fin_cases j <;> simp [oneFourSpot, oneFourSpan]

theorem passes_oneFourSpan {i : Bool} {k : Fin 5}
    (hk : k ∈ sideSet ({1, 4} : Finset (Fin 5)) i) {j : Fin 4} {z : ℝ}
    (h : oneFourPlan.Passes {1, 4} i k j z) :
    ((oneFourSpan k j).2.1 : ℝ) ≤ 100 * z ∧ 100 * z ≤ ((oneFourSpan k j).2.2 : ℝ) := by
  simp only [PatternPlan.Passes, endLevel_oneFourPlan hk, slotSign_oneFourPlan] at h
  obtain ⟨h₀, h₁⟩ := h
  fin_cases k <;> fin_cases j <;>
    simp [oneFourPlan, oneFourEnd, oneFourUp, middleLevel, outward] at h₀ h₁ <;>
    simp [oneFourSpan] <;> constructor <;> linarith

/-- Where two legs pass at one height the pairing of their spots keeps off zero in each regime of
the two turns, but at three shares of the turns on the side of two cells. -/
theorem oneFourSpan_regimes :
    ∀ i, ∀ k ∈ sideSet ({1, 4} : Finset (Fin 5)) i, ∀ k' ∈ sideSet ({1, 4} : Finset (Fin 5)) i,
    ∀ j j', (oneFourSpan k j).1 ≠ (oneFourSpan k' j').1 →
      let x := (oneFourSpan k j).1.1 - (oneFourSpan k' j').1.1
      let y := (oneFourSpan k j).1.2 - (oneFourSpan k' j').1.2
      let lo := max (oneFourSpan k j).2.1 (oneFourSpan k' j').2.1
      let hi := min (oneFourSpan k j).2.2 (oneFourSpan k' j').2.2
      hi < lo ∨ ((130 < lo ∨ y - x ≠ 0) ∧
        (hi < 130 ∨ 170 < lo ∨ (0 < y - x ∧ 0 < -3 * x - y) ∨ (y - x < 0 ∧ -3 * x - y < 0) ∨
          (i = false ∧ x + y ≠ 0 ∧ (4 * y = 7 * x ∨ x = 0))) ∧
        (hi < 170 ∨ 310 < lo ∨ -3 * x - y ≠ 0) ∧
        (hi < 310 ∨ 340 < lo ∨ (0 < -3 * x - y ∧ 0 < y - 3 * x) ∨
          (-3 * x - y < 0 ∧ y - 3 * x < 0) ∨ (i = false ∧ x = 0 ∧ y ≠ 0)) ∧
        (hi < 340 ∨ y - 3 * x ≠ 0)) := by
  decide +kernel

/-- **The crossings of `{1, 4}`**: two legs of one side that pass a height over two spots are seen
at one place there only at three shares of the turns, on the side of two cells. -/
theorem gapTime_of_same_place_oneFour {i : Bool} {k k' : Fin 5}
    (hk : k ∈ sideSet ({1, 4} : Finset (Fin 5)) i)
    (hk' : k' ∈ sideSet ({1, 4} : Finset (Fin 5)) i) {j j' : Fin 4}
    (hne : oneFourPlan.faceSpot k j ≠ oneFourPlan.faceSpot k' j') {z : ℝ}
    (h₁ : oneFourPlan.Passes {1, 4} i k j z) (h₂ : oneFourPlan.Passes {1, 4} i k' j' z)
    (he : (PatternPlan.bands isTurning_oneFourPlan).along z
      (oneFourPlan.faceSpot k j - oneFourPlan.faceSpot k' j') = 0) :
    i = false ∧ (gapTime 1 z = 3 / 22 ∨ gapTime 1 z = 1 / 2 ∨ gapTime 3 z = 1 / 2) := by
  rw [faceSpot_oneFourPlan, faceSpot_oneFourPlan, spot_oneFourSpan, spot_oneFourSpan] at hne he
  rw [along_oneFourPlan] at he
  obtain ⟨p₀, p₁⟩ := passes_oneFourSpan hk h₁
  obtain ⟨q₀, q₁⟩ := passes_oneFourSpan hk' h₂
  have key := oneFourSpan_regimes i k hk k' hk' j j' fun e => hne (by rw [e])
  simp only [Prod.fst_sub, Prod.snd_sub] at key he
  set x := (oneFourSpan k j).1.1 - (oneFourSpan k' j').1.1 with hx
  set y := (oneFourSpan k j).1.2 - (oneFourSpan k' j').1.2 with hy
  set lo := max (oneFourSpan k j).2.1 (oneFourSpan k' j').2.1 with hlo
  set hi := min (oneFourSpan k j).2.2 (oneFourSpan k' j').2.2 with hhi
  have zl : (lo : ℝ) ≤ 100 * z := by rw [hlo, Int.cast_max]; exact max_le p₀ q₀
  have zh : 100 * z ≤ (hi : ℝ) := by rw [hhi, Int.cast_min]; exact le_min p₁ q₁
  have he' : -(1 + 2 * gapTime 1 z) * (x : ℝ) +
      (1 - 2 * gapTime 1 z + 2 * gapTime 3 z) * (y : ℝ) = 0 := by
    rw [hx, hy]
    push_cast
    linarith
  have above : ∀ {n : ℤ}, n < lo → (n : ℝ) < 100 * z := fun h => (Int.cast_lt.2 h).trans_le zl
  have below : ∀ {n : ℤ}, hi < n → 100 * z < (n : ℝ) := fun h => zh.trans_lt (Int.cast_lt.2 h)
  have cast0 : ∀ {n : ℤ}, (n : ℝ) = 0 → n = 0 := fun h => Int.cast_eq_zero.1 h
  have segment : ∀ {g : ℝ}, g ∈ Icc (0 : ℝ) 1 → ∀ {p q : ℤ},
      (0 < p ∧ 0 < q) ∨ (p < 0 ∧ q < 0) → (1 - g) * (p : ℝ) + g * q ≠ 0 := by
    intro g hg p q hpq e
    obtain ⟨g₀, g₁⟩ := hg
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hp' : (0 : ℝ) < p := Int.cast_pos.2 hp
      have hq' : (0 : ℝ) < q := Int.cast_pos.2 hq
      rcases g₀.lt_or_eq with g' | rfl <;> nlinarith
    · have hp' : (p : ℝ) < 0 := Int.cast_lt_zero.2 hp
      have hq' : (q : ℝ) < 0 := Int.cast_lt_zero.2 hq
      rcases g₀.lt_or_eq with g' | rfl <;> nlinarith
  rcases key with h | ⟨r₁, r₂, r₃, r₄, r₅⟩
  · exact absurd (zl.trans zh) (not_le.2 (Int.cast_lt.2 h))
  rcases gapTimes_cases z with ⟨hz, ha, hb⟩ | ⟨⟨hz, hz'⟩, hg, hb⟩ | ⟨⟨hz, hz'⟩, ha, hb⟩ |
    ⟨⟨hz, hz'⟩, ha, hg⟩ | ⟨hz, ha, hb⟩
  · exfalso
    rw [ha, hb] at he'
    rcases r₁ with h | h
    · have := above h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))
  · rw [hb] at he'
    rcases r₂ with h | h | h | h | ⟨hi', hxy, h | h⟩
    · exfalso; have := below h; norm_num at this; linarith
    · exfalso; have := above h; norm_num at this; linarith
    · exact absurd (by push_cast; linarith)
        (segment hg (p := y - x) (q := -3 * x - y) (Or.inl h))
    · exact absurd (by push_cast; linarith)
        (segment hg (p := y - x) (q := -3 * x - y) (Or.inr h))
    · refine ⟨hi', Or.inl (mul_right_cancel₀ (fun e => hxy (cast0 e)) ?_)⟩
      have h' : (4 : ℝ) * y = 7 * x := by exact_mod_cast h
      push_cast
      linarith
    · refine ⟨hi', Or.inr (Or.inl (mul_right_cancel₀ (fun e => hxy (cast0 e)) ?_))⟩
      have h' : (x : ℝ) = 0 := by exact_mod_cast h
      rw [h'] at he'
      push_cast
      rw [h']
      linarith
  · exfalso
    rw [ha, hb] at he'
    rcases r₃ with h | h | h
    · have := below h; norm_num at this; linarith
    · have := above h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))
  · rw [ha] at he'
    rcases r₄ with h | h | h | h | ⟨hi', h, hy₀⟩
    · exfalso; have := below h; norm_num at this; linarith
    · exfalso; have := above h; norm_num at this; linarith
    · exact absurd (by push_cast; linarith)
        (segment hg (p := -3 * x - y) (q := y - 3 * x) (Or.inl h))
    · exact absurd (by push_cast; linarith)
        (segment hg (p := -3 * x - y) (q := y - 3 * x) (Or.inr h))
    · refine ⟨hi', Or.inr (Or.inr (mul_right_cancel₀ (fun e => hy₀ (cast0 e)) ?_))⟩
      have h' : (x : ℝ) = 0 := by exact_mod_cast h
      rw [h'] at he'
      linarith
  · exfalso
    rw [ha, hb] at he'
    rcases r₅ with h | h
    · have := below h; norm_num at this; linarith
    · exact h (cast0 (by push_cast; linarith))

end DefectTQFT.MoveBall

end

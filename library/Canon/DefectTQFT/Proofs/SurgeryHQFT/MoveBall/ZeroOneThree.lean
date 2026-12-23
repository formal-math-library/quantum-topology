/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanEndData
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneBranches

/-!
# The rows of the drawing of the three cells of `{0, 1}`

Eleven heights cut the drawing of the side of three cells into slabs with one event each.  Which
branches reach a height is decided on the tables; in the two bands with turns the offsets tell
their order, and elsewhere they are verticals.

## Main definitions

* `DefectTQFT.MoveBall.zeroOneThreeHeight`, `DefectTQFT.MoveBall.zeroOneThreeRow`: the heights
  and the names of their branches.

## Main results

* `DefectTQFT.MoveBall.isLeftOn_zeroOneLow`, `DefectTQFT.MoveBall.isLeftOn_zeroOneHigh`: the
  orders in the two bands.
* `DefectTQFT.MoveBall.isRowOf_zeroOneThree`: the rows.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (IsLeftOn)

/-- The heights of the rows over the three cells. -/
def zeroOneThreeHeight : Fin 11 → ℝ :=
  ![1 / 4, 1 / 2 - 1 / 1000, 1 / 2 + 1 / 1000, 1 / 2 + 23 / 6250, 6 / 5, 9 / 5, 11 / 5,
    7 / 2 - 1 / 1000, 7 / 2 - 1 / 5000, 7 / 2 + 1 / 1000, 15 / 4]

/-- The names of the branches through the rows, from left to right. -/
def zeroOneThreeRow : Fin 11 → List (Fin 5 × Fin 4 × Bool) :=
  ![[(3, 1, true), (3, 0, false), (2, 0, true)],
    [(3, 1, true), (3, 3, true), (3, 3, false), (3, 0, false), (2, 0, true)],
    [(3, 2, true), (3, 0, true), (3, 3, false), (3, 0, false), (2, 0, true)],
    [(3, 2, true), (3, 0, true), (3, 0, false), (3, 3, false), (2, 0, true)],
    [(2, 2, true), (3, 3, false), (2, 0, true)],
    [(2, 2, true), (2, 0, true), (3, 3, false)],
    [(2, 1, true), (2, 3, true), (4, 3, false)],
    [(2, 1, true), (4, 2, true), (4, 3, false), (4, 0, true), (4, 0, false)],
    [(2, 1, true), (4, 2, true), (4, 0, true), (4, 3, false), (4, 0, false)],
    [(2, 1, true), (4, 1, true), (4, 3, true), (4, 3, false), (4, 0, false)],
    [(2, 1, true), (4, 1, true), (4, 0, false)]]

theorem zeroOneThreeRow_isBranchKey (r : Fin 11) (a : Fin (zeroOneThreeRow r).length) :
    zeroOnePlan.IsBranchKey {0, 1} true ((zeroOneThreeRow r).get a) := by
  rw [isBranchKey_zeroOnePlan]
  have key : ∀ r, ∀ x ∈ zeroOneThreeRow r, x.1 ∈ sideSet ({0, 1} : Finset (Fin 5)) true ∧
      (x.2.2 = false → zeroOneTurned x.1 x.2.1 = true) := by decide
  exact key r _ (List.get_mem _ a)

/-! ### The band of the cell `3` -/

theorem abs_sub_three {z : ℝ} (hz : z ∈ Icc (1 / 2 - 1 / 500 : ℝ) (1 / 2 + 1 / 250)) :
    |z - middleLevel (zeroOnePlan.places.symm 3)| ≤ 1 / 25 := by
  rw [middleLevel_zeroOnePlan, abs_le]
  simp [zeroOneMiddle]
  constructor <;> linarith [hz.1, hz.2]

theorem abs_sub_four {z : ℝ} (hz : z ∈ Icc (7 / 2 - 1 / 500 : ℝ) (7 / 2 + 1 / 500)) :
    |z - middleLevel (zeroOnePlan.places.symm 4)| ≤ 1 / 25 := by
  rw [middleLevel_zeroOnePlan, abs_le]
  simp [zeroOneMiddle]
  constructor <;> linarith [hz.1, hz.2]

/-- **The order in the band of the cell `3`.** -/
theorem isLeftOn_zeroOneLow {I : Set ℝ} :
    (I ⊆ Icc (1 / 2 - 1 / 500) (1 / 2 + 1 / 250) → ∀ b b',
      IsLeftOn isTurning_zeroOnePlan I (3, 1, b) (3, 3, b') ∧
      IsLeftOn isTurning_zeroOnePlan I (3, 2, b) (3, 0, b') ∧
      (∀ j, IsLeftOn isTurning_zeroOnePlan I (3, j, b) (2, 0, b'))) ∧
    (I ⊆ Icc (1 / 2 - 1 / 500) (1 / 2) →
      IsLeftOn isTurning_zeroOnePlan I (3, 3, true) (3, 3, false)) ∧
    (I ⊆ Icc (1 / 2) (1 / 2 + 23 / 6250) →
      IsLeftOn isTurning_zeroOnePlan I (3, 0, true) (3, 0, false) ∧
      IsLeftOn isTurning_zeroOnePlan I (3, 0, true) (3, 3, false) ∧
      ∀ b, IsLeftOn isTurning_zeroOnePlan I (3, 2, b) (3, 3, false)) ∧
    (I ⊆ Icc (1 / 2 - 1 / 500) (1 / 2 + 1 / 500) →
      IsLeftOn isTurning_zeroOnePlan I (3, 3, false) (3, 0, false)) ∧
    (I ⊆ Icc (1 / 2 + 23 / 6250) (1 / 2 + 1 / 250) →
      IsLeftOn isTurning_zeroOnePlan I (3, 0, false) (3, 3, false)) := by
  have hc := isCoreTilt_zeroOnePlan
  have hs := isSteep_zeroOnePlan
  have hord := isOrdered_zeroOnePlan
  have hM := abs_faceOffset_zeroOnePlan 3
  have hn₀ : zeroOnePlan.IsTurned 3 0 := (isTurned_zeroOnePlan 3 0).2 rfl
  have hn₃ : zeroOnePlan.IsTurned 3 3 := (isTurned_zeroOnePlan 3 3).2 rfl
  have he : ∀ {z : ℝ}, 1 / 2 - 1 / 500 ≤ z →
      -(1 / 500) ≤ zeroOnePlan.keyHeight (3, 3, false) z := fun {z} hz => by
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward]
    linarith
  refine ⟨fun hI b b' => ⟨?_, ?_, fun j => ?_⟩, fun hI => ?_, fun hI => ⟨?_, ?_, fun b => ?_⟩,
    fun hI => ?_, fun hI => ?_⟩
  · exact (PatternPlan.isLeftOn_pair hc hs hord (k := 3) (j := 3) b b'
      fun z hz => abs_sub_three (hI hz)).1 rfl
  · exact (PatternPlan.isLeftOn_pair hc hs hord (k := 3) (j := 0) b b'
      fun z hz => abs_sub_three (hI hz)).1 rfl
  · refine IsLeftOn.of_vertical_right hc hs.slow (fun z hz => abs_sub_three (hI hz))
      (fun z hz => ?_) fun u hu _ => lt_of_le_of_lt
        (PatternPlan.legOffset_mem_face hc hs.slow hM hu.1).2 ?_
    · rw [middleLevel_zeroOnePlan, lt_abs]
      right
      simp [zeroOneMiddle]
      linarith [(hI hz).2]
    · rw [faceSpot_zeroOnePlan, faceOffset_zeroOnePlan, place_zero_eq, max_lt_iff]
      fin_cases j <;>
        simp [zeroOnePlan, zeroOneSpot, zeroOneOffset, zeroOneReach, quadMiddle, planForm] <;>
        norm_num
  · refine (PatternPlan.isLeftOn_self hc hs hord hn₃ (le_peak_zeroOnePlan 3 3 hn₃)
      fun z hz => ⟨abs_sub_three ⟨(hI hz).1, (hI hz).2.trans (by norm_num)⟩, ?_⟩).1 rfl
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, zeroOnePeak, outward]
    linarith [(hI hz).1]
  · refine (PatternPlan.isLeftOn_self hc hs hord hn₀
      ((profile_zeroOne_three.2.ge).trans (PatternPlan.turnProfile_le_peak hc hs hn₀
        (c := 18 / 125) ⟨by norm_num, by norm_num⟩))
      fun z hz => ⟨abs_sub_three ⟨le_trans (by norm_num) (hI hz).1,
        (hI hz).2.trans (by norm_num)⟩, ?_⟩).1 rfl
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward]
    linarith [(hI hz).2]
  · refine IsLeftOn.of_lt_le rfl (fun z hz => abs_sub_three ⟨le_trans (by norm_num) (hI hz).1,
      (hI hz).2.trans (by norm_num)⟩) (T := 207 / 250) (fun u hu hz => ?_) fun u hu hz => ?_
    · refine PatternPlan.offset_lt_first hc hs hn₀ hM (by simp [zeroOneReach]; norm_num)
        (c := 18 / 125) (by rw [faceOffset_zeroOnePlan]; simp [zeroOneOffset]; norm_num)
        ⟨by norm_num, by norm_num⟩ (by norm_num) hu ?_
      rw [profile_zeroOne_three.2]
      have := (hI hz).2
      simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward] at this ⊢
      linarith
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he (le_trans (by norm_num) (hI hz).1)),
        faceOffset_zeroOnePlan]
      simp [zeroOneOffset]
      norm_num
  · refine IsLeftOn.of_le_lt rfl (fun z hz => abs_sub_three ⟨le_trans (by norm_num) (hI hz).1,
      (hI hz).2.trans (by norm_num)⟩) (T := 91 / 200)
      (fun u hu _ => (PatternPlan.legOffset_mem_face hc hs.slow hM hu.1).2.trans ?_)
      fun u hu hz => ?_
    · rw [faceOffset_zeroOnePlan]
      simp [zeroOneOffset, zeroOneReach]
      norm_num
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he (le_trans (by norm_num) (hI hz).1)),
        faceOffset_zeroOnePlan]
      simp [zeroOneOffset]
      norm_num
  · refine IsLeftOn.of_le_lt rfl (fun z hz => abs_sub_three ⟨(hI hz).1,
      (hI hz).2.trans (by norm_num)⟩) (T := 17 / 12) (fun u hu hz => ?_) fun u hu hz => ?_
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he (hI hz).1), faceOffset_zeroOnePlan]
      simp [zeroOneOffset]
    · rw [PatternPlan.offset_second hc hs hn₀ hu ?_, faceOffset_zeroOnePlan]
      · simp [zeroOneOffset]
        norm_num
      · have := (hI hz).2
        simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward] at this ⊢
        linarith
  · refine IsLeftOn.of_lt_le rfl (fun z hz => abs_sub_three ⟨le_trans (by norm_num) (hI hz).1,
      (hI hz).2⟩) (T := 17 / 12) (fun u hu hz => ?_) fun u hu hz => ?_
    · refine PatternPlan.offset_lt_second hc hs hn₀ hM (by simp [zeroOneReach]; norm_num)
        (c := 17 / 69) (c' := 18 / 125)
        (by rw [faceOffset_zeroOnePlan]; simp [zeroOneOffset]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [profile_zeroOne_three.1, profile_zeroOne_three.2]; norm_num) hu ?_
      rw [profile_zeroOne_three.1]
      have := (hI hz).1
      simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward] at this ⊢
      linarith
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he (le_trans (by norm_num) (hI hz).1)),
        faceOffset_zeroOnePlan]
      simp [zeroOneOffset]

/-! ### The band of the cell `4` -/

/-- **The order in the band of the cell `4`.** -/
theorem isLeftOn_zeroOneHigh {I : Set ℝ} :
    (I ⊆ Icc (7 / 2 - 1 / 500) (7 / 2 + 1 / 500) → ∀ b b',
      IsLeftOn isTurning_zeroOnePlan I (4, 1, b) (4, 3, b') ∧
      IsLeftOn isTurning_zeroOnePlan I (4, 2, b) (4, 0, b') ∧
      (∀ j, IsLeftOn isTurning_zeroOnePlan I (2, 1, b) (4, j, b'))) ∧
    (I ⊆ Icc (7 / 2) (7 / 2 + 1 / 1000) →
      IsLeftOn isTurning_zeroOnePlan I (4, 3, true) (4, 3, false)) ∧
    (I ⊆ Icc (7 / 2 - 1 / 1000) (7 / 2) →
      IsLeftOn isTurning_zeroOnePlan I (4, 0, true) (4, 0, false) ∧
      ∀ b, IsLeftOn isTurning_zeroOnePlan I (4, 2, b) (4, 3, false)) ∧
    (I ⊆ Icc (7 / 2 - 1 / 500) (7 / 2 + 1 / 500) →
      IsLeftOn isTurning_zeroOnePlan I (4, 3, false) (4, 0, false)) ∧
    (I ⊆ Icc (7 / 2 - 1 / 500) (7 / 2 - 1 / 2000) →
      IsLeftOn isTurning_zeroOnePlan I (4, 3, false) (4, 0, true)) ∧
    (I ⊆ Icc (7 / 2 - 1 / 4000) (7 / 2) →
      IsLeftOn isTurning_zeroOnePlan I (4, 0, true) (4, 3, false)) := by
  have hc := isCoreTilt_zeroOnePlan
  have hs := isSteep_zeroOnePlan
  have hord := isOrdered_zeroOnePlan
  have hM := abs_faceOffset_zeroOnePlan 4
  have hn₀ : zeroOnePlan.IsTurned 4 0 := (isTurned_zeroOnePlan 4 0).2 rfl
  have hn₃ : zeroOnePlan.IsTurned 4 3 := (isTurned_zeroOnePlan 4 3).2 rfl
  have he : ∀ {z : ℝ}, z ≤ 7 / 2 + 1 / 500 →
      -(1 / 500) ≤ zeroOnePlan.keyHeight (4, 3, false) z := fun {z} hz => by
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward]
    linarith
  refine ⟨fun hI b b' => ⟨?_, ?_, fun j => ?_⟩, fun hI => ?_, fun hI => ⟨?_, fun b => ?_⟩,
    fun hI => ?_, fun hI => ?_, fun hI => ?_⟩
  · exact (PatternPlan.isLeftOn_pair hc hs hord (k := 4) (j := 3) b b'
      fun z hz => abs_sub_four (hI hz)).1 rfl
  · exact (PatternPlan.isLeftOn_pair hc hs hord (k := 4) (j := 0) b b'
      fun z hz => abs_sub_four (hI hz)).1 rfl
  · refine IsLeftOn.of_vertical_left hc hs.slow (fun z hz => abs_sub_four (hI hz))
      (fun z hz => ?_) fun u hu _ => lt_of_lt_of_le ?_
        (PatternPlan.legOffset_mem_face hc hs.slow hM hu.1).1
    · rw [middleLevel_zeroOnePlan, lt_abs]
      left
      simp [zeroOneMiddle]
      linarith [(hI hz).1]
    · rw [faceSpot_zeroOnePlan, faceOffset_zeroOnePlan, place_zero_eq, lt_min_iff]
      fin_cases j <;>
        simp [zeroOnePlan, zeroOneSpot, zeroOneOffset, zeroOneReach, quadMiddle, planForm] <;>
        norm_num
  · refine (PatternPlan.isLeftOn_self hc hs hord hn₃ (le_peak_zeroOnePlan 4 3 hn₃)
      fun z hz => ⟨abs_sub_four ⟨le_trans (by norm_num) (hI hz).1,
        (hI hz).2.trans (by norm_num)⟩, ?_⟩).1 rfl
    have := (hI hz).2
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, zeroOnePeak, outward] at this ⊢
    linarith
  · refine (PatternPlan.isLeftOn_self hc hs hord hn₀ (le_peak_zeroOnePlan 4 0 hn₀)
      fun z hz => ⟨abs_sub_four ⟨le_trans (by norm_num) (hI hz).1,
        (hI hz).2.trans (by norm_num)⟩, ?_⟩).1 rfl
    have := (hI hz).1
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, zeroOnePeak, outward] at this ⊢
    linarith
  · refine IsLeftOn.of_le_lt rfl (fun z hz => abs_sub_four ⟨le_trans (by norm_num) (hI hz).1,
      (hI hz).2.trans (by norm_num)⟩) (T := 7 / 20)
      (fun u hu _ => (PatternPlan.legOffset_mem_face hc hs.slow hM hu.1).2.trans ?_)
      fun u hu hz => ?_
    · rw [faceOffset_zeroOnePlan]
      simp [zeroOneOffset, zeroOneReach]
      norm_num
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he ((hI hz).2.trans (by norm_num))),
        faceOffset_zeroOnePlan]
      simp [zeroOneOffset]
      norm_num
  · refine IsLeftOn.of_le_lt rfl (fun z hz => abs_sub_four (hI hz)) (T := 1 / 2)
      (fun u hu hz => ?_) fun u hu hz => ?_
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he (hI hz).2), faceOffset_zeroOnePlan]
      simp [zeroOneOffset]
    · rw [PatternPlan.offset_second hc hs hn₀ hu ?_, faceOffset_zeroOnePlan]
      · simp [zeroOneOffset]
        norm_num
      · have := (hI hz).1
        simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward] at this ⊢
        linarith
  · refine IsLeftOn.of_le_lt rfl (fun z hz => abs_sub_four ⟨(hI hz).1,
      (hI hz).2.trans (by norm_num)⟩) (T := 1 / 2) (fun u hu hz => ?_) fun u hu hz => ?_
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he ((hI hz).2.trans (by norm_num))),
        faceOffset_zeroOnePlan]
      simp [zeroOneOffset]
    · refine PatternPlan.lt_offset_first hc hs hn₀ (by norm_num) (c := 3 / 35) (c' := 27 / 100)
        (by rw [faceOffset_zeroOnePlan]; simp [zeroOneOffset]; norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [profile_zeroOne_four.1, profile_zeroOne_four.2]; norm_num) hu ?_
      rw [profile_zeroOne_four.1]
      have := (hI hz).2
      simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward] at this ⊢
      linarith
  · refine IsLeftOn.of_lt_le rfl (fun z hz => abs_sub_four ⟨le_trans (by norm_num) (hI hz).1,
      (hI hz).2.trans (by norm_num)⟩) (T := 1 / 2) (fun u hu hz => ?_) fun u hu hz => ?_
    · refine PatternPlan.offset_lt_first hc hs hn₀ hM (by simp [zeroOneReach]; norm_num) (c := 3 / 35)
        (by rw [faceOffset_zeroOnePlan]; simp [zeroOneOffset]; norm_num)
        ⟨by norm_num, by norm_num⟩ (by norm_num) hu ?_
      rw [profile_zeroOne_four.1]
      have := (hI hz).1
      simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward] at this ⊢
      linarith
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he ((hI hz).2.trans (by norm_num))),
        faceOffset_zeroOnePlan]
      simp [zeroOneOffset]

/-! ### The rows -/

/-- Away from the bands the neighbours of a row are verticals in their order. -/
theorem isLeftOn_zeroOne_vertical {z : ℝ} {x y : Fin 5 × Fin 4 × Bool}
    (hx : 1 / 100 < |z - zeroOneMiddle x.1|) (hy : 1 / 100 < |z - zeroOneMiddle y.1|)
    (hz : z ≤ 13 / 10 ∧ (-2) * ((zeroOneSpot x.1 x.2.1).1 - (zeroOneSpot y.1 y.2.1).1) +
          5 * ((zeroOneSpot x.1 x.2.1).2 - (zeroOneSpot y.1 y.2.1).2) < 0 ∨
      17 / 10 ≤ z ∧ 3 * ((zeroOneSpot x.1 x.2.1).1 - (zeroOneSpot y.1 y.2.1).1) +
          4 * ((zeroOneSpot x.1 x.2.1).2 - (zeroOneSpot y.1 y.2.1).2) < 0) :
    IsLeftOn isTurning_zeroOnePlan {z} x y := by
  refine IsLeftOn.of_verticals isCoreTilt_zeroOnePlan isSteep_zeroOnePlan.slow
    (fun w hw => by rw [mem_singleton_iff.1 hw, middleLevel_zeroOnePlan]; exact hx)
    (fun w hw => by rw [mem_singleton_iff.1 hw, middleLevel_zeroOnePlan]; exact hy)
    fun w hw => ?_
  rw [mem_singleton_iff.1 hw, faceSpot_zeroOnePlan, faceSpot_zeroOnePlan, along_zeroOnePlan]
  simp only [Prod.fst_sub, Prod.snd_sub]
  rcases gapTime_one_cases z with ⟨h, e⟩ | ⟨h, -⟩ | ⟨h, e⟩ <;>
    rcases hz with ⟨h', he⟩ | ⟨h', he⟩ <;>
    first
      | (exfalso; linarith [h.1, h.2])
      | (exfalso; linarith)
      | (rw [e]; linarith)

/-- **The neighbours in the rows are in their order.** -/
theorem isChain_zeroOneThreeRow (r : Fin 11) :
    (zeroOneThreeRow r).IsChain (IsLeftOn isTurning_zeroOnePlan {zeroOneThreeHeight r}) := by
  obtain ⟨low, low₃, low₀, low₅, low₆⟩ := isLeftOn_zeroOneLow (I := {zeroOneThreeHeight r})
  obtain ⟨high, high₃, high₀, high₅, high₆, high₇⟩ :=
    isLeftOn_zeroOneHigh (I := {zeroOneThreeHeight r})
  simp only [singleton_subset_iff, mem_Icc] at *
  fin_cases r <;> simp only [zeroOneThreeRow, zeroOneThreeHeight, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.isChain_cons_cons, List.isChain_singleton, and_true] at *
  · refine ⟨isLeftOn_zeroOne_vertical ?_ ?_ ?_, isLeftOn_zeroOne_vertical ?_ ?_ ?_⟩ <;>
      simp [zeroOneMiddle, zeroOneSpot, lt_abs] <;> norm_num
  · exact ⟨(low (by norm_num) _ _).1, low₃ (by norm_num), low₅ (by norm_num),
      (low (by norm_num) false true).2.2 0⟩
  · exact ⟨(low (by norm_num) _ _).2.1, (low₀ (by norm_num)).2.1, low₅ (by norm_num),
      (low (by norm_num) false true).2.2 0⟩
  · exact ⟨(low (by norm_num) _ _).2.1, (low₀ (by norm_num)).1, low₆ (by norm_num),
      (low (by norm_num) false true).2.2 3⟩
  · refine ⟨isLeftOn_zeroOne_vertical ?_ ?_ ?_, isLeftOn_zeroOne_vertical ?_ ?_ ?_⟩ <;>
      simp [zeroOneMiddle, zeroOneSpot, lt_abs] <;> norm_num
  · refine ⟨isLeftOn_zeroOne_vertical ?_ ?_ ?_, isLeftOn_zeroOne_vertical ?_ ?_ ?_⟩ <;>
      simp [zeroOneMiddle, zeroOneSpot, lt_abs] <;> norm_num
  · refine ⟨isLeftOn_zeroOne_vertical ?_ ?_ ?_, isLeftOn_zeroOne_vertical ?_ ?_ ?_⟩ <;>
      simp [zeroOneMiddle, zeroOneSpot, lt_abs] <;> norm_num
  · exact ⟨(high (by norm_num) true true).2.2 2, (high₀ (by norm_num)).2 _, high₆ (by norm_num),
      (high₀ (by norm_num)).1⟩
  · exact ⟨(high (by norm_num) true true).2.2 2, (high (by norm_num) _ _).2.1,
      high₇ (by norm_num), high₅ (by norm_num)⟩
  · exact ⟨(high (by norm_num) true true).2.2 1, (high (by norm_num) _ _).1,
      high₃ (by norm_num), high₅ (by norm_num)⟩
  · refine ⟨isLeftOn_zeroOne_vertical ?_ ?_ ?_, isLeftOn_zeroOne_vertical ?_ ?_ ?_⟩ <;>
      simp [zeroOneMiddle, zeroOneSpot, lt_abs] <;> norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).DualData C}
  {A B : Boundary C}
  (h : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).IsDrawnBy
    ((PatternPlan.bands isTurning_zeroOnePlan).shape.turnedRead zeroOneTurns)
    (zeroOnePlan.cuts {0, 1} zeroOneSpots true) d A B)

theorem zeroOneThreeHeight_mem (r : Fin 11) :
    zeroOneThreeHeight r ∈ Icc (1 / 4 : ℝ) (15 / 4) := by
  fin_cases r <;> simp [zeroOneThreeHeight] <;> norm_num

/-- The branches of a row over the three cells. -/
abbrev zeroOneThreeBranches (r : Fin 11) (a : Fin (zeroOneThreeRow r).length) :
    PatternPlan.TiltIndex zeroOne_places_mem true true :=
  PatternPlan.branchAt zeroOne_places_mem true (zeroOneThreeRow_isBranchKey r a)

set_option maxHeartbeats 4000000 in
/-- **The rows over the three cells.** -/
theorem isRowOf_zeroOneThree (r : Fin 11) :
    h.drawing.IsRowOf (columnLevel (zeroOneThreeHeight r))
      (PatternPlan.tiltBranch zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan
        (PatternPlan.isRunning_cuts zeroOne_places_mem isDrawable_zeroOnePlan) h ∘
        zeroOneThreeBranches r) := by
  refine PatternPlan.isRowOf_keys zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan _ h
    (p := fun k _ => zeroOnePeak k) (fun k _ j hn => le_peak_zeroOnePlan k j hn)
    (PatternPlan.seen_cuts zeroOne_places_mem isDrawable_zeroOnePlan)
    (zeroOneThreeHeight_mem r) (fun a => (zeroOneThreeRow r).get a)
    (zeroOneThreeRow_isBranchKey r) (fun a => ?_) (fun x hx hout => ?_)
    (fun a a' e => List.isChain_iff_getElem.1 (isChain_zeroOneThreeRow r) a.1
      (by omega) |> fun h' => by simpa [e] using h')
  · refine keyCrosses_zeroOnePlan (zeroOneThreeRow_isBranchKey r a).1 ?_
    fin_cases r <;> fin_cases a <;>
      simp [zeroOneThreeRow, zeroOneThreeHeight, zeroOneTurned, zeroOneUp, zeroOneMiddle,
        zeroOneRate, zeroOnePeak, zeroOneEnd, outward, sideSet, Fin.succAbove, Fin.lt_def,
        Fin.ext_iff] <;> norm_num
  · refine keyAvoids_zeroOnePlan hx.1 ?_
    have hlist : x ∉ zeroOneThreeRow r := fun hm => hout (List.get_of_mem hm)
    obtain ⟨k, j, b⟩ := x
    have hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) true := hx.1
    have hv : b = false → zeroOneTurned k j = true := (isBranchKey_zeroOnePlan.1 hx).2
    clear hx hout
    fin_cases k <;> first
      | exact absurd hk (by decide)
      | (fin_cases j <;> cases b <;> first
          | exact absurd (hv rfl) (by decide)
          | (fin_cases r <;> first
              | exact absurd (by decide) hlist
              | (simp [zeroOneThreeHeight, zeroOneTurned, zeroOneUp, zeroOneMiddle,
                  zeroOneRate, zeroOnePeak, zeroOneEnd, outward] <;> norm_num)))

end DefectTQFT.MoveBall

end

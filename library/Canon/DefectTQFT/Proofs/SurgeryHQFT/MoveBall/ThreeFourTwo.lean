/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Chains
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourNumbers
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltNeighbours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltSlabs

/-!
# The drawing of the two cells of `{3, 4}`

Five heights cut the drawing of the side of two cells into four slabs: the coupon of the cell
`3`, the turn down of a leg of the cell `4`, the coupon of that cell and the turn up of another
of its legs.  No two strands are seen at one place, so no window is needed.

## Main definitions

* `DefectTQFT.MoveBall.twoLevel`, `DefectTQFT.MoveBall.twoRow0` and its fellows: the heights and
  the names of their branches.
* `DefectTQFT.MoveBall.twoLevels`, `DefectTQFT.MoveBall.twoRows`: the inner levels and the rows.

## Main results

* `DefectTQFT.MoveBall.isRowOf_two0` and its fellows, `DefectTQFT.MoveBall.word_two0` and its
  fellows: the rows and their words.
* `DefectTQFT.MoveBall.isRowChain_two`, `DefectTQFT.MoveBall.isLevelled_two`: the drawing is cut
  by its rows.
* `DefectTQFT.MoveBall.hasSlabValue_two1` and its fellows: the four slabs.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT (couponSlab cupSlab capSlab)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (IsBranchKey KeyCrosses KeyAvoids IsLeftOn IsRunning tiltBranch branchAt)

/-! ### The numbers of the named branches -/

theorem keyHeight_threeFour (x : Fin 5 × Fin 4 × Bool) (z : ℝ) :
    threeFourPlan.keyHeight x z = outward (DualModel.isUpper (threeFourSlots x.1 x.2.1)) *
      (z - threeFourMiddle x.1) := by
  rw [PatternPlan.keyHeight, slotSign_threeFourPlan, middleLevel_threeFourPlan]

theorem keyEnd_threeFour {i : Bool} {x : Fin 5 × Fin 4 × Bool}
    (hx : x.1 ∈ sideSet ({3, 4} : Finset (Fin 5)) i) :
    threeFourPlan.keyEnd {3, 4} i x = outward (DualModel.isUpper (threeFourSlots x.1 x.2.1)) *
      (threeFourEnd x.1 x.2.1 - threeFourMiddle x.1) := by
  rw [PatternPlan.keyEnd, keyHeight_threeFour, endLevel_threeFourPlan hx]

theorem keyRate_threeFour (x : Fin 5 × Fin 4 × Bool) :
    threeFourPlan.keyRate x = ![3 / 175, 3 / 25, 1 / 200, 1 / 200, 9 / 200] x.1 / 1000 := by
  rw [PatternPlan.keyRate, abs_rate_threeFour]

theorem isBranchKey_threeFour {i : Bool} {x : Fin 5 × Fin 4 × Bool}
    (h : x.1 ∈ sideSet ({3, 4} : Finset (Fin 5)) i ∧
      (x.2.2 = false → threeFourBend x.1 x.2.1 = true)) :
    threeFourPlan.IsBranchKey {3, 4} i x :=
  ⟨h.1, fun e => (isTurned_threeFourPlan _ _).2 (h.2 e)⟩

/-- The heights of the rows of the side of two cells. -/
def twoLevel : Fin 5 → ℝ :=
  ![1 / 4, 3 / 2, 3 - 1 / 1000, 3 + 1 / 1000, 15 / 4]

/-- The branches at the bottom. -/
def twoRow0 : Fin 3 → Fin 5 × Fin 4 × Bool :=
  ![(3, 2, true), (3, 0, true), (4, 0, false)]

/-- The branches above the coupon of cell `3`. -/
def twoRow1 : Fin 3 → Fin 5 × Fin 4 × Bool :=
  ![(3, 1, true), (3, 3, true), (4, 0, false)]

/-- The branches below the coupon of cell `4`. -/
def twoRow2 : Fin 5 → Fin 5 × Fin 4 × Bool :=
  ![(3, 1, true), (4, 1, false), (4, 1, true), (4, 3, true), (4, 0, false)]

/-- The branches above that coupon. -/
def twoRow3 : Fin 5 → Fin 5 × Fin 4 × Bool :=
  ![(3, 1, true), (4, 1, false), (4, 2, true), (4, 0, true), (4, 0, false)]

/-- The branches at the top. -/
def twoRow4 : Fin 3 → Fin 5 × Fin 4 × Bool :=
  ![(3, 1, true), (4, 1, false), (4, 2, true)]

theorem isBranchKey_twoRow :
    (∀ a, threeFourPlan.IsBranchKey {3, 4} false (twoRow0 a)) ∧
      (∀ a, threeFourPlan.IsBranchKey {3, 4} false (twoRow1 a)) ∧
      (∀ a, threeFourPlan.IsBranchKey {3, 4} false (twoRow2 a)) ∧
      (∀ a, threeFourPlan.IsBranchKey {3, 4} false (twoRow3 a)) ∧
      ∀ a, threeFourPlan.IsBranchKey {3, 4} false (twoRow4 a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro a <;> apply isBranchKey_threeFour <;> revert a <;> decide

/-- At least so far the loops reach. -/
theorem loop_le_peak : ∀ k ∈ sideSet ({3, 4} : Finset (Fin 5)) false, ∀ j,
    threeFourPlan.IsTurned k j →
    threeFourLoop k ≤ threeFourPlan.loopHeight k j (threeFourPlan.turnTime k j) :=
  fun _ _ _ hn => (peak_threeFourPlan hn).1

/-- **The named branches at the five heights.** -/
theorem keyCrosses_two :
    (∀ a, threeFourPlan.KeyCrosses {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 0)
        (twoRow0 a)) ∧
      (∀ a, threeFourPlan.KeyCrosses {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 1)
        (twoRow1 a)) ∧
      (∀ a, threeFourPlan.KeyCrosses {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 2)
        (twoRow2 a)) ∧
      (∀ a, threeFourPlan.KeyCrosses {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 3)
        (twoRow3 a)) ∧
      ∀ a, threeFourPlan.KeyCrosses {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 4)
        (twoRow4 a) := by
  have hend : ∀ k ∈ sideSet ({3, 4} : Finset (Fin 5)) false, ∀ j,
      threeFourPlan.endLevel {3, 4} false k j = threeFourEnd k j :=
    fun k hk j => endLevel_threeFourPlan hk j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro a <;> fin_cases a <;>
    simp [KeyCrosses, twoLevel, twoRow0, twoRow1, twoRow2, twoRow3, twoRow4, keyHeight_threeFour,
      keyRate_threeFour, keyEnd_threeFour, hend, isTurned_threeFourPlan, threeFourBend,
      threeFourSlots, threeFourMiddle, threeFourEnd, threeFourLoop, sideSet, Fin.succAbove,
      DualModel.isUpper, outward] <;>
    norm_num

/-- **The other named branches avoid the five heights.** -/
theorem keyAvoids_two (x : Fin 5 × Fin 4 × Bool) (hx : threeFourPlan.IsBranchKey {3, 4} false x) :
    (x ∉ range twoRow0 →
        threeFourPlan.KeyAvoids {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 0) x) ∧
      (x ∉ range twoRow1 →
        threeFourPlan.KeyAvoids {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 1) x) ∧
      (x ∉ range twoRow2 →
        threeFourPlan.KeyAvoids {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 2) x) ∧
      (x ∉ range twoRow3 →
        threeFourPlan.KeyAvoids {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 3) x) ∧
      (x ∉ range twoRow4 →
        threeFourPlan.KeyAvoids {3, 4} false (fun k _ => threeFourLoop k) (twoLevel 4) x) := by
  have key : ∀ y : Fin 5 × Fin 4 × Bool, y.1 ∈ sideSet ({3, 4} : Finset (Fin 5)) false →
      (y.2.2 = false → threeFourBend y.1 y.2.1 = true) → ∃ n : Fin 10, y =
        ![(3, 0, true), (3, 1, true), (3, 2, true), (3, 3, true), (4, 0, true), (4, 1, true),
          (4, 2, true), (4, 3, true), (4, 0, false), (4, 1, false)] n := by decide
  obtain ⟨n, rfl⟩ := key x hx.1 fun e => (isTurned_threeFourPlan _ _).1 (hx.2 e)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hout <;> revert hout <;> fin_cases n <;>
    simp [KeyAvoids, twoLevel, twoRow0, twoRow1, twoRow2, twoRow3, twoRow4, keyHeight_threeFour,
      keyRate_threeFour, keyEnd_threeFour, isTurned_threeFourPlan, threeFourBend,
      threeFourSlots, threeFourMiddle, threeFourEnd, threeFourLoop, sideSet,
      DualModel.isUpper, outward] <;>
    norm_num

/-! ### The order of neighbours -/

theorem faceSpot_eq_threeFourSpot (x : Fin 5 × Fin 4 × Bool) :
    threeFourPlan.faceSpot x.1 x.2.1 = threeFourSpot x.1 x.2.1 :=
  faceSpot_threeFourPlan _ _

/-- Two verticals in order. -/
theorem isLeftOn_verticals {z : ℝ} {x y : Fin 5 × Fin 4 × Bool}
    (hx : 1 / 100 < |z - threeFourMiddle x.1|) (hy : 1 / 100 < |z - threeFourMiddle y.1|)
    (h : (1 - 2 * gapTime 2 z + gapTime 3 z) *
        ((threeFourSpot x.1 x.2.1).1 - (threeFourSpot y.1 y.2.1).1) +
      (-1 - 2 * gapTime 2 z + 2 * gapTime 3 z) *
        ((threeFourSpot x.1 x.2.1).2 - (threeFourSpot y.1 y.2.1).2) < 0) :
    threeFourPlan.IsLeftOn isTurning_threeFourPlan {z} x y := by
  refine .of_verticals isCoreTilt_threeFourPlan isSteep_threeFourPlan.slow ?_ ?_ ?_ <;>
    rintro w rfl
  · rwa [middleLevel_threeFourPlan]
  · rwa [middleLevel_threeFourPlan]
  rw [along_threeFourPlan, faceSpot_threeFourPlan, faceSpot_threeFourPlan]
  exact h

/-- A leg of cell `4` near its coupon is between the middles of its faces. -/
theorem offset_mem_four (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    threeFourPlan.legOffset 4 j u ∈ Icc (min (-(19 / 100)) (threeFourOffset 4 j))
      (max (19 / 100) (threeFourOffset 4 j)) := by
  have h := PatternPlan.legOffset_mem_face (plan := threeFourPlan) (k := 4) (j := j)
    isCoreTilt_threeFourPlan isSteep_threeFourPlan.slow (abs_faceOffset_threeFourPlan 4) hu
  rw [faceOffset_threeFourPlan] at h
  simp [threeFourReach] at h
  norm_num at h ⊢
  exact h

/-- After its turn, near the middle level, a leg of cell `4` is over the middle of its face. -/
theorem offset_second_four {j : Fin 4} (hj : threeFourBend 4 j = true) {u z : ℝ}
    (hz : |z - 3| ≤ 1 / 1000) (hu : u ∈ threeFourPlan.keyTimes (4, j, false))
    (he : threeFourPlan.legZ 4 j u = z) :
    threeFourPlan.legOffset 4 j u = threeFourOffset 4 j := by
  rw [PatternPlan.offset_second isCoreTilt_threeFourPlan isSteep_threeFourPlan
    ((isTurned_threeFourPlan _ _).2 hj) hu ?_, faceOffset_threeFourPlan]
  rw [he, keyHeight_threeFour]
  obtain ⟨h₀, h₁⟩ := abs_le.1 hz
  revert hj
  fin_cases j <;> simp [threeFourBend, threeFourSlots, threeFourMiddle, DualModel.isUpper,
    outward] <;> linarith

/-- **Neighbours next to the coupon of cell `4`.** -/
theorem isLeftOn_four {z : ℝ} (hz : |z - 3| ≤ 1 / 1000) :
    threeFourPlan.IsLeftOn isTurning_threeFourPlan {z} (3, 1, true) (4, 1, false) ∧
      threeFourPlan.IsLeftOn isTurning_threeFourPlan {z} (4, 1, false) (4, 2, true) ∧
      threeFourPlan.IsLeftOn isTurning_threeFourPlan {z} (4, 3, true) (4, 0, false) ∧
      threeFourPlan.IsLeftOn isTurning_threeFourPlan {z} (4, 1, true) (4, 3, true) ∧
      threeFourPlan.IsLeftOn isTurning_threeFourPlan {z} (4, 2, true) (4, 0, true) := by
  have hband : ∀ w ∈ ({z} : Set ℝ),
      |w - middleLevel (threeFourPlan.places.symm 4)| ≤ 1 / 25 := by
    rintro w rfl
    rw [middleLevel_threeFourPlan]
    simp [threeFourMiddle]
    linarith
  have hpair := fun j => PatternPlan.isLeftOn_pair (plan := threeFourPlan) (k := 4) (j := j)
    (ht := isTurning_threeFourPlan) isCoreTilt_threeFourPlan isSteep_threeFourPlan
    isOrdered_threeFourPlan true true hband
  refine ⟨?_, ?_, ?_, (hpair 1).2 rfl, (hpair 0).1 rfl⟩
  · refine .of_vertical_left isCoreTilt_threeFourPlan isSteep_threeFourPlan.slow hband
      (fun w hw => ?_) fun u hu hw => ?_
    · rw [mem_singleton_iff.1 hw, middleLevel_threeFourPlan]
      obtain ⟨h₀, h₁⟩ := abs_le.1 hz
      simp [threeFourMiddle]
      rw [lt_abs]
      left
      linarith
    · rw [offset_second_four (z := z) rfl hz hu hw, faceSpot_threeFourPlan, place_zero_eq]
      simp [threeFourPlan, threeFourSpot, threeFourOffset, quadMiddle, planForm]
      norm_num
  · refine .of_le_lt rfl hband (T := -17 / 6) (fun u hu hw => ?_) fun u hu hw => ?_
    · rw [offset_second_four (z := z) rfl hz hu hw]
      simp [threeFourOffset]
    · refine lt_of_lt_of_le ?_ (offset_mem_four 2 hu.1).1
      simp [threeFourOffset]; norm_num
  · refine .of_lt_le rfl hband (T := 19 / 6) (fun u hu hw => ?_) fun u hu hw => ?_
    · refine lt_of_le_of_lt (offset_mem_four 3 hu.1).2 ?_
      simp [threeFourOffset]; norm_num
    · rw [offset_second_four (z := z) rfl hz hu hw]
      simp [threeFourOffset]

/-- **The two branches of a loop of cell `4`**, short of its peak. -/
theorem isLeftOn_loop_four :
    threeFourPlan.IsLeftOn isTurning_threeFourPlan {twoLevel 2} (4, 1, false) (4, 1, true) ∧
      threeFourPlan.IsLeftOn isTurning_threeFourPlan {twoLevel 3} (4, 0, true) (4, 0, false) := by
  constructor
  · refine (PatternPlan.isLeftOn_self isCoreTilt_threeFourPlan isSteep_threeFourPlan
      isOrdered_threeFourPlan ((isTurned_threeFourPlan 4 1).2 rfl)
      (p := threeFourLoop 4) (peak_threeFourPlan ((isTurned_threeFourPlan 4 1).2 rfl)).1
      fun w hw => ?_).2 rfl
    rw [mem_singleton_iff.1 hw, middleLevel_threeFourPlan, keyHeight_threeFour]
    simp [twoLevel, threeFourMiddle, threeFourLoop, threeFourSlots, DualModel.isUpper, outward]
    norm_num
  · refine (PatternPlan.isLeftOn_self isCoreTilt_threeFourPlan isSteep_threeFourPlan
      isOrdered_threeFourPlan ((isTurned_threeFourPlan 4 0).2 rfl)
      (p := threeFourLoop 4) (peak_threeFourPlan ((isTurned_threeFourPlan 4 0).2 rfl)).1
      fun w hw => ?_).1 rfl
    rw [mem_singleton_iff.1 hw, middleLevel_threeFourPlan, keyHeight_threeFour]
    simp [twoLevel, threeFourMiddle, threeFourLoop, threeFourSlots, DualModel.isUpper, outward]
    norm_num

/-! ### The rows -/

/-- Neighbours, by the place of the left one. -/
theorem forall_neighbours {n : ℕ} {r : Fin 5 × Fin 4 × Bool → Fin 5 × Fin 4 × Bool → Prop}
    {T : Fin (n + 1) → Fin 5 × Fin 4 × Bool} (h : ∀ b : Fin n, r (T b.castSucc) (T b.succ))
    (a a' : Fin (n + 1)) (e : a.1 + 1 = a'.1) : r (T a) (T a') := by
  obtain ⟨b, rfl⟩ : ∃ b : Fin n, b.castSucc = a :=
    ⟨⟨a.1, by omega⟩, rfl⟩
  rw [show a' = b.succ from Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at e ⊢; omega)]
  exact h b

variable {cut : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
  false).card × Fin 4 → ℝ} (hrun : IsRunning threeFour_places_mem true false cut)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    false).DualData C}
  {A B : Boundary C} {E : EndTurns}
  (h : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    false).IsDrawnBy ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E) cut d A B)
  (hseen : ∀ c, ∀ u ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
      threeFour_places_mem).system true false).legTimes cut c,
    ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E
        (threeFourPlan.cellSpace (missed {3, 4} false c.1) (leg c.2 u))).2.1 =
      (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
        (threeFourPlan.cellSpace (missed {3, 4} false c.1) (leg c.2 u)))

/-- The branch with a name on the side of two cells. -/
def twoBranch {n : ℕ} (T : Fin n → Fin 5 × Fin 4 × Bool)
    (hT : ∀ a, threeFourPlan.IsBranchKey {3, 4} false (T a)) : Fin n → h.drawing.Branch :=
  tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘ fun a =>
    branchAt threeFour_places_mem true (hT a)

include hseen in
/-- **The bottom row.** -/
theorem isRowOf_two0 : h.drawing.IsRowOf (columnLevel (twoLevel 0))
    (twoBranch hrun h twoRow0 isBranchKey_twoRow.1) := by
  refine PatternPlan.isRowOf_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h loop_le_peak hseen
      ⟨by simp [twoLevel], by simp [twoLevel]; norm_num⟩
    _ _ keyCrosses_two.1 (fun x hx hn => (keyAvoids_two x hx).1 hn) (forall_neighbours (n := 2)
      (r := threeFourPlan.IsLeftOn isTurning_threeFourPlan {twoLevel 0}) (T := twoRow0)
      fun b => ?_)
  fin_cases b <;> refine isLeftOn_verticals ?_ ?_ ?_ <;>
    rw [show twoLevel 0 = 1 / 4 from rfl] <;>
    (try rw [gapTime_eq_zero (k := 2) (by simp [gapLow]; norm_num), gapTime_eq_zero (k := 3)
      (by simp [gapLow]; norm_num)]) <;>
    simp [twoRow0, threeFourMiddle, threeFourSpot] <;> norm_num

include hseen in
/-- **The row above the coupon of cell `3`.** -/
theorem isRowOf_two1 : h.drawing.IsRowOf (columnLevel (twoLevel 1))
    (twoBranch hrun h twoRow1 isBranchKey_twoRow.2.1) := by
  refine PatternPlan.isRowOf_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h loop_le_peak hseen ⟨by simp [twoLevel]; norm_num,
      by simp [twoLevel]; norm_num⟩
    _ _ keyCrosses_two.2.1 (fun x hx hn => (keyAvoids_two x hx).2.1 hn) (forall_neighbours (n := 2)
      (r := threeFourPlan.IsLeftOn isTurning_threeFourPlan {twoLevel 1}) (T := twoRow1)
      fun b => ?_)
  fin_cases b <;> refine isLeftOn_verticals ?_ ?_ ?_ <;>
    rw [show twoLevel 1 = 3 / 2 from rfl] <;>
    (try rw [gapTime_eq_zero (k := 2) (by simp [gapLow]; norm_num), gapTime_eq_zero (k := 3)
      (by simp [gapLow]; norm_num)]) <;>
    simp [twoRow1, threeFourMiddle, threeFourSpot] <;> norm_num

include hseen in
/-- **The row below the coupon of cell `4`.** -/
theorem isRowOf_two2 : h.drawing.IsRowOf (columnLevel (twoLevel 2))
    (twoBranch hrun h twoRow2 isBranchKey_twoRow.2.2.1) := by
  obtain ⟨h₁, -, h₃, h₄, -⟩ := isLeftOn_four (z := twoLevel 2) (by simp [twoLevel])
  refine PatternPlan.isRowOf_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h loop_le_peak hseen ⟨by simp [twoLevel]; norm_num,
      by simp [twoLevel]; norm_num⟩
    _ _ keyCrosses_two.2.2.1 (fun x hx hn => (keyAvoids_two x hx).2.2.1 hn)
    (forall_neighbours (n := 4)
      (r := threeFourPlan.IsLeftOn isTurning_threeFourPlan {twoLevel 2}) (T := twoRow2)
      fun b => ?_)
  fin_cases b
  · exact h₁
  · exact isLeftOn_loop_four.1
  · exact h₄
  · exact h₃

include hseen in
/-- **The row above the coupon of cell `4`.** -/
theorem isRowOf_two3 : h.drawing.IsRowOf (columnLevel (twoLevel 3))
    (twoBranch hrun h twoRow3 isBranchKey_twoRow.2.2.2.1) := by
  obtain ⟨h₁, h₂, -, -, h₅⟩ := isLeftOn_four (z := twoLevel 3) (by simp [twoLevel])
  refine PatternPlan.isRowOf_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h loop_le_peak hseen ⟨by simp [twoLevel]; norm_num,
      by simp [twoLevel]; norm_num⟩
    _ _ keyCrosses_two.2.2.2.1 (fun x hx hn => (keyAvoids_two x hx).2.2.2.1 hn)
    (forall_neighbours (n := 4)
      (r := threeFourPlan.IsLeftOn isTurning_threeFourPlan {twoLevel 3}) (T := twoRow3)
      fun b => ?_)
  fin_cases b
  · exact h₁
  · exact h₂
  · exact h₅
  · exact isLeftOn_loop_four.2

include hseen in
/-- **The top row.** -/
theorem isRowOf_two4 : h.drawing.IsRowOf (columnLevel (twoLevel 4))
    (twoBranch hrun h twoRow4 isBranchKey_twoRow.2.2.2.2) := by
  refine PatternPlan.isRowOf_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h loop_le_peak hseen
      ⟨by simp [twoLevel]; norm_num, by simp [twoLevel]⟩
    _ _ keyCrosses_two.2.2.2.2 (fun x hx hn => (keyAvoids_two x hx).2.2.2.2 hn)
    (forall_neighbours (n := 2)
      (r := threeFourPlan.IsLeftOn isTurning_threeFourPlan {twoLevel 4}) (T := twoRow4)
      fun b => ?_)
  fin_cases b <;> refine isLeftOn_verticals ?_ ?_ ?_ <;>
    rw [show twoLevel 4 = 15 / 4 from rfl] <;>
    (try rw [gapTime_eq_one (k := 2) (by simp [gapHigh]; norm_num), gapTime_eq_one (k := 3)
      (by simp [gapHigh]; norm_num)]) <;>
    simp [twoRow4, threeFourMiddle, threeFourSpot] <;> norm_num

include hrun h hseen

/-- **The inner levels of the side of two cells**, in the column. -/
def twoLevels : Finset ℝ :=
  {columnLevel (twoLevel 1), columnLevel (twoLevel 2), columnLevel (twoLevel 3)}

omit hrun h hseen in
theorem strictMono_twoLevel : StrictMono twoLevel :=
  Fin.strictMono_iff_lt_succ.2 fun a => by fin_cases a <;> simp [twoLevel] <;> norm_num

/-- **The five rows.** -/
def twoRows : Fin 5 → h.drawing.Row :=
  ![(isRowOf_two0 hrun h hseen).row, (isRowOf_two1 hrun h hseen).row,
    (isRowOf_two2 hrun h hseen).row, (isRowOf_two3 hrun h hseen).row,
    (isRowOf_two4 hrun h hseen).row]

theorem height_twoRows (n : Fin 5) :
    (twoRows hrun h hseen n).height = columnLevel (twoLevel n) := by
  fin_cases n <;> rfl

theorem isRowChain_two : h.drawing.IsRowChain ↑twoLevels (twoRows hrun h hseen) where
  bottom := (height_twoRows hrun h hseen 0).trans PatternPlan.columnLevel_floor
  top := (height_twoRows hrun h hseen (Fin.last 4)).trans PatternPlan.columnLevel_roof
  levels n h₀ h₁ := by
    rw [height_twoRows]
    fin_cases n <;> first
      | exact absurd rfl h₀
      | exact absurd rfl h₁
      | simp [twoLevels]
  strictMono := fun a b hab => by
    simp only [height_twoRows]
    exact strictMono_columnLevel (strictMono_twoLevel hab)
  subset := by
    intro w hw
    obtain ⟨n, h₀, h₁, rfl⟩ : ∃ n : Fin 5, 0 < n ∧ n < Fin.last 4 ∧
        w = columnLevel (twoLevel n) := by
      simp [twoLevels] at hw
      rcases hw with rfl | rfl | rfl
      exacts [⟨1, by decide, by decide, rfl⟩, ⟨2, by decide, by decide, rfl⟩,
        ⟨3, by decide, by decide, rfl⟩]
    exact ⟨PatternPlan.columnLevel_floor.symm.trans_lt
        (strictMono_columnLevel (strictMono_twoLevel h₀)),
      (strictMono_columnLevel (strictMono_twoLevel h₁)).trans_eq PatternPlan.columnLevel_roof⟩

omit hrun h hseen in
/-- The coupons of the side of two cells away from two heights. -/
theorem bands_two {z z' : ℝ}
    (h₃ : 1 + 1 / 200000 < z ∨ z' < 1 - 1 / 200000)
    (h₄ : 3 + 9 / 200000 < z ∨ z' < 3 - 9 / 200000)
    (t : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      false).card) :
    middleLevel (threeFourPlan.places.symm (missed {3, 4} false t)) +
        |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} false t))| / 1000 < z ∨
      z' < middleLevel (threeFourPlan.places.symm (missed {3, 4} false t)) -
        |threeFourPlan.couponRate (threeFourPlan.places.symm (missed {3, 4} false t))| / 1000 := by
  have hmem := missed_mem ({3, 4} : Finset (Fin 5)) false t
  rw [middleLevel_threeFourPlan, abs_rate_threeFour]
  revert hmem
  generalize missed ({3, 4} : Finset (Fin 5)) false t = l
  intro hmem
  fin_cases l <;> revert hmem <;> simp [sideSet, threeFourMiddle] <;> norm_num at h₃ h₄ ⊢ <;>
    assumption

omit h hseen in
/-- **The turns of cell `4`.** -/
theorem turn_two (c : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system
      true false).card × Fin 4)
    (hn : threeFourPlan.IsTurned (missed {3, 4} false c.1) c.2) :
    ∃ p ∈ Icc (17 / 5000 : ℝ) (1 / 160),
      (c = PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 0 ∧
        threeFourPlan.legZ (missed {3, 4} false c.1) c.2
          (threeFourPlan.turnTime (missed {3, 4} false c.1) c.2) = 3 + p) ∨
      (c = PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 1 ∧
        threeFourPlan.legZ (missed {3, 4} false c.1) c.2
          (threeFourPlan.turnTime (missed {3, 4} false c.1) c.2) = 3 - p) := by
  obtain ⟨t, j⟩ := c
  have hmem := missed_mem ({3, 4} : Finset (Fin 5)) false t
  have hz := legZ_turn_threeFour hmem hn hrun
  have hp := peak_threeFourPlan hn
  have hb := (isTurned_threeFourPlan _ _).1 hn
  have key : ∀ l ∈ sideSet ({3, 4} : Finset (Fin 5)) false, ∀ j,
      threeFourBend l j = true → l = 4 ∧ (j = 0 ∨ j = 1) := by decide
  have h4 : missed ({3, 4} : Finset (Fin 5)) false t = 4 ∧ (j = 0 ∨ j = 1) := key _ hmem j hb
  obtain ⟨hl, hj⟩ := h4
  have ht : ∀ j', ((t, j') : Fin _ × Fin 4) =
      PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) j' := fun j' =>
    Prod.ext ((missed {3, 4} false).injective (hl.trans
      (PatternPlan.missed_legAt threeFour_places_mem true _ j').symm)) rfl
  simp only [hl] at hz hp ⊢
  refine ⟨_, hp, ?_⟩
  rcases hj with rfl | rfl
  · exact Or.inl ⟨ht 0, by simpa [threeFourMiddle, threeFourUp, threeFourLoop, outward] using hz⟩
  · exact Or.inr ⟨ht 1, by
      simp [threeFourMiddle, threeFourUp, outward] at hz
      rw [hz]
      ring⟩

/-- **The drawing of the side of two cells is levelled, with no window.** -/
theorem isLevelled_two : h.drawing.IsLevelled ∅ ↑twoLevels := by
  refine Diagram.isLevelled_of_rows h.isFrontPicture_drawing h.isFramedToViewer_drawing
    (fun r r' s hs s' hs' e hne => ?_) (isRowChain_two hrun h hseen).subset
    (fun z _ w hw => by simp at hw) (fun z hz => ?_) fun t q hq hmem => ?_
  · refine PatternPlan.exists_window_of_same_place_tilt threeFour_places_mem
      isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h hseen isOrdered_threeFourPlan
      (isApart_threeFourPlan false) (fun c c' hne z h₁ h₂ e => ?_)
      (fun c c' hcc hout hn u hu _ _ hoff => ?_) r r' s hs s' hs' e hne
    · exact absurd (gapTime_of_same_place_threeFour (missed_mem {3, 4} false c.1)
        (missed_mem {3, 4} false c'.1) hne h₁ h₂ e).1 Bool.false_ne_true
    · exfalso
      obtain ⟨t, j⟩ := c
      obtain ⟨t', j'⟩ := c'
      obtain rfl : t = t' := hcc
      have hmem := missed_mem ({3, 4} : Finset (Fin 5)) false t
      have hb := (isTurned_threeFourPlan _ _).1 hn
      have key : ∀ l ∈ sideSet ({3, 4} : Finset (Fin 5)) false, ∀ j,
          threeFourBend l j = true → l = 4 := by decide
      have hl : missed ({3, 4} : Finset (Fin 5)) false t = 4 := key _ hmem j' hb
      have hup : (cellSign true false 4 == DualModel.isUpper j) ≠
          (cellSign true false 4 == DualModel.isUpper j') := by
        rw [← hl]
        exact hout
      simp only [hl] at hb hoff
      rw [faceOffset_threeFourPlan] at hoff
      obtain ⟨o₀, o₁⟩ := offset_mem_four j hu.1
      rw [hoff] at o₀ o₁
      revert o₀ o₁
      fin_cases j <;> fin_cases j' <;> first
        | exact absurd hb (by decide)
        | exact absurd rfl hup
        | (simp [threeFourOffset]; done)
        | (simp [threeFourOffset]; norm_num)
  · simp [twoLevels] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨_, _, isRowOf_two1 hrun h hseen⟩, ⟨_, _, isRowOf_two2 hrun h hseen⟩,
      ⟨_, _, isRowOf_two3 hrun h hseen⟩]
  · obtain ⟨n, e, hn⟩ : ∃ n : Fin 5, (h.drawing.plaque t q).2.2 = columnLevel (twoLevel n) ∧
        (n = 1 ∨ n = 2 ∨ n = 3) := by
      simp [twoLevels] at hmem
      rcases hmem with e | e | e
      exacts [⟨1, e, by decide⟩, ⟨2, e, by decide⟩, ⟨3, e, by decide⟩]
    refine PatternPlan.plaque_notMem_tilt threeFour_places_mem isCoreTilt_threeFourPlan
      isSteep_threeFourPlan h t (bands_two ?_ ?_ t) hq ⟨e.ge, e.le⟩ <;>
      rcases hn with rfl | rfl | rfl <;> simp [twoLevel] <;> norm_num

/-! ### The words -/

variable {col : Fin 5 → Fin 4 → C} (hcol : ∀ c, d.obj c = col (missed {3, 4} false c.1) c.2)
include hcol

/-- The word at the bottom. -/
theorem word_two0 : (isRowOf_two0 hrun h hseen).row.word =
    [(col 3 2, true), (col 3 0, true), (col 4 0, false)] := by
  refine (PatternPlan.row_word_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (hT := isBranchKey_twoRow.1)
      (isRowOf_two0 hrun h hseen) hcol).trans ?_
  simp [twoRow0]

/-- The word above the coupon of cell `3`. -/
theorem word_two1 : (isRowOf_two1 hrun h hseen).row.word =
    [(col 3 1, true), (col 3 3, true), (col 4 0, false)] := by
  refine (PatternPlan.row_word_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (hT := isBranchKey_twoRow.2.1)
      (isRowOf_two1 hrun h hseen) hcol).trans ?_
  simp [twoRow1]

/-- The word below the coupon of cell `4`. -/
theorem word_two2 : (isRowOf_two2 hrun h hseen).row.word =
    [(col 3 1, true), (col 4 1, false), (col 4 1, true), (col 4 3, true),
      (col 4 0, false)] := by
  refine (PatternPlan.row_word_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (hT := isBranchKey_twoRow.2.2.1)
      (isRowOf_two2 hrun h hseen) hcol).trans ?_
  simp [twoRow2]

/-- The word above that coupon. -/
theorem word_two3 : (isRowOf_two3 hrun h hseen).row.word =
    [(col 3 1, true), (col 4 1, false), (col 4 2, true), (col 4 0, true),
      (col 4 0, false)] := by
  refine (PatternPlan.row_word_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (hT := isBranchKey_twoRow.2.2.2.1)
      (isRowOf_two3 hrun h hseen) hcol).trans ?_
  simp [twoRow3]

/-- The word at the top. -/
theorem word_two4 : (isRowOf_two4 hrun h hseen).row.word =
    [(col 3 1, true), (col 4 1, false), (col 4 2, true)] := by
  refine (PatternPlan.row_word_keys threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h (hT := isBranchKey_twoRow.2.2.2.2)
      (isRowOf_two4 hrun h hseen) hcol).trans ?_
  simp [twoRow4]

omit hrun h hseen [RightRigidCategory C] in
/-- The colours at the ports of a coupon. -/
theorem obj_port_two {l : Fin 5} (hl : l ∈ sideSet ({3, 4} : Finset (Fin 5)) false) (top : Bool)
    (x : Fin 2) :
    d.obj (slot hl, ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
        false).port (slot hl) top x) =
      col l (if cellSign true false l == top then ![1, 3] x else ![2, 0] x) := by
  rw [hcol]
  show col (missed {3, 4} false (slot hl))
    (if (cellSign true false (missed {3, 4} false (slot hl)) == top) = true then _ else _) = _
  rw [missed_slot]

/-! ### The slabs -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ}

/-- **The slab of the coupon of cell `3`.** -/
theorem hasSlabValue_two1 {g : col 3 2 ⊗ col 3 0 ⟶ col 3 1 ⊗ col 3 3}
    (hg : Arrow.mk g =
      Arrow.mk (d.coupon (slot (show (3 : Fin 5) ∈ sideSet {3, 4} false by decide)))) :
    Diagram.HasSlabValue hθ h.drawing ∅ ↑twoLevels
    (isRowOf_two0 hrun h hseen).row (isRowOf_two1 hrun h hseen).row
    ((castIso signedObj (word_two0 hrun h hseen hcol)).hom ≫
      couponSlab [] [(col 3 2, true), (col 3 0, true)] [(col 3 1, true), (col 3 3, true)]
        [(col 4 0, false)] g ≫
        (castIso signedObj (word_two1 hrun h hseen hcol)).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt threeFour_places_mem
    isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h (isApart_threeFourPlan false)
    (strictMono_twoLevel (show (0 : Fin 5) < 1 by decide))
    (isRowOf_two0 hrun h hseen) (isRowOf_two1 hrun h hseen) (fun w hw => by simp at hw)
    (slot (show (3 : Fin 5) ∈ sideSet {3, 4} false by decide))
    (by
      rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
      simp [twoLevel, threeFourMiddle]; norm_num)
    (by
      rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
      simp [twoLevel, threeFourMiddle]; norm_num)
    (fun t ht => by
      have hmem := missed_mem ({3, 4} : Finset (Fin 5)) false t
      have hne : missed ({3, 4} : Finset (Fin 5)) false t ≠ 3 := fun e =>
        ht ((missed {3, 4} false).injective (e.trans (missed_slot _).symm))
      rw [middleLevel_threeFourPlan, abs_rate_threeFour]
      revert hmem hne
      generalize missed ({3, 4} : Finset (Fin 5)) false t = l
      intro hmem hne
      fin_cases l <;> revert hmem hne <;> simp [sideSet, threeFourMiddle, twoLevel]
      all_goals norm_num)
    (fun c hn ⟨z₀, z₁⟩ => by
      obtain ⟨p, ⟨p₀, p₁⟩, ⟨-, e⟩ | ⟨-, e⟩⟩ := turn_two hrun c hn <;>
        simp [e, twoLevel] at z₀ z₁ <;> linarith)
    g hg
    ((obj_port_two hcol _ false 0).trans rfl) ((obj_port_two hcol _ false 1).trans rfl)
    ((obj_port_two hcol _ true 0).trans rfl) ((obj_port_two hcol _ true 1).trans rfl)
    (Lc := []) (Rc := [(col 4 0, false)])
    (word_two0 hrun h hseen hcol) (word_two1 hrun h hseen hcol)
    fun a ha => by
      rcases ha with ha | ha
      · obtain rfl : a = 0 := Fin.ext ha
        exact ⟨0, congrArg Sum.inl (Prod.ext rfl (by
          show (2 : Fin 4) = if (cellSign true false (missed {3, 4} false (slot _)) == false) = true
            then _ else _
          rw [missed_slot]; rfl))⟩
      · obtain rfl : a = 1 := Fin.ext ha
        exact ⟨1, congrArg Sum.inl (Prod.ext rfl (by
          show (0 : Fin 4) = if (cellSign true false (missed {3, 4} false (slot _)) == false) = true
            then _ else _
          rw [missed_slot]; rfl))⟩

/-- **The slab of the turn down of `B`.** -/
theorem hasSlabValue_two2 (hzz : col 3 3 = col 4 3) : Diagram.HasSlabValue hθ h.drawing ∅
    ↑twoLevels (isRowOf_two1 hrun h hseen).row (isRowOf_two2 hrun h hseen).row
    ((castIso signedObj ((word_two1 hrun h hseen hcol).trans
        (congrArg (fun V => [(col 3 1, true), (V, true), (col 4 0, false)]) hzz))).hom ≫
      cupSlab θ [(col 3 1, true)] (col 4 1) false [(col 4 3, true), (col 4 0, false)] ≫
        (castIso signedObj (word_two2 hrun h hseen hcol)).inv) :=
  PatternPlan.hasSlabValue_cup_tilt threeFour_places_mem
    isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h (isApart_threeFourPlan false)
    (strictMono_twoLevel (show (1 : Fin 5) < 2 by decide))
    (isRowOf_two1 hrun h hseen) (isRowOf_two2 hrun h hseen) (fun w hw => by simp at hw)
    (bands_two (by simp [twoLevel]; norm_num) (by simp [twoLevel]; norm_num))
    (c := PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 1)
    (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
    (by
      obtain ⟨p, ⟨p₀, p₁⟩, ⟨e', -⟩ | ⟨-, e⟩⟩ := turn_two hrun
        (PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 1)
        (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
      · exact absurd (congrArg Prod.snd e') (by decide)
      · rw [e]
        simp [twoLevel]
        constructor <;> linarith)
    (fun c hne hn ⟨z₀, z₁⟩ => by
      obtain ⟨p, ⟨p₀, p₁⟩, ⟨-, e⟩ | ⟨e', -⟩⟩ := turn_two hrun c hn
      · simp [e, twoLevel] at z₀ z₁
        linarith
      · exact hne e')
    (Lc := [(col 3 1, true)]) (Rc := [(col 4 3, true), (col 4 0, false)])
    (col 4 1) false _ (word_two2 hrun h hseen hcol)
    fun a b ha hb => by
      obtain rfl : a = 1 := Fin.ext ha
      obtain rfl : b = 2 := Fin.ext hb
      exact Or.inr ⟨rfl, rfl⟩

/-- **The slab of the coupon of cell `4`.** -/
theorem hasSlabValue_two3 {g : col 4 1 ⊗ col 4 3 ⟶ col 4 2 ⊗ col 4 0}
    (hg : Arrow.mk g =
      Arrow.mk (d.coupon (slot (show (4 : Fin 5) ∈ sideSet {3, 4} false by decide)))) :
    Diagram.HasSlabValue hθ h.drawing ∅ ↑twoLevels
    (isRowOf_two2 hrun h hseen).row (isRowOf_two3 hrun h hseen).row
    ((castIso signedObj (word_two2 hrun h hseen hcol)).hom ≫
      couponSlab [(col 3 1, true), (col 4 1, false)] [(col 4 1, true), (col 4 3, true)]
        [(col 4 2, true), (col 4 0, true)] [(col 4 0, false)] g ≫
        (castIso signedObj (word_two3 hrun h hseen hcol)).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt threeFour_places_mem
    isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h (isApart_threeFourPlan false)
    (strictMono_twoLevel (show (2 : Fin 5) < 3 by decide))
    (isRowOf_two2 hrun h hseen) (isRowOf_two3 hrun h hseen) (fun w hw => by simp at hw)
    (slot (show (4 : Fin 5) ∈ sideSet {3, 4} false by decide))
    (by
      rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
      simp [twoLevel, threeFourMiddle]; norm_num)
    (by
      rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
      simp [twoLevel, threeFourMiddle]; norm_num)
    (fun t ht => by
      have hmem := missed_mem ({3, 4} : Finset (Fin 5)) false t
      have hne : missed ({3, 4} : Finset (Fin 5)) false t ≠ 4 := fun e =>
        ht ((missed {3, 4} false).injective (e.trans (missed_slot _).symm))
      rw [middleLevel_threeFourPlan, abs_rate_threeFour]
      revert hmem hne
      generalize missed ({3, 4} : Finset (Fin 5)) false t = l
      intro hmem hne
      fin_cases l <;> revert hmem hne <;> simp [sideSet, threeFourMiddle, twoLevel]
      all_goals norm_num)
    (fun c hn ⟨z₀, z₁⟩ => by
      obtain ⟨p, ⟨p₀, p₁⟩, ⟨-, e⟩ | ⟨-, e⟩⟩ := turn_two hrun c hn <;>
        simp [e, twoLevel] at z₀ z₁ <;> linarith)
    g hg
    ((obj_port_two hcol _ false 0).trans rfl) ((obj_port_two hcol _ false 1).trans rfl)
    ((obj_port_two hcol _ true 0).trans rfl) ((obj_port_two hcol _ true 1).trans rfl)
    (Lc := [(col 3 1, true), (col 4 1, false)]) (Rc := [(col 4 0, false)])
    (word_two2 hrun h hseen hcol) (word_two3 hrun h hseen hcol)
    fun a ha => by
      rcases ha with ha | ha
      · obtain rfl : a = 2 := Fin.ext ha
        exact ⟨0, congrArg Sum.inl (Prod.ext rfl (by
          show (1 : Fin 4) = if (cellSign true false (missed {3, 4} false (slot _)) == false) = true
            then _ else _
          rw [missed_slot]; rfl))⟩
      · obtain rfl : a = 3 := Fin.ext ha
        exact ⟨1, congrArg Sum.inl (Prod.ext rfl (by
          show (3 : Fin 4) = if (cellSign true false (missed {3, 4} false (slot _)) == false) = true
            then _ else _
          rw [missed_slot]; rfl))⟩

/-- **The slab of the turn up of `Q`.** -/
theorem hasSlabValue_two4 : Diagram.HasSlabValue hθ h.drawing ∅ ↑twoLevels
    (isRowOf_two3 hrun h hseen).row (isRowOf_two4 hrun h hseen).row
    ((castIso signedObj (word_two3 hrun h hseen hcol)).hom ≫
      capSlab θ [(col 3 1, true), (col 4 1, false), (col 4 2, true)] (col 4 0) false [] ≫
        (castIso signedObj (word_two4 hrun h hseen hcol)).inv) :=
  PatternPlan.hasSlabValue_cap_tilt threeFour_places_mem
    isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h (isApart_threeFourPlan false)
    (strictMono_twoLevel (show (3 : Fin 5) < 4 by decide))
    (isRowOf_two3 hrun h hseen) (isRowOf_two4 hrun h hseen) (fun w hw => by simp at hw)
    (bands_two (by simp [twoLevel]; norm_num) (by simp [twoLevel]; norm_num))
    (c := PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 0)
    (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
    (by
      obtain ⟨p, ⟨p₀, p₁⟩, ⟨-, e⟩ | ⟨e', -⟩⟩ := turn_two hrun
        (PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 0)
        (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
      · rw [e]
        simp [twoLevel]
        constructor <;> linarith
      · exact absurd (congrArg Prod.snd e') (by decide))
    (fun c hne hn ⟨z₀, z₁⟩ => by
      obtain ⟨p, ⟨p₀, p₁⟩, ⟨e', -⟩ | ⟨-, e⟩⟩ := turn_two hrun c hn
      · exact hne e'
      · simp [e, twoLevel] at z₀ z₁
        linarith)
    (Lc := [(col 3 1, true), (col 4 1, false), (col 4 2, true)]) (Rc := [])
    (col 4 0) false (word_two3 hrun h hseen hcol) (word_two4 hrun h hseen hcol)
    fun a b ha hb => by
      obtain rfl : a = 3 := Fin.ext ha
      obtain rfl : b = 4 := Fin.ext hb
      exact Or.inl ⟨rfl, rfl⟩

end DefectTQFT.MoveBall

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Chains
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnBranches
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneThree

/-!
# The drawing of the two cells of `{0, 1}`

On the side of two cells the legs to the faces `124` and `123` turn at the lower coupon and
nothing crosses.  Five heights cut the drawing into a cup, a coupon, a cap and a coupon.  The
facts about turns, bands, joins and ports that the slabs need are stated apart, as the drawing
upside down needs them too.

## Main definitions

* `DefectTQFT.MoveBall.zeroOnePairHeight`, `DefectTQFT.MoveBall.zeroOnePairRow`: the heights and
  the names of their branches.

## Main results

* `DefectTQFT.MoveBall.isRowOf_zeroOnePair`, `DefectTQFT.MoveBall.word_zeroOnePair`: the rows and
  their words.
* `DefectTQFT.MoveBall.isLevelled_zeroOnePair`, `DefectTQFT.MoveBall.isRowChain_zeroOnePair`:
  no double points, and the chain of the rows.
* `DefectTQFT.MoveBall.hasSlabValue_zeroOnePair_cup`,
  `DefectTQFT.MoveBall.hasSlabValue_zeroOnePair_lower`,
  `DefectTQFT.MoveBall.hasSlabValue_zeroOnePair_cap`,
  `DefectTQFT.MoveBall.hasSlabValue_zeroOnePair_upper`: the four slabs.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (IsLeftOn legAt missed_legAt)

/-- The dual system of the two cells of `{0, 1}`. -/
abbrev zeroOnePairSystem :=
  (squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true false

/-- The five heights. -/
def zeroOnePairHeight : Fin 5 → ℝ :=
  ![1 / 4, 999 / 1000, 1001 / 1000, 29 / 10, 15 / 4]

/-- The names of the branches through the rows, from left to right. -/
def zeroOnePairRow : Fin 5 → List (Fin 5 × Fin 4 × Bool) :=
  ![[(1, 2, true), (0, 2, false), (0, 1, true)],
    [(1, 2, true), (0, 2, false), (0, 1, true), (0, 3, true), (0, 3, false)],
    [(1, 2, true), (0, 2, false), (0, 2, true), (0, 0, true), (0, 3, false)],
    [(1, 2, true), (1, 0, true), (0, 3, false)],
    [(1, 1, true), (1, 3, true), (0, 3, false)]]

theorem zeroOnePairRow_isBranchKey (r : Fin 5) (a : Fin (zeroOnePairRow r).length) :
    zeroOnePlan.IsBranchKey {0, 1} false ((zeroOnePairRow r).get a) := by
  rw [isBranchKey_zeroOnePlan]
  have key : ∀ r, ∀ x ∈ zeroOnePairRow r, x.1 ∈ sideSet ({0, 1} : Finset (Fin 5)) false ∧
      (x.2.2 = false → zeroOneTurned x.1 x.2.1 = true) := by decide
  exact key r _ (List.get_mem _ a)

theorem zeroOnePair_cell : ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) false, k = 0 ∨ k = 1 := by
  decide

/-- **The order in the band of the lower coupon.** -/
theorem isLeftOn_zeroOnePairBand {I : Set ℝ} (hI : I ⊆ Icc (1 - 1 / 1000) (1 + 1 / 1000)) :
    IsLeftOn isTurning_zeroOnePlan I (1, 2, true) (0, 2, false) ∧
    IsLeftOn isTurning_zeroOnePlan I (0, 2, false) (0, 1, true) ∧
    IsLeftOn isTurning_zeroOnePlan I (0, 1, true) (0, 3, true) ∧
    IsLeftOn isTurning_zeroOnePlan I (0, 3, true) (0, 3, false) ∧
    IsLeftOn isTurning_zeroOnePlan I (0, 2, false) (0, 2, true) ∧
    IsLeftOn isTurning_zeroOnePlan I (0, 2, true) (0, 0, true) ∧
    IsLeftOn isTurning_zeroOnePlan I (0, 0, true) (0, 3, false) := by
  have hc := isCoreTilt_zeroOnePlan
  have hs := isSteep_zeroOnePlan
  have hord := isOrdered_zeroOnePlan
  have hM := abs_faceOffset_zeroOnePlan 0
  have hn₂ : zeroOnePlan.IsTurned 0 2 := (isTurned_zeroOnePlan 0 2).2 rfl
  have hn₃ : zeroOnePlan.IsTurned 0 3 := (isTurned_zeroOnePlan 0 3).2 rfl
  have hb : ∀ z ∈ I, |z - middleLevel (zeroOnePlan.places.symm 0)| ≤ 1 / 25 := fun z hz => by
    rw [middleLevel_zeroOnePlan, abs_le]
    simp [zeroOneMiddle]
    constructor <;> linarith [(hI hz).1, (hI hz).2]
  have he : ∀ j, ∀ z ∈ I, -(1 / 500) ≤ zeroOnePlan.keyHeight (0, j, false) z := fun j z hz => by
    fin_cases j <;> simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, outward] <;>
      linarith [(hI hz).1, (hI hz).2]
  refine ⟨?_, ?_, (PatternPlan.isLeftOn_pair hc hs hord (k := 0) (j := 3) true true hb).1 rfl,
    ?_, ?_, (PatternPlan.isLeftOn_pair hc hs hord (k := 0) (j := 0) true true hb).1 rfl, ?_⟩
  · refine IsLeftOn.of_vertical_left hc hs.slow hb (fun z hz => ?_) fun u hu _ =>
      lt_of_lt_of_le ?_ (PatternPlan.legOffset_mem_face hc hs.slow hM hu.1).1
    · rw [middleLevel_zeroOnePlan, lt_abs]
      right
      simp [zeroOneMiddle]
      linarith [(hI hz).2]
    · rw [faceSpot_zeroOnePlan, faceOffset_zeroOnePlan, place_zero_eq, lt_min_iff]
      simp [zeroOnePlan, zeroOneSpot, zeroOneOffset, zeroOneReach, quadMiddle, planForm]
      norm_num
  · refine IsLeftOn.of_lt_le rfl hb (T := -1) (fun u hu hz => ?_) fun u hu _ =>
      le_trans ?_ (PatternPlan.legOffset_mem_face hc hs.slow hM hu.1).1
    · rw [PatternPlan.offset_second hc hs hn₂ hu (he 2 _ hz), faceOffset_zeroOnePlan]
      simp [zeroOneOffset]
    · rw [faceOffset_zeroOnePlan, le_min_iff]
      simp [zeroOneOffset, zeroOneReach]
      norm_num
  · refine (PatternPlan.isLeftOn_self hc hs hord hn₃ (le_peak_zeroOnePlan 0 3 hn₃)
      fun z hz => ⟨hb z hz, ?_⟩).1 rfl
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, zeroOnePeak, outward]
    linarith [(hI hz).1]
  · refine (PatternPlan.isLeftOn_self hc hs hord hn₂ (le_peak_zeroOnePlan 0 2 hn₂)
      fun z hz => ⟨hb z hz, ?_⟩).2 rfl
    simp [keyHeight_zeroOnePlan, zeroOneUp, zeroOneMiddle, zeroOnePeak, outward]
    linarith [(hI hz).2]
  · refine IsLeftOn.of_le_lt rfl hb (T := 1)
      (fun u hu _ => (PatternPlan.legOffset_mem_face hc hs.slow hM hu.1).2.trans ?_)
      fun u hu hz => ?_
    · rw [faceOffset_zeroOnePlan]
      simp [zeroOneOffset, zeroOneReach]
      norm_num
    · rw [PatternPlan.offset_second hc hs hn₃ hu (he 3 _ hz), faceOffset_zeroOnePlan]
      simp [zeroOneOffset]

/-- **The neighbours in the rows are in their order.** -/
theorem isChain_zeroOnePairRow (r : Fin 5) :
    (zeroOnePairRow r).IsChain (IsLeftOn isTurning_zeroOnePlan {zeroOnePairHeight r}) := by
  have hband := isLeftOn_zeroOnePairBand (I := {zeroOnePairHeight r})
  simp only [singleton_subset_iff, mem_Icc] at hband
  fin_cases r <;> simp only [zeroOnePairRow, zeroOnePairHeight, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.isChain_cons_cons, List.isChain_singleton, and_true] at *
  on_goal 2 =>
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hband (by norm_num)
    exact ⟨h₁, h₂, h₃, h₄⟩
  on_goal 2 =>
    obtain ⟨h₁, -, -, -, h₅, h₆, h₇⟩ := hband (by norm_num)
    exact ⟨h₁, h₅, h₆, h₇⟩
  all_goals
    refine ⟨isLeftOn_zeroOne_vertical ?_ ?_ ?_, isLeftOn_zeroOne_vertical ?_ ?_ ?_⟩ <;>
      simp [zeroOneMiddle, zeroOneSpot, lt_abs] <;> norm_num

/-! ### The drawing -/

/-- The branches of a row. -/
abbrev zeroOnePairBranches (r : Fin 5) (a : Fin (zeroOnePairRow r).length) :
    PatternPlan.TiltIndex zeroOne_places_mem true false :=
  PatternPlan.branchAt zeroOne_places_mem true (zeroOnePairRow_isBranchKey r a)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : zeroOnePairSystem.DualData C} {X Y : Boundary C}
  (h : zeroOnePairSystem.IsDrawnBy
    ((PatternPlan.bands isTurning_zeroOnePlan).shape.turnedRead zeroOneTurns)
    (zeroOnePlan.cuts {0, 1} zeroOneSpots false) d X Y)

set_option maxHeartbeats 1000000 in
/-- **The rows over the two cells.** -/
theorem isRowOf_zeroOnePair (r : Fin 5) :
    h.drawing.IsRowOf (columnLevel (zeroOnePairHeight r))
      (PatternPlan.tiltBranch zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan
        (PatternPlan.isRunning_cuts zeroOne_places_mem isDrawable_zeroOnePlan) h ∘
        zeroOnePairBranches r) := by
  refine PatternPlan.isRowOf_keys zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan _ h
    (p := fun k _ => zeroOnePeak k) (fun k _ j hn => le_peak_zeroOnePlan k j hn)
    (PatternPlan.seen_cuts zeroOne_places_mem isDrawable_zeroOnePlan)
    (by fin_cases r <;> simp [zeroOnePairHeight] <;> norm_num)
    (fun a => (zeroOnePairRow r).get a) (zeroOnePairRow_isBranchKey r) (fun a => ?_)
    (fun x hx hout => ?_)
    (fun a a' e => List.isChain_iff_getElem.1 (isChain_zeroOnePairRow r) a.1
      (by omega) |> fun h' => by simpa [e] using h')
  · refine keyCrosses_zeroOnePlan (zeroOnePairRow_isBranchKey r a).1 ?_
    fin_cases r <;> fin_cases a <;>
      simp [zeroOnePairRow, zeroOnePairHeight, zeroOneTurned, zeroOneUp, zeroOneMiddle,
        zeroOneRate, zeroOnePeak, zeroOneEnd, outward, sideSet, Fin.succAbove] <;> norm_num
  · refine keyAvoids_zeroOnePlan hx.1 ?_
    have hlist : x ∉ zeroOnePairRow r := fun hm => hout (List.get_of_mem hm)
    obtain ⟨k, j, b⟩ := x
    have hk : k ∈ sideSet ({0, 1} : Finset (Fin 5)) false := hx.1
    have hv : b = false → zeroOneTurned k j = true := (isBranchKey_zeroOnePlan.1 hx).2
    clear hx hout
    obtain rfl | rfl := zeroOnePair_cell k hk <;> fin_cases j <;> cases b <;> first
      | exact absurd (hv rfl) (by decide)
      | (fin_cases r <;> first
          | exact absurd (by decide) hlist
          | (simp [zeroOnePairHeight, zeroOneTurned, zeroOneUp, zeroOneMiddle, zeroOneRate,
              zeroOnePeak, zeroOneEnd, outward]; norm_num))

/-- The levels of the inner rows. -/
def zeroOnePairLevels : Finset ℝ :=
  {columnLevel (999 / 1000), columnLevel (1001 / 1000), columnLevel (29 / 10)}

theorem exists_of_mem_zeroOnePairLevels {l : ℝ} (hl : l ∈ zeroOnePairLevels) :
    ∃ i : Fin 5, i ≠ 0 ∧ i ≠ 4 ∧ l = columnLevel (zeroOnePairHeight i) := by
  simp only [zeroOnePairLevels, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨1, by decide, by decide, rfl⟩
  · exact ⟨2, by decide, by decide, rfl⟩
  · exact ⟨3, by decide, by decide, rfl⟩

theorem zeroOnePairLevels_subset : ↑zeroOnePairLevels ⊆ Ioo (0 : ℝ) 1 := by
  intro l hl
  obtain ⟨i, h0, h4, rfl⟩ := exists_of_mem_zeroOnePairLevels hl
  refine ⟨PatternPlan.columnLevel_floor.symm.trans_lt (PatternPlan.strictMono_columnLevel ?_),
    (PatternPlan.strictMono_columnLevel ?_).trans_eq PatternPlan.columnLevel_roof⟩ <;>
    fin_cases i <;> simp [zeroOnePairHeight] at h0 h4 ⊢ <;> norm_num

/-- **The chain of the rows.** -/
theorem isRowChain_zeroOnePair :
    h.drawing.IsRowChain ↑zeroOnePairLevels fun r => (isRowOf_zeroOnePair h r).row where
  bottom := PatternPlan.columnLevel_floor
  top := PatternPlan.columnLevel_roof
  levels i h0 h4 := by
    show columnLevel (zeroOnePairHeight i) ∈ _
    fin_cases i <;> simp [zeroOnePairHeight, zeroOnePairLevels] at h0 h4 ⊢
  strictMono := Fin.strictMono_iff_lt_succ.2 fun i => PatternPlan.strictMono_columnLevel (by
    fin_cases i <;> simp [zeroOnePairHeight] <;> norm_num)
  subset := zeroOnePairLevels_subset

include h in
/-- **Nothing crosses.** -/
theorem double_zeroOnePair (r r' : Fin h.drawing.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (s' : ℝ) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (he : (h.drawing.strand r s).2 = (h.drawing.strand r' s').2) (hne : (r, s) ≠ (r', s')) :
    ∃ w ∈ (∅ : Finset (ℝ × ℝ)), (h.drawing.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  refine PatternPlan.exists_window_of_same_place_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan (PatternPlan.isRunning_cuts zeroOne_places_mem isDrawable_zeroOnePlan) h
    (PatternPlan.seen_cuts zeroOne_places_mem isDrawable_zeroOnePlan) isOrdered_zeroOnePlan
    (isApart_zeroOnePlan false)
    (fun c c' hspot z h₁ h₂ hz => absurd (gapTime_of_same_place_zeroOne
      (missed_mem {0, 1} false c.1) (missed_mem {0, 1} false c'.1) hspot h₁ h₂ hz).1
      Bool.false_ne_true)
    (fun c c' hcc hout hn u hu _ _ hoff => False.elim ?_) r r' s hs s' hs' he hne
  obtain ⟨t, j⟩ := c
  obtain ⟨t', j'⟩ := c'
  obtain rfl : t = t' := hcc
  obtain ⟨hk, hj'⟩ : missed {0, 1} false t = 0 ∧ (j' = 2 ∨ j' = 3) := by
    have := (isTurned_zeroOnePlan _ _).1 hn
    obtain e | e := zeroOnePair_cell _ (missed_mem {0, 1} false t) <;> rw [e] at this ⊢ <;>
      revert this <;> fin_cases j' <;> simp [zeroOneTurned]
  have ho := PatternPlan.legOffset_mem_face (k := 0) (j := j) isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan.slow (abs_faceOffset_zeroOnePlan 0) hu.1
  simp only [TetraSystem.outgoing, FiveCells.system, hk] at hout hoff ho
  rw [hoff] at ho
  simp only [faceOffset_zeroOnePlan] at ho
  obtain ⟨h₀, h₁⟩ := ho
  rcases hj' with rfl | rfl <;> fin_cases j <;> first
    | exact hout rfl
    | (revert h₀ h₁; simp [zeroOneOffset, zeroOneReach]; norm_num)

include h in
/-- **The drawing has its levels and no window.** -/
theorem isLevelled_zeroOnePair : h.drawing.IsLevelled ∅ ↑zeroOnePairLevels := by
  refine Diagram.isLevelled_of_rows h.isFrontPicture_drawing h.isFramedToViewer_drawing
    (double_zeroOnePair h) zeroOnePairLevels_subset
    (fun _ _ w hw => absurd hw (Finset.notMem_empty w)) (fun l hl => ?_) fun t q hq hmem => ?_
  · obtain ⟨i, -, -, rfl⟩ := exists_of_mem_zeroOnePairLevels hl
    exact ⟨_, _, isRowOf_zeroOnePair h i⟩
  · obtain ⟨i, h0, h4, hi⟩ := exists_of_mem_zeroOnePairLevels hmem
    refine PatternPlan.plaque_notMem_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
      isSteep_zeroOnePlan h t (z := zeroOnePairHeight i) (z' := zeroOnePairHeight i) ?_ hq
      ⟨hi.ge, hi.le⟩
    simp only [middleLevel_zeroOnePlan, abs_rate_zeroOne]
    obtain hk | hk := zeroOnePair_cell _ (missed_mem {0, 1} false t) <;> rw [hk] <;>
      fin_cases i <;> simp [zeroOnePairHeight, zeroOneMiddle] at h0 h4 ⊢ <;> norm_num

/-- **The words of the rows.** -/
theorem word_zeroOnePair {col : Fin 5 → Fin 4 → C}
    (hcol : ∀ c, d.obj c = col (missed {0, 1} false c.1) c.2) (r : Fin 5) :
    (isRowOf_zeroOnePair h r).row.word =
      (zeroOnePairRow r).map fun x => (col x.1 x.2.1, x.2.2) :=
  (PatternPlan.row_word_keys zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan _ h
    (isRowOf_zeroOnePair h r) hcol).trans
    (by conv_rhs => rw [← List.ofFn_get (zeroOnePairRow r), List.map_ofFn]
        rfl)

/-! ### Turns, bands, joins and ports -/

/-- The place of the lower coupon. -/
abbrev zeroOnePairLower : Fin zeroOnePairSystem.card :=
  (legAt zeroOne_places_mem true (show (0 : Fin 5) ∈ sideSet {0, 1} false by decide) 0).1

/-- The place of the upper coupon. -/
abbrev zeroOnePairUpper : Fin zeroOnePairSystem.card :=
  (legAt zeroOne_places_mem true (show (1 : Fin 5) ∈ sideSet {0, 1} false by decide) 0).1

theorem missed_zeroOnePairLower : missed {0, 1} false zeroOnePairLower = 0 :=
  missed_legAt zeroOne_places_mem true _ 0

theorem missed_zeroOnePairUpper : missed {0, 1} false zeroOnePairUpper = 1 :=
  missed_legAt zeroOne_places_mem true _ 0

theorem eq_zeroOnePairCoupon (t : Fin zeroOnePairSystem.card) :
    t = zeroOnePairLower ∨ t = zeroOnePairUpper :=
  (zeroOnePair_cell _ (missed_mem {0, 1} false t)).imp
    (fun e => (missed {0, 1} false).injective (e.trans missed_zeroOnePairLower.symm))
    fun e => (missed {0, 1} false).injective (e.trans missed_zeroOnePairUpper.symm)

theorem isTurned_zeroOnePairLower (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    zeroOnePlan.IsTurned (missed {0, 1} false zeroOnePairLower) j := by
  rw [missed_zeroOnePairLower, isTurned_zeroOnePlan]
  rcases hj with rfl | rfl <;> rfl

/-- The ports of the lower coupon. -/
theorem port_zeroOnePairLower (top : Bool) (x : Fin 2) :
    zeroOnePairSystem.port zeroOnePairLower top x = (bif top then ![2, 0] else ![1, 3]) x := by
  have e : zeroOnePairSystem.positive zeroOnePairLower = false := by
    show cellSign true false (missed {0, 1} false zeroOnePairLower) = false
    rw [missed_zeroOnePairLower]
    decide
  cases top <;> simp [TetraSystem.port, e]

/-- The ports of the upper coupon. -/
theorem port_zeroOnePairUpper (top : Bool) (x : Fin 2) :
    zeroOnePairSystem.port zeroOnePairUpper top x = (bif top then ![1, 3] else ![2, 0]) x := by
  have e : zeroOnePairSystem.positive zeroOnePairUpper = true := by
    show cellSign true false (missed {0, 1} false zeroOnePairUpper) = true
    rw [missed_zeroOnePairUpper]
    decide
  cases top <;> simp [TetraSystem.port, e]

/-- **Where the two turns are**: at their peaks over and under the lower coupon. -/
theorem turn_zeroOnePair (c : Fin zeroOnePairSystem.card × Fin 4)
    (hn : zeroOnePlan.IsTurned (missed {0, 1} false c.1) c.2) :
    ∃ p ∈ Icc (17 / 5000 : ℝ) (1 / 160),
      (c = (zeroOnePairLower, 2) ∧ zeroOnePlan.legZ (missed {0, 1} false c.1) c.2
        (zeroOnePlan.turnTime (missed {0, 1} false c.1) c.2) = 1 + p) ∨
      (c = (zeroOnePairLower, 3) ∧ zeroOnePlan.legZ (missed {0, 1} false c.1) c.2
        (zeroOnePlan.turnTime (missed {0, 1} false c.1) c.2) = 1 - p) := by
  have hrun : PatternPlan.IsRunning zeroOne_places_mem true false
      (zeroOnePlan.cuts {0, 1} zeroOneSpots false) :=
    PatternPlan.isRunning_cuts zeroOne_places_mem isDrawable_zeroOnePlan
  obtain ⟨t, j⟩ := c
  obtain rfl | rfl := eq_zeroOnePairCoupon t
  · have e := PatternPlan.legZ_turnTime zeroOne_places_mem hrun (c := (zeroOnePairLower, j)) hn
      (zeroOnePlan.turnTime (missed {0, 1} false zeroOnePairLower) j)
    have hs := (PatternPlan.slotSign_eq_outgoing zeroOne_places_mem hrun (zeroOnePairLower, j)).1 hn
    simp only [missed_zeroOnePairLower, slotSign_zeroOnePlan] at hs e hn ⊢
    rw [middleLevel_zeroOnePlan, ← neg_eq_iff_eq_neg.2 hs] at e
    have hp := le_peak_zeroOnePlan 0 j hn
    refine ⟨_, ⟨by simpa [zeroOnePeak] using hp, PatternPlan.loopHeight_turnTime_le
      isCoreTilt_zeroOnePlan isSteep_zeroOnePlan hn⟩, ?_⟩
    have hj := (isTurned_zeroOnePlan 0 j).1 hn
    fin_cases j <;> simp [zeroOneTurned, zeroOneUp, zeroOneMiddle, outward] at e hj ⊢
    · linarith
    · linarith
  · simp only [missed_zeroOnePairUpper, isTurned_zeroOnePlan] at hn
    revert hn
    fin_cases j <;> simp [zeroOneTurned]

/-- The turns outside the slab between two heights. -/
theorem turn_notMem_zeroOnePair {z z' : ℝ} (c : Fin zeroOnePairSystem.card × Fin 4)
    (hn : zeroOnePlan.IsTurned (missed {0, 1} false c.1) c.2)
    (h₂ : c = (zeroOnePairLower, 2) → z' < 1 + 17 / 5000 ∨ 1 + 1 / 160 < z)
    (h₃ : c = (zeroOnePairLower, 3) → z' < 1 - 1 / 160 ∨ 1 - 17 / 5000 < z) :
    zeroOnePlan.legZ (missed {0, 1} false c.1) c.2
      (zeroOnePlan.turnTime (missed {0, 1} false c.1) c.2) ∉ Icc z z' := by
  obtain ⟨p, ⟨hp₀, hp₁⟩, ⟨hc, e⟩ | ⟨hc, e⟩⟩ := turn_zeroOnePair c hn <;> rw [e] <;>
    rintro ⟨hz, hz'⟩
  · rcases h₂ hc with h' | h' <;> linarith
  · rcases h₃ hc with h' | h' <;> linarith

/-- The turn of the cup, and of the cap, is in its slab. -/
theorem turn_mem_zeroOnePair :
    zeroOnePlan.legZ (missed {0, 1} false zeroOnePairLower) 3
        (zeroOnePlan.turnTime (missed {0, 1} false zeroOnePairLower) 3) ∈
      Ioo (zeroOnePairHeight 0) (zeroOnePairHeight 1) ∧
    zeroOnePlan.legZ (missed {0, 1} false zeroOnePairLower) 2
        (zeroOnePlan.turnTime (missed {0, 1} false zeroOnePairLower) 2) ∈
      Ioo (zeroOnePairHeight 2) (zeroOnePairHeight 3) := by
  constructor
  · obtain ⟨p, ⟨hp₀, hp₁⟩, ⟨hc, -⟩ | ⟨-, e⟩⟩ :=
      turn_zeroOnePair (zeroOnePairLower, 3) (isTurned_zeroOnePairLower 3 (Or.inr rfl))
    · simp at hc
    · rw [e]
      simp [zeroOnePairHeight]
      constructor <;> linarith
  · obtain ⟨p, ⟨hp₀, hp₁⟩, ⟨-, e⟩ | ⟨hc, -⟩⟩ :=
      turn_zeroOnePair (zeroOnePairLower, 2) (isTurned_zeroOnePairLower 2 (Or.inl rfl))
    · rw [e]
      simp [zeroOnePairHeight]
      constructor <;> linarith
    · simp at hc

/-- No other turn is in the slab of the cup or of the cap, and none in those of the coupons. -/
theorem turns_zeroOnePair (c : Fin zeroOnePairSystem.card × Fin 4)
    (hn : zeroOnePlan.IsTurned (missed {0, 1} false c.1) c.2) :
    let x := zeroOnePlan.legZ (missed {0, 1} false c.1) c.2
      (zeroOnePlan.turnTime (missed {0, 1} false c.1) c.2)
    (c ≠ (zeroOnePairLower, 3) → x ∉ Icc (zeroOnePairHeight 0) (zeroOnePairHeight 1)) ∧
      x ∉ Icc (zeroOnePairHeight 1) (zeroOnePairHeight 2) ∧
      (c ≠ (zeroOnePairLower, 2) → x ∉ Icc (zeroOnePairHeight 2) (zeroOnePairHeight 3)) ∧
      x ∉ Icc (zeroOnePairHeight 3) (zeroOnePairHeight 4) := by
  refine ⟨fun hc => turn_notMem_zeroOnePair c hn (fun _ => Or.inl ?_) fun e => absurd e hc,
    turn_notMem_zeroOnePair c hn (fun _ => Or.inl ?_) fun _ => Or.inr ?_,
    fun hc => turn_notMem_zeroOnePair c hn (fun e => absurd e hc) fun _ => Or.inr ?_,
    turn_notMem_zeroOnePair c hn (fun _ => Or.inr ?_) fun _ => Or.inr ?_⟩ <;>
    simp [zeroOnePairHeight] <;> norm_num

/-- **The bands of the coupons**: off the slabs of the cup and the cap, and each alone in its
own. -/
theorem bands_zeroOnePair (t : Fin zeroOnePairSystem.card) :
    let m := middleLevel (zeroOnePlan.places.symm (missed {0, 1} false t))
    let r := |zeroOnePlan.couponRate (zeroOnePlan.places.symm (missed {0, 1} false t))| / 1000
    (m + r < zeroOnePairHeight 0 ∨ zeroOnePairHeight 1 < m - r) ∧
      (t ≠ zeroOnePairLower → m + r < zeroOnePairHeight 1 ∨ zeroOnePairHeight 2 < m - r) ∧
      (t = zeroOnePairLower → zeroOnePairHeight 1 < m - r ∧ m + r < zeroOnePairHeight 2) ∧
      (m + r < zeroOnePairHeight 2 ∨ zeroOnePairHeight 3 < m - r) ∧
      (t ≠ zeroOnePairUpper → m + r < zeroOnePairHeight 3 ∨ zeroOnePairHeight 4 < m - r) ∧
      (t = zeroOnePairUpper → zeroOnePairHeight 3 < m - r ∧ m + r < zeroOnePairHeight 4) := by
  have hne : zeroOnePairLower ≠ zeroOnePairUpper := fun e => by
    have := congrArg (missed {0, 1} false) e
    rw [missed_zeroOnePairLower, missed_zeroOnePairUpper] at this
    exact absurd this (by decide)
  obtain rfl | rfl := eq_zeroOnePairCoupon t <;>
    simp [missed_zeroOnePairLower, missed_zeroOnePairUpper, middleLevel_zeroOnePlan,
      abs_rate_zeroOne, zeroOnePairHeight, zeroOneMiddle, hne, hne.symm] <;>
    norm_num

/-- **The joins**: the new pair of the cup and the old pair of the cap are the two branches of
their legs. -/
theorem join_zeroOnePair (hn₃ : zeroOnePlan.IsTurned (missed {0, 1} false zeroOnePairLower) 3)
    (hn₂ : zeroOnePlan.IsTurned (missed {0, 1} false zeroOnePairLower) 2) :
    (∀ a b : Fin (zeroOnePairRow 1).length, a.1 = 3 → b.1 = 4 →
      zeroOnePairBranches 1 a = Sum.inl (zeroOnePairLower, 3) ∧
        zeroOnePairBranches 1 b = Sum.inr ⟨(zeroOnePairLower, 3), hn₃⟩) ∧
    ∀ a b : Fin (zeroOnePairRow 2).length, a.1 = 1 → b.1 = 2 →
      zeroOnePairBranches 2 a = Sum.inr ⟨(zeroOnePairLower, 2), hn₂⟩ ∧
        zeroOnePairBranches 2 b = Sum.inl (zeroOnePairLower, 2) := by
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · obtain rfl : a = ⟨3, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨4, by decide⟩ := Fin.ext hb
    exact ⟨rfl, rfl⟩
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨2, by decide⟩ := Fin.ext hb
    exact ⟨rfl, rfl⟩

/-- **The branches at the coupons**: below and above each, the first ones of its ports. -/
theorem end_zeroOnePair :
    (∀ a : Fin (zeroOnePairRow 1).length, a.1 = 2 ∨ a.1 = 3 → ∃ k, zeroOnePairBranches 1 a =
      Sum.inl (zeroOnePairLower, zeroOnePairSystem.port zeroOnePairLower false k)) ∧
    (∀ a : Fin (zeroOnePairRow 2).length, a.1 = 2 ∨ a.1 = 3 → ∃ k, zeroOnePairBranches 2 a =
      Sum.inl (zeroOnePairLower, zeroOnePairSystem.port zeroOnePairLower true k)) ∧
    (∀ a : Fin (zeroOnePairRow 3).length, a.1 = 0 ∨ a.1 = 1 → ∃ k, zeroOnePairBranches 3 a =
      Sum.inl (zeroOnePairUpper, zeroOnePairSystem.port zeroOnePairUpper false k)) ∧
    ∀ a : Fin (zeroOnePairRow 4).length, a.1 = 0 ∨ a.1 = 1 → ∃ k, zeroOnePairBranches 4 a =
      Sum.inl (zeroOnePairUpper, zeroOnePairSystem.port zeroOnePairUpper true k) := by
  simp only [port_zeroOnePairLower, port_zeroOnePairUpper]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  all_goals obtain ha | ha := ha
  all_goals obtain ⟨a, _⟩ := a
  all_goals (simp only at ha; subst ha)
  all_goals first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩

/-! ### The slabs -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {A B E Q S T V : C}

/-- **The cup of the second turn.** -/
theorem hasSlabValue_zeroOnePair_cup
    (e₀ : (isRowOf_zeroOnePair h 0).row.word = [(E, true), (T, false), (S, true)])
    (e₁ : (isRowOf_zeroOnePair h 1).row.word =
      [(E, true), (T, false), (S, true), (Q, true), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing ∅ ↑zeroOnePairLevels (isRowOf_zeroOnePair h 0).row
      (isRowOf_zeroOnePair h 1).row ((castIso signedObj e₀).hom ≫
        SurgeryHQFT.cupSlab θ [(E, true), (T, false), (S, true)] Q true [] ≫
        (castIso signedObj e₁).inv) :=
  PatternPlan.hasSlabValue_cup_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan
    _ h (isApart_zeroOnePlan false) (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 0) (isRowOf_zeroOnePair h 1)
    (fun w hw => absurd hw (Finset.notMem_empty w)) (fun t => (bands_zeroOnePair t).1)
    (c := (zeroOnePairLower, 3)) (Lc := [(E, true), (T, false), (S, true)]) (Rc := [])
    (isTurned_zeroOnePairLower 3 (Or.inr rfl)) turn_mem_zeroOnePair.1
    (fun c' hc' hn' => (turns_zeroOnePair c' hn').1 hc') Q true e₀ e₁
    fun a b ha hb => Or.inl ((join_zeroOnePair _ (isTurned_zeroOnePairLower 2 (Or.inl rfl))).1
      a b ha hb)

/-- **The cap of the first turn.** -/
theorem hasSlabValue_zeroOnePair_cap
    (e₂ : (isRowOf_zeroOnePair h 2).row.word =
      [(E, true), (T, false), (T, true), (V, true), (Q, false)])
    (e₃ : (isRowOf_zeroOnePair h 3).row.word = [(E, true), (V, true), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing ∅ ↑zeroOnePairLevels (isRowOf_zeroOnePair h 2).row
      (isRowOf_zeroOnePair h 3).row ((castIso signedObj e₂).hom ≫
        SurgeryHQFT.capSlab θ [(E, true)] T true [(V, true), (Q, false)] ≫
        (castIso signedObj e₃).inv) :=
  PatternPlan.hasSlabValue_cap_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan isSteep_zeroOnePlan
    _ h (isApart_zeroOnePlan false) (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 2) (isRowOf_zeroOnePair h 3)
    (fun w hw => absurd hw (Finset.notMem_empty w)) (fun t => (bands_zeroOnePair t).2.2.2.1)
    (c := (zeroOnePairLower, 2)) (Lc := [(E, true)]) (Rc := [(V, true), (Q, false)])
    (isTurned_zeroOnePairLower 2 (Or.inl rfl)) turn_mem_zeroOnePair.2
    (fun c' hc' hn' => (turns_zeroOnePair c' hn').2.2.1 hc') T true e₂ e₃
    fun a b ha hb => Or.inr ((join_zeroOnePair (isTurned_zeroOnePairLower 3 (Or.inr rfl)) _).2
      a b ha hb)

/-- **The lower coupon.** -/
theorem hasSlabValue_zeroOnePair_lower (u : S ⊗ Q ⟶ T ⊗ V)
    (hu : Arrow.mk u = Arrow.mk (d.coupon zeroOnePairLower))
    (hS : d.obj (zeroOnePairLower, 1) = S) (hQ : d.obj (zeroOnePairLower, 3) = Q)
    (hT : d.obj (zeroOnePairLower, 2) = T) (hV : d.obj (zeroOnePairLower, 0) = V)
    (e₁ : (isRowOf_zeroOnePair h 1).row.word =
      [(E, true), (T, false), (S, true), (Q, true), (Q, false)])
    (e₂ : (isRowOf_zeroOnePair h 2).row.word =
      [(E, true), (T, false), (T, true), (V, true), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing ∅ ↑zeroOnePairLevels (isRowOf_zeroOnePair h 1).row
      (isRowOf_zeroOnePair h 2).row ((castIso signedObj e₁).hom ≫
        SurgeryHQFT.couponSlab [(E, true), (T, false)] [(S, true), (Q, true)]
          [(T, true), (V, true)] [(Q, false)] u ≫
        (castIso signedObj e₂).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan false) (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 1) (isRowOf_zeroOnePair h 2)
    (fun w hw => absurd hw (Finset.notMem_empty w))
    zeroOnePairLower (Lc := [(E, true), (T, false)]) (Rc := [(Q, false)])
    ((bands_zeroOnePair _).2.2.1 rfl).1 ((bands_zeroOnePair _).2.2.1 rfl).2
    (fun t ht => (bands_zeroOnePair t).2.1 ht) (fun c hn => (turns_zeroOnePair c hn).2.1) u hu
    (by rw [port_zeroOnePairLower]; exact hS) (by rw [port_zeroOnePairLower]; exact hQ)
    (by rw [port_zeroOnePairLower]; exact hT) (by rw [port_zeroOnePairLower]; exact hV)
    e₁ e₂ end_zeroOnePair.1

/-- **The upper coupon.** -/
theorem hasSlabValue_zeroOnePair_upper (u : E ⊗ V ⟶ A ⊗ B)
    (hu : Arrow.mk u = Arrow.mk (d.coupon zeroOnePairUpper))
    (hE : d.obj (zeroOnePairUpper, 2) = E) (hV : d.obj (zeroOnePairUpper, 0) = V)
    (hA : d.obj (zeroOnePairUpper, 1) = A) (hB : d.obj (zeroOnePairUpper, 3) = B)
    (e₃ : (isRowOf_zeroOnePair h 3).row.word = [(E, true), (V, true), (Q, false)])
    (e₄ : (isRowOf_zeroOnePair h 4).row.word = [(A, true), (B, true), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing ∅ ↑zeroOnePairLevels (isRowOf_zeroOnePair h 3).row
      (isRowOf_zeroOnePair h 4).row ((castIso signedObj e₃).hom ≫
        SurgeryHQFT.couponSlab [] [(E, true), (V, true)] [(A, true), (B, true)] [(Q, false)] u ≫
        (castIso signedObj e₄).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan false) (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 3) (isRowOf_zeroOnePair h 4)
    (fun w hw => absurd hw (Finset.notMem_empty w))
    zeroOnePairUpper (Lc := []) (Rc := [(Q, false)])
    ((bands_zeroOnePair _).2.2.2.2.2 rfl).1 ((bands_zeroOnePair _).2.2.2.2.2 rfl).2
    (fun t ht => (bands_zeroOnePair t).2.2.2.2.1 ht) (fun c hn => (turns_zeroOnePair c hn).2.2.2)
    u hu
    (by rw [port_zeroOnePairUpper]; exact hE) (by rw [port_zeroOnePairUpper]; exact hV)
    (by rw [port_zeroOnePairUpper]; exact hA) (by rw [port_zeroOnePairUpper]; exact hB)
    e₃ e₄ end_zeroOnePair.2.2.1

end DefectTQFT.MoveBall

end

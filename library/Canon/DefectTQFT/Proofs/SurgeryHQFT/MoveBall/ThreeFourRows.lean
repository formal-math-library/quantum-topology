/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourNumbers

/-!
# The rows of the drawing of the three cells of `{3, 4}`

Eleven heights cut the drawing of the side of three cells into slabs with one event each.  A
branch is named by its cell, its leg and whether it comes after the turn, so which branches reach
a height is decided on the tables, and in each band the forms of their places increase from left
to right: a loop below or beyond a sample is short of or beyond that share, and a leg past the
middle level of its turn stands over the middle of its face.

## Main definitions

* `DefectTQFT.MoveBall.threeBranch`: the branch with a name.
* `DefectTQFT.MoveBall.threeLevel`, `DefectTQFT.MoveBall.threeRow0` and its fellows: the heights
  and their branches.

## Main results

* `DefectTQFT.MoveBall.span_spec`: where each branch begins and ends among the rows.
* `DefectTQFT.MoveBall.isRowOf_three0` and its fellows: the rows.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.MoveBall (Bands EndTurns)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (TiltIndex IsRunning tiltBranch tiltLeg tiltTimes tiltEnds tiltPlane)

/-- The cells of the side of three cells of `{3, 4}`. -/
def threeCell : Fin 3 → Fin 5 :=
  ![0, 1, 2]

theorem threeCell_mem : ∀ t, threeCell t ∈ sideSet ({3, 4} : Finset (Fin 5)) true := by
  decide

/-- A leg of the side of three cells. -/
def threeLeg (t : Fin 3) (j : Fin 4) :
    Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).card ×
      Fin 4 :=
  (slot (threeCell_mem t), j)

theorem missed_threeLeg (t : Fin 3) (j : Fin 4) :
    missed {3, 4} true (threeLeg t j).1 = threeCell t :=
  missed_slot _

theorem threeLeg_snd (t : Fin 3) (j : Fin 4) : (threeLeg t j).2 = j :=
  rfl

theorem exists_threeLeg (c : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap
    threeFour_places_mem).system true true).card × Fin 4) : ∃ t j, threeLeg t j = c := by
  have hcell : ∀ k ∈ sideSet ({3, 4} : Finset (Fin 5)) true, ∃ t, threeCell t = k := by decide
  obtain ⟨t, ht⟩ := hcell _ (missed_mem {3, 4} true c.1)
  exact ⟨t, c.2, Prod.ext ((missed {3, 4} true).injective ((missed_threeLeg t c.2).trans ht)) rfl⟩

theorem isTurned_threeLeg (t : Fin 3) (j : Fin 4) :
    threeFourPlan.IsTurned (missed {3, 4} true (threeLeg t j).1) (threeLeg t j).2 ↔
      threeFourBend (threeCell t) j = true := by
  rw [missed_threeLeg]
  exact isTurned_threeFourPlan _ _

/-- The name of a branch: its cell, its leg and whether it is after the turn. -/
abbrev ThreeName : Type := Fin 3 × Fin 4 × Bool

/-- A name that names a branch. -/
abbrev ThreeName.IsValid (x : ThreeName) : Prop :=
  x.2.2 = true → threeFourBend (threeCell x.1) x.2.1 = true

/-- **The branch with a name.** -/
def threeBranch (x : ThreeName) : TiltIndex threeFour_places_mem true true :=
  if h : x.2.2 = true ∧ threeFourBend (threeCell x.1) x.2.1 = true then
    Sum.inr ⟨threeLeg x.1 x.2.1, (isTurned_threeLeg _ _).2 h.2⟩
  else Sum.inl (threeLeg x.1 x.2.1)

theorem tiltLeg_threeBranch (x : ThreeName) :
    tiltLeg threeFour_places_mem (threeBranch x) = threeLeg x.1 x.2.1 := by
  unfold threeBranch
  split <;> rfl

theorem threeBranch_first {x : ThreeName} (h : x.2.2 = false) :
    threeBranch x = Sum.inl (threeLeg x.1 x.2.1) :=
  dif_neg fun e => by simp [h] at e

theorem threeBranch_second {x : ThreeName} (h : x.2.2 = true) (hv : x.IsValid) :
    threeBranch x = Sum.inr ⟨threeLeg x.1 x.2.1, (isTurned_threeLeg _ _).2 (hv h)⟩ :=
  dif_pos ⟨h, hv h⟩

theorem exists_threeBranch (a : TiltIndex threeFour_places_mem true true) :
    ∃ x : ThreeName, x.IsValid ∧ threeBranch x = a := by
  rcases a with c | ⟨c, hn⟩ <;> obtain ⟨t, j, rfl⟩ := exists_threeLeg c
  · exact ⟨(t, j, false), fun e => absurd e Bool.false_ne_true, threeBranch_first rfl⟩
  · have hb := (isTurned_threeLeg t j).1 hn
    exact ⟨(t, j, true), fun _ => hb, threeBranch_second rfl fun _ => hb⟩

theorem isLeft_threeBranch {x : ThreeName} (hv : x.IsValid) :
    (threeBranch x).isLeft = !x.2.2 := by
  cases h : x.2.2
  · rw [threeBranch_first h]; rfl
  · rw [threeBranch_second h hv]; rfl

variable {cut : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
  true).card × Fin 4 → ℝ} (hrun : IsRunning threeFour_places_mem true true cut)

/-- The rate of a cell of the side of three cells, without its sign. -/
def threeRate : Fin 3 → ℝ :=
  ![3 / 175, 3 / 25, 1 / 200]

/-- How far a loop of the side of three cells reaches. -/
def threePeak (t : Fin 3) (j : Fin 4) : ℝ :=
  threeFourPlan.loopHeight (threeCell t) j (threeFourPlan.turnTime (threeCell t) j)

/-- The heights at the ends of a branch. -/
def threeEnds (x : ThreeName) : ℝ × ℝ :=
  if x.2.2 then
    (threeFourMiddle (threeCell x.1) +
      outward (threeFourUp (threeCell x.1) x.2.1) * threePeak x.1 x.2.1,
      threeFourEnd (threeCell x.1) x.2.1)
  else
    (threeFourMiddle (threeCell x.1) +
      outward (threeFourUp (threeCell x.1) x.2.1) * threeRate x.1 / 1000,
      if threeFourBend (threeCell x.1) x.2.1 then
        threeFourMiddle (threeCell x.1) +
          outward (threeFourUp (threeCell x.1) x.2.1) * threePeak x.1 x.2.1
      else threeFourEnd (threeCell x.1) x.2.1)

theorem outgoing_threeLeg (t : Fin 3) (j : Fin 4) :
    ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).outgoing
      (threeLeg t j) = threeFourUp (threeCell t) j :=
  outgoing_threeFourPlan (threeCell_mem t) j

theorem threePeak_mem {t : Fin 3} {j : Fin 4} (hb : threeFourBend (threeCell t) j = true) :
    threePeak t j ∈ Icc (threeFourLoop (threeCell t)) (1 / 160) :=
  peak_threeFourPlan ((isTurned_threeFourPlan _ _).2 hb)

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).DualData
    C}
  {A B : Boundary C} {E : EndTurns}
  (h : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    true).IsDrawnBy
    ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E) cut d A B)

include hrun h in
theorem tiltEnds_threeBranch {x : ThreeName} (hv : x.IsValid) :
    tiltEnds threeFour_places_mem cut (threeBranch x) = threeEnds x := by
  obtain ⟨t, j, b⟩ := x
  have hr : |threeFourPlan.couponRate (threeFourPlan.places.symm (threeCell t))| = threeRate t := by
    rw [abs_rate_threeFour]
    fin_cases t <;> simp [threeCell, threeRate]
  cases b
  · rw [threeBranch_first rfl]
    by_cases hb : threeFourBend (threeCell t) j = true
    · rw [PatternPlan.tiltEnds_inl_turned threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun ((isTurned_threeLeg t j).2 hb)]
      simp [threeEnds, threePeak, hb, missed_threeLeg, outgoing_threeLeg,
        middleLevel_threeFourPlan, hr, show (threeLeg t j).2 = j from rfl]
    · rw [PatternPlan.tiltEnds_inl_straight threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun h (fun e => hb ((isTurned_threeLeg t j).1 e))]
      simp [threeEnds, hb, missed_threeLeg, outgoing_threeLeg, middleLevel_threeFourPlan, hr,
        endLevel_threeFourPlan (threeCell_mem t), show (threeLeg t j).2 = j from rfl]
  · rw [threeBranch_second rfl hv, PatternPlan.tiltEnds_inr threeFour_places_mem hrun]
    simp [threeEnds, threePeak, missed_threeLeg, outgoing_threeLeg, middleLevel_threeFourPlan,
      endLevel_threeFourPlan (threeCell_mem t), show (threeLeg t j).2 = j from rfl]

variable [RightRigidCategory C]

include hrun h in
theorem crosses_three {x : ThreeName} (hv : x.IsValid) {z : ℝ}
    (hlo : (threeEnds x).1 < z ∨ (threeEnds x).2 < z)
    (hhi : z < (threeEnds x).1 ∨ z < (threeEnds x).2) :
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h
      (threeBranch x)).Crosses (columnLevel z) := by
  refine PatternPlan.crosses_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h _ ?_
  rw [tiltEnds_threeBranch hrun h hv]
  exact ⟨min_lt_iff.2 hlo, lt_max_iff.2 hhi⟩

include hrun h in
theorem crosses_three_cut {x : ThreeName} (hv : x.IsValid)
    (hb : x.2.2 = threeFourBend (threeCell x.1) x.2.1)
    (hout : (threeCell x.1).succAbove x.2.1 ∉ sideSet ({3, 4} : Finset (Fin 5)) true) {z : ℝ}
    (hz : z = threeFourEnd (threeCell x.1) x.2.1) :
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h
      (threeBranch x)).Crosses (columnLevel z) := by
  have hm : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).mate (threeLeg x.1 x.2.1) = none :=
    dif_neg (by simpa only [missed_threeLeg, threeLeg_snd] using hout)
  obtain ⟨a, ha, hleft, hx⟩ := PatternPlan.crosses_tilt_cut threeFour_places_mem
    isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h hm
  obtain ⟨y, hy, rfl⟩ := exists_threeBranch a
  rw [tiltLeg_threeBranch] at ha
  have h₁ : y.1 = x.1 := by
    have := congrArg (fun c => missed ({3, 4} : Finset (Fin 5)) true c.1) ha
    simp only [missed_threeLeg] at this
    have inj : Function.Injective threeCell := by decide
    exact inj this
  have h₂ : y.2.1 = x.2.1 := congrArg Prod.snd ha
  have h₃ : y.2.2 = x.2.2 := by
    rw [isLeft_threeBranch hy, isTurned_threeLeg, ← hb] at hleft
    revert hleft
    cases y.2.2 <;> cases x.2.2 <;> simp
  obtain rfl : y = x := Prod.ext h₁ (Prod.ext h₂ h₃)
  simpa only [missed_threeLeg, threeLeg_snd, endLevel_threeFourPlan (threeCell_mem y.1), ← hz]
    using hx

include hrun h in
theorem notMem_three {n : ℕ} (e : Fin n → ThreeName) {z : ℝ}
    (hout : ∀ x : ThreeName, x.IsValid → x ∈ range e ∨
      (z < (threeEnds x).1 ∧ z < (threeEnds x).2) ∨ ((threeEnds x).1 < z ∧ (threeEnds x).2 < z))
    (b : TiltIndex threeFour_places_mem true true) (hb : b ∉ range (threeBranch ∘ e)) :
    columnLevel z ∉ Icc
      (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h
        b).bottom
      (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h
        b).top := by
  obtain ⟨x, hv, rfl⟩ := exists_threeBranch b
  refine PatternPlan.notMem_tilt threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h _ ?_
  rw [tiltEnds_threeBranch hrun h hv]
  rcases hout x hv with ⟨a, rfl⟩ | h' | h'
  · exact absurd ⟨a, rfl⟩ hb
  · exact Or.inl (lt_min h'.1 h'.2)
  · exact Or.inr (max_lt h'.1 h'.2)

end Drawing

/-! ### Points of the branches -/

theorem tiltPlane_threeBranch (x : ThreeName) (u : ℝ) :
    tiltPlane threeFour_places_mem (threeBranch x) u =
      ((threeFourPlan.cellSpace (threeCell x.1) (leg x.2.1 u)).1,
        (threeFourPlan.cellSpace (threeCell x.1) (leg x.2.1 u)).2.1) := by
  rw [tiltPlane, tiltLeg_threeBranch, missed_threeLeg]
  rfl

/-- A point of a leg at a height of a row: its parameter and its height. -/
structure IsAt (x : ThreeName) (z u : ℝ) : Prop where
  mem : u ∈ Icc (0 : ℝ) 1
  first : x.2.2 = false → threeFourBend (threeCell x.1) x.2.1 = true →
    u ≤ threeFourPlan.turnTime (threeCell x.1) x.2.1
  second : x.2.2 = true → threeFourPlan.turnTime (threeCell x.1) x.2.1 ≤ u
  height : threeFourPlan.legZ (threeCell x.1) x.2.1 u = z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true true).DualData
    C}
  {A B : Boundary C} {E : EndTurns}
  (h : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    true).IsDrawnBy
    ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E) cut d A B)

include hrun h in
theorem isAt_of_mem {x : ThreeName} (hv : x.IsValid) {z u : ℝ}
    (hu : u ∈ tiltTimes threeFour_places_mem cut (threeBranch x))
    (hz : threeFourPlan.legZ (missed {3, 4} true (tiltLeg threeFour_places_mem (threeBranch x)).1)
      (tiltLeg threeFour_places_mem (threeBranch x)).2 u = z) : IsAt x z u := by
  have hmem := (PatternPlan.tiltTimes_subset threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan h _ hu).1
  rw [tiltLeg_threeBranch, missed_threeLeg] at hz
  refine ⟨hmem, fun e hb => ?_, fun e => ?_, hz⟩
  · rw [threeBranch_first e] at hu
    have := hu.2.trans_eq (PatternPlan.firstEnd_of_turned threeFour_places_mem
      isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun ((isTurned_threeLeg _ _).2 hb))
    simpa only [missed_threeLeg, threeLeg_snd] using this
  · rw [threeBranch_second e hv] at hu
    have := hu.1
    simpa only [missed_threeLeg, threeLeg_snd] using this

/-- The offset of a point of a leg of the side. -/
def threeOffset (x : ThreeName) (u : ℝ) : ℝ :=
  threeFourPlan.legOffset (threeCell x.1) x.2.1 u

variable {x : ThreeName} {z u : ℝ}

theorem IsAt.offset_mem (ha : IsAt x z u) : threeOffset x u ∈
    Icc (min (-(3 / 50 * threeFourReach (threeCell x.1))) (threeFourOffset (threeCell x.1) x.2.1))
      (max (3 / 50 * threeFourReach (threeCell x.1)) (threeFourOffset (threeCell x.1) x.2.1)) := by
  rw [← faceOffset_threeFourPlan]
  exact PatternPlan.legOffset_mem_face isCoreTilt_threeFourPlan isSteep_threeFourPlan.slow
    (abs_faceOffset_threeFourPlan _) ha.mem

include hrun in
/-- The height over the middle level along a loop. -/
theorem IsAt.loopHeight (ha : IsAt x z u) (hb : threeFourBend (threeCell x.1) x.2.1 = true) :
    threeFourPlan.loopHeight (threeCell x.1) x.2.1 u =
      outward (threeFourUp (threeCell x.1) x.2.1) * (z - threeFourMiddle (threeCell x.1)) := by
  have e := PatternPlan.legZ_turnTime threeFour_places_mem hrun
    ((isTurned_threeLeg x.1 x.2.1).2 hb) u
  rw [missed_threeLeg, middleLevel_threeFourPlan, outgoing_threeLeg] at e
  rw [show (threeLeg x.1 x.2.1).2 = x.2.1 from rfl, ha.height] at e
  rw [e, add_sub_cancel_left, ← mul_assoc, ← abs_mul_abs_self, DualModel.abs_outward]
  ring

/-- Away from the band of its coupon a leg is over the middle of its face. -/
theorem IsAt.plane_eq (ha : IsAt x z u)
    (hfar : 1 / 100 < |z - threeFourMiddle (threeCell x.1)|) :
    tiltPlane threeFour_places_mem (threeBranch x) u = threeFourSpot (threeCell x.1) x.2.1 := by
  rw [tiltPlane_threeBranch, ← faceSpot_threeFourPlan]
  refine PatternPlan.plane_eq_faceSpot isCoreTilt_threeFourPlan isSteep_threeFourPlan.slow ha.mem ?_
  rwa [ha.height, middleLevel_threeFourPlan]

include hrun in
/-- Past the middle level of its turn a leg is over the middle of its face. -/
theorem IsAt.offset_past (ha : IsAt x z u) (hb : threeFourBend (threeCell x.1) x.2.1 = true)
    (hside : outward (threeFourUp (threeCell x.1) x.2.1) * (z - threeFourMiddle (threeCell x.1)) ≤
      0) : threeOffset x u = threeFourOffset (threeCell x.1) x.2.1 := by
  rw [← faceOffset_threeFourPlan]
  refine PatternPlan.legOffset_eq_faceOffset isCoreTilt_threeFourPlan isSteep_threeFourPlan
    ((isTurned_threeFourPlan _ _).2 hb) ha.mem ?_
  have e := ha.loopHeight hrun hb
  rw [PatternPlan.loopHeight] at e
  linarith

include hrun in
/-- After its turn, back within `1 / 500`, a leg is over the middle of its face. -/
theorem IsAt.offset_second (ha : IsAt x z u) (hs' : x.2.2 = true)
    (hb : threeFourBend (threeCell x.1) x.2.1 = true)
    (hlow : outward (threeFourUp (threeCell x.1) x.2.1) * (z - threeFourMiddle (threeCell x.1)) ≤
      1 / 500) : threeOffset x u = threeFourOffset (threeCell x.1) x.2.1 := by
  have e := PatternPlan.over_face_of_loopHeight_le isCoreTilt_threeFourPlan isSteep_threeFourPlan
    ((isTurned_threeFourPlan _ _).2 hb) (u := u) ⟨ha.second hs', ha.mem.2⟩
    ((ha.loopHeight hrun hb).trans_le hlow)
  rw [threeOffset, PatternPlan.legOffset_eq, e, ← faceOffset_threeFourPlan, PatternPlan.faceOffset,
    PatternPlan.faceSpot, add_sub_cancel_left]

/-- Two legs leaving a coupon in one direction are in their order. -/
theorem IsAt.offset_lt {t : Fin 3} {j : Fin 4} {b b' : Bool} {u' : ℝ} (hside : DualModel.side j = 1)
    (ha : IsAt (t, j + 2, b) z u) (ha' : IsAt (t, j, b') z u') :
    threeOffset (t, j + 2, b) u < threeOffset (t, j, b') u' := by
  have := PatternPlan.legOffset_lt isCoreTilt_threeFourPlan isSteep_threeFourPlan
    isOrdered_threeFourPlan ha.mem ha'.mem (ha.height.trans ha'.height.symm)
  rw [hside, one_mul] at this
  exact sub_pos.1 this

include hrun in
/-- A loop does not meet itself below its peak. -/
theorem IsAt.offset_lt_self {t : Fin 3} {j : Fin 4} {u' : ℝ} (hside : DualModel.side j = 1)
    (hb : threeFourBend (threeCell t) j = true) (ha : IsAt (t, j, false) z u)
    (ha' : IsAt (t, j, true) z u')
    (hlow : outward (threeFourUp (threeCell t) j) * (z - threeFourMiddle (threeCell t)) <
      threeFourLoop (threeCell t)) :
    threeOffset (t, j, false) u < threeOffset (t, j, true) u' := by
  have hn := (isTurned_threeFourPlan (threeCell t) j).2 hb
  have hne : u ≠ u' := fun e => by
    subst e
    have e' : u = threeFourPlan.turnTime (threeCell t) j :=
      le_antisymm (ha.first rfl hb) (ha'.second rfl)
    have := (threePeak_mem hb).1.trans_eq (show threePeak t j = _ by rw [threePeak, ← e'])
    rw [ha.loopHeight hrun hb] at this
    exact this.not_gt hlow
  have := PatternPlan.legOffset_lt_self isCoreTilt_threeFourPlan isSteep_threeFourPlan
    isOrdered_threeFourPlan hn ⟨ha.mem.1, ha.first rfl hb⟩ ⟨ha'.second rfl, ha'.mem.2⟩ hne
    (ha.height.trans ha'.height.symm)
  rw [hside, one_mul] at this
  exact sub_pos.1 this

/-- **In the band of a coupon** a point of its legs has its offset as pairing. -/
theorem along_threeBand (x : ThreeName) {z : ℝ}
    (hz : |z - threeFourMiddle (threeCell x.1)| ≤ 1 / 25) (u : ℝ) :
    (PatternPlan.bands isTurning_threeFourPlan).along z
        (tiltPlane threeFour_places_mem (threeBranch x) u) =
      threeOffset x u + ![9 / 4, -3 / 4, 0] x.1 := by
  rw [tiltPlane_threeBranch, PatternPlan.along_sub_band isTurning_threeFourPlan
    (l := threeFourPlan.places.symm (threeCell x.1)) (by rwa [middleLevel_threeFourPlan])]
  refine congrArg _ ?_
  obtain ⟨t, -⟩ := x
  fin_cases t <;>
    simp [threeCell, threeFourPlan, place_zero_eq, quadMiddle, planForm] <;> norm_num

/-- Below the third gap the column pairs by the difference of coordinates. -/
theorem along_threeFour_low {z : ℝ} (hz : z ≤ 23 / 10) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_threeFourPlan).along z v = v.1 - v.2 := by
  rw [along_threeFourPlan, gapTime_eq_zero (le_trans hz (by simp [gapLow])),
    gapTime_eq_zero (le_trans (le_trans hz (by norm_num : (23 / 10 : ℝ) ≤ 31 / 10))
      (by simp [gapLow]))]
  ring

/-- Between the third gap and the fourth the column pairs by three times the second coordinate. -/
theorem along_threeFour_mid {z : ℝ} (hz : 27 / 10 ≤ z) (hz' : z ≤ 31 / 10) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_threeFourPlan).along z v = -v.1 - 3 * v.2 := by
  rw [along_threeFourPlan, gapTime_eq_one (le_trans (by simp [gapHigh]) hz),
    gapTime_eq_zero (le_trans hz' (by simp [gapLow]))]
  ring

/-- Above the fourth gap the column pairs by the second coordinate. -/
theorem along_threeFour_top {z : ℝ} (hz : 17 / 5 ≤ z) (v : ℝ × ℝ) :
    (PatternPlan.bands isTurning_threeFourPlan).along z v = -v.2 := by
  rw [along_threeFourPlan, gapTime_eq_one (le_trans (by simp [gapHigh]; norm_num) hz),
    gapTime_eq_one (le_trans (by simp [gapHigh]) hz)]
  ring

include hrun in
/-- **Below the crossing of cell `0`** the rising branch of its loop is short of the middle of the
face beside it. -/
theorem IsAt.offset_lt_crossing_zero (ha : IsAt (0, 3, false) z u)
    (hz : z - 1 / 2 < 3 / 2000) : threeOffset (0, 3, false) u < 5 / 12 := by
  have hc := isCoreTilt_threeFourPlan
  have hs := isSteep_threeFourPlan
  have hn : threeFourPlan.IsTurned 0 3 := (isTurned_threeFourPlan _ _).2 rfl
  obtain ⟨v, hv, e, hh⟩ := PatternPlan.exists_sample hc hn (c := 5 / 17)
    ⟨by norm_num, by norm_num⟩
  have hl := ha.loopHeight hrun rfl
  simp [threeCell, threeFourUp, threeFourMiddle, outward] at hl
  have huv := PatternPlan.lt_sample_of_loopHeight_lt hc hs hn ⟨ha.mem.1, ha.first rfl rfl⟩
    (v := v) (by rw [hl, hh]; linarith [profile_threeFour_zero.1.1]) (by linarith [hv.1])
  exact PatternPlan.offset_lt_of_lt_share hc hs.slow (abs_faceOffset_threeFourPlan 0)
    (by norm_num [threeFourReach])
    (by rw [faceOffset_threeFourPlan]; simp [threeFourOffset]; norm_num)
    (by norm_num) ha.mem.1 huv hv e

include hrun in
/-- **Above the crossing of cell `0`** the rising branch of its loop is beyond it. -/
theorem IsAt.lt_offset_crossing_zero (ha : IsAt (0, 3, false) z u)
    (hz : 17 / 10000 < z - 1 / 2) : 5 / 12 < threeOffset (0, 3, false) u := by
  have hc := isCoreTilt_threeFourPlan
  have hs := isSteep_threeFourPlan
  have hn : threeFourPlan.IsTurned 0 3 := (isTurned_threeFourPlan _ _).2 rfl
  obtain ⟨v, hv, e, hh⟩ := PatternPlan.exists_sample hc hn (c := 5 / 17)
    ⟨by norm_num, by norm_num⟩
  have hl := ha.loopHeight hrun rfl
  simp [threeCell, threeFourUp, threeFourMiddle, outward] at hl
  obtain ⟨⟨p₀, p₁⟩, p₂⟩ := profile_threeFour_zero
  have hvt : v < threeFourPlan.turnTime 0 3 := PatternPlan.lt_turn_sample hc hs hn (c' := 2 / 5)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by linarith) ⟨by linarith [hv.1], hv.2⟩ e
  have hvu : v < u := by
    by_contra hle
    have := (PatternPlan.strictMonoOn_loopHeight hc hs hn).monotoneOn
      ⟨ha.mem.1, ha.first rfl rfl⟩ ⟨by linarith [hv.1], hvt.le⟩ (not_lt.1 hle)
    rw [hl, hh] at this
    linarith
  exact PatternPlan.lt_offset_of_share_lt (by norm_num)
    (by rw [faceOffset_threeFourPlan]; simp [threeFourOffset, threeCell]; norm_num) (by norm_num)
    (by linarith [hv.1]) hvu ha.mem.2 e

include hrun in
/-- **Beyond the crossing of cell `1`** the falling branch of its loop is short of the middle of
the face beside it. -/
theorem IsAt.offset_lt_crossing_one (ha : IsAt (1, 3, true) z u)
    (hz : 1 / 250 - 3 / 2600 < 7 / 2 - z) : threeOffset (1, 3, true) u < 3 / 4 := by
  have hc := isCoreTilt_threeFourPlan
  have hs := isSteep_threeFourPlan
  have hn : threeFourPlan.IsTurned 1 3 := (isTurned_threeFourPlan _ _).2 rfl
  obtain ⟨v, hv, e, hh⟩ := PatternPlan.exists_sample hc hn (c := 9 / 13)
    ⟨by norm_num, by norm_num⟩
  have hl := ha.loopHeight hrun rfl
  simp [threeCell, threeFourUp, threeFourMiddle, outward] at hl
  obtain ⟨p₀, p₁⟩ := profile_threeFour_one
  have hvt : threeFourPlan.turnTime 1 3 < v := PatternPlan.turn_lt_sample hc hs hn
    (c' := 18 / 125) (by norm_num) (by norm_num) (by norm_num) (by rw [p₀, p₁]; norm_num)
    ⟨by linarith [hv.1], hv.2⟩ e
  have huv : u < v := by
    by_contra hle
    have := (PatternPlan.strictAntiOn_loopHeight hc hs hn).antitoneOn ⟨hvt.le, hv.2⟩
      ⟨ha.second rfl, ha.mem.2⟩ (not_lt.1 hle)
    rw [hl, hh, p₀] at this
    linarith
  exact PatternPlan.offset_lt_of_lt_share hc hs.slow (abs_faceOffset_threeFourPlan 1)
    (by norm_num [threeFourReach])
    (by rw [faceOffset_threeFourPlan]; simp [threeFourOffset]; norm_num)
    (by norm_num) ha.mem.1 huv hv e

include hrun in
/-- Below the sample of cell `1` the rising branch of its loop is next to the coupon. -/
theorem IsAt.offset_le_sample_one (ha : IsAt (1, 3, false) z u)
    (hz : 7 / 2 - z < 47 / 12500) : threeOffset (1, 3, false) u ≤ 39 / 250 := by
  have hn : threeFourPlan.IsTurned 1 3 := (isTurned_threeFourPlan _ _).2 rfl
  have hl := ha.loopHeight hrun rfl
  simp [threeCell, threeFourUp, threeFourMiddle, outward] at hl
  refine (PatternPlan.legOffset_mem_of_loopHeight_lt isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hn (abs_faceOffset_threeFourPlan 1) (c := 18 / 125)
    ⟨by norm_num, by norm_num⟩ ⟨ha.mem.1, ha.first rfl rfl⟩
    (by rw [hl, profile_threeFour_one.2]; linarith)).2.trans ?_
  rw [faceOffset_threeFourPlan]
  simp [threeFourOffset, threeFourReach]; norm_num

/-! ### The rows -/

variable [RightRigidCategory C]
  (hseen : ∀ c, ∀ u ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
      threeFour_places_mem).system true true).legTimes cut c,
    ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E
        (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u))).2.1 =
      (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
        (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u)))

/-- The heights of the rows of the side of three cells. -/
def threeLevel : Fin 11 → ℝ :=
  ![1 / 4, 1 / 2 - 1 / 1000, 1 / 2 + 1 / 1000, 1 / 2 + 7 / 4000, 1, 11 / 5, 29 / 10,
    7 / 2 - 33 / 10000, 7 / 2 - 1 / 1000, 7 / 2 + 1 / 1000, 15 / 4]

/-- The branches at the bottom. -/
def threeRow0 : Fin 3 → ThreeName :=
  ![(2, 2, false), (0, 2, false), (0, 3, true)]

/-- The branches below the coupon of cell `0`. -/
def threeRow1 : Fin 5 → ThreeName :=
  ![(2, 2, false), (0, 2, false), (0, 0, false), (0, 0, true), (0, 3, true)]

/-- The branches above the coupon of cell `0`. -/
def threeRow2 : Fin 5 → ThreeName :=
  ![(2, 2, false), (0, 1, false), (0, 3, false), (0, 0, true), (0, 3, true)]

/-- The branches after the crossing over cell `0`. -/
def threeRow3 : Fin 5 → ThreeName :=
  ![(2, 2, false), (0, 1, false), (0, 0, true), (0, 3, false), (0, 3, true)]

/-- The branches below the coupon of cell `2`. -/
def threeRow4 : Fin 3 → ThreeName :=
  ![(2, 2, false), (2, 0, false), (0, 0, true)]

/-- The branches above the coupon of cell `2`. -/
def threeRow5 : Fin 3 → ThreeName :=
  ![(2, 1, false), (2, 3, false), (1, 0, true)]

/-- The branches after the crossing of the third gap. -/
def threeRow6 : Fin 3 → ThreeName :=
  ![(2, 1, false), (1, 0, true), (2, 3, false)]

/-- The branches before the crossing under cell `1`. -/
def threeRow7 : Fin 5 → ThreeName :=
  ![(1, 1, false), (1, 3, false), (1, 3, true), (1, 0, true), (2, 3, false)]

/-- The branches below the coupon of cell `1`. -/
def threeRow8 : Fin 5 → ThreeName :=
  ![(1, 1, false), (1, 3, false), (1, 0, true), (1, 3, true), (2, 3, false)]

/-- The branches above the coupon of cell `1`. -/
def threeRow9 : Fin 5 → ThreeName :=
  ![(1, 2, false), (1, 0, false), (1, 0, true), (1, 3, true), (2, 3, false)]

/-- The branches at the top. -/
def threeRow10 : Fin 3 → ThreeName :=
  ![(1, 2, false), (1, 3, true), (2, 3, false)]

include hseen in
/-- A row from the tables. -/
theorem isRowOf_three {n : ℕ} (e : Fin n → ThreeName) (hv : ∀ a, (e a).IsValid) {z : ℝ}
    (hz : z ∈ Icc (1 / 4 : ℝ) (15 / 4))
    (hcross : ∀ a, (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan
      hrun h (threeBranch (e a))).Crosses (columnLevel z))
    (hout : ∀ x : ThreeName, x.IsValid → x ∈ range e ∨
      (z < (threeEnds x).1 ∧ z < (threeEnds x).2) ∨ ((threeEnds x).1 < z ∧ (threeEnds x).2 < z))
    (hmono : ∀ u : Fin n → ℝ, (∀ a, IsAt (e a) z (u a)) → StrictMono fun a =>
      (PatternPlan.bands isTurning_threeFourPlan).along z
        (tiltPlane threeFour_places_mem (threeBranch (e a)) (u a))) :
    h.drawing.IsRowOf (columnLevel z)
      (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
        (threeBranch ∘ e)) :=
  PatternPlan.isRowOf_tilt_of_strictMono threeFour_places_mem isCoreTilt_threeFourPlan
    isSteep_threeFourPlan hrun h hseen hz _ hcross (notMem_three hrun h e hout)
    fun u hu => hmono u fun a => isAt_of_mem hrun h (hv a) (hu a).1 (hu a).2

theorem strictMono_threeLevel : StrictMono threeLevel :=
  Fin.strictMono_iff_lt_succ.2 fun a => by fin_cases a <;> simp [threeLevel] <;> norm_num

/-- The first and the last row that a branch reaches. -/
def threeSpan (x : ThreeName) : Fin 11 × Fin 11 :=
  if x.2.2 then
    ![![(1, 4), (2, 3), (0, 1), (0, 3)], ![(5, 9), (7, 8), (9, 10), (7, 10)],
      ![(4, 4), (5, 6), (0, 4), (5, 10)]] x.1 x.2.1
  else
    ![![(1, 1), (2, 3), (0, 1), (2, 3)], ![(9, 9), (7, 8), (9, 10), (7, 8)],
      ![(4, 4), (5, 6), (0, 4), (5, 10)]] x.1 x.2.1

omit hseen in
/-- **Where a branch begins and ends among the rows.** -/
theorem span_spec {x : ThreeName} (hv : x.IsValid) :
    (((threeEnds x).1 < threeLevel (max (threeSpan x).1 1) ∨
        (threeEnds x).2 < threeLevel (max (threeSpan x).1 1)) ∧
      (threeLevel (min (threeSpan x).2 9) < (threeEnds x).1 ∨
        threeLevel (min (threeSpan x).2 9) < (threeEnds x).2)) ∧
    ((threeSpan x).1 ≠ 0 → threeLevel ((threeSpan x).1 - 1) < (threeEnds x).1 ∧
      threeLevel ((threeSpan x).1 - 1) < (threeEnds x).2) ∧
    ((threeSpan x).2 ≠ 10 → (threeEnds x).1 < threeLevel ((threeSpan x).2 + 1) ∧
      (threeEnds x).2 < threeLevel ((threeSpan x).2 + 1)) := by
  obtain ⟨p₀, q₀⟩ := threePeak_mem (t := 0) (j := 0) rfl
  obtain ⟨p₁, q₁⟩ := threePeak_mem (t := 0) (j := 3) rfl
  obtain ⟨p₂, q₂⟩ := threePeak_mem (t := 1) (j := 0) rfl
  obtain ⟨p₃, q₃⟩ := threePeak_mem (t := 1) (j := 3) rfl
  simp [threeCell, threeFourLoop] at p₀ p₁ p₂ p₃
  obtain ⟨t, j, b⟩ := x
  fin_cases t <;> fin_cases j <;> cases b <;> first
    | exact absurd (hv rfl) (by decide)
    | (simp [threeSpan, threeEnds, threeCell, threeFourMiddle, threeFourUp, threeFourBend,
          threeFourEnd, threeRate, outward, threeLevel]
       repeat' apply And.intro
       all_goals first
         | linarith
         | (left; linarith)
         | (right; linarith))

omit hseen in
/-- A row strictly inside the column crosses the branches whose span has it. -/
theorem crosses_span {x : ThreeName} (hv : x.IsValid) {n : Fin 11} (h₀ : 1 ≤ n) (h₁ : n ≤ 9)
    (hn : (threeSpan x).1 ≤ n ∧ n ≤ (threeSpan x).2) :
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h
      (threeBranch x)).Crosses (columnLevel (threeLevel n)) := by
  obtain ⟨⟨hlo, hhi⟩, -⟩ := span_spec hv
  have a := strictMono_threeLevel.monotone (max_le hn.1 h₀)
  have b := strictMono_threeLevel.monotone (le_min hn.2 h₁)
  exact crosses_three hrun h hv (hlo.imp a.trans_lt' a.trans_lt')
    (hhi.imp b.trans_lt b.trans_lt)

omit hseen in
/-- A row avoids the branches whose span does not have it. -/
theorem out_span {n : ℕ} (e : Fin n → ThreeName) {l : Fin 11}
    (he : ∀ x : ThreeName, x.IsValid →
      (∃ a, e a = x) ∨ l < (threeSpan x).1 ∨ (threeSpan x).2 < l)
    (x : ThreeName) (hv : x.IsValid) : x ∈ range e ∨
      (threeLevel l < (threeEnds x).1 ∧ threeLevel l < (threeEnds x).2) ∨
      ((threeEnds x).1 < threeLevel l ∧ (threeEnds x).2 < threeLevel l) := by
  obtain ⟨-, hlo, hhi⟩ := span_spec hv
  rcases he x hv with h' | h' | h'
  · exact Or.inl h'
  · obtain ⟨u, w⟩ := hlo (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h'))
    have := strictMono_threeLevel.monotone
      (show l ≤ (threeSpan x).1 - 1 from (show ∀ a b : Fin 11, a < b → a ≤ b - 1 by decide) _ _ h')
    exact Or.inr (Or.inl ⟨this.trans_lt u, this.trans_lt w⟩)
  · obtain ⟨u, w⟩ := hhi (ne_of_lt (lt_of_lt_of_le h' (Fin.le_last l)))
    have := strictMono_threeLevel.monotone
      (show (threeSpan x).2 + 1 ≤ l from Fin.add_one_le_of_lt h')
    exact Or.inr (Or.inr ⟨u.trans_le this, w.trans_le this⟩)

include hseen in
/-- **The bottom row.** -/
theorem isRowOf_three0 : h.drawing.IsRowOf (columnLevel (threeLevel 0))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow0)) := by
  rw [show threeLevel 0 = 1 / 4 from rfl]
  refine isRowOf_three hrun h hseen threeRow0 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => ?_) (out_span threeRow0 (l := 0) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · fin_cases a <;> refine crosses_three_cut hrun h (by decide) (by decide) (by decide) ?_ <;>
      simp [threeRow0, threeCell, threeFourEnd]
  · have f := fun a => (hu a).plane_eq
      (by fin_cases a <;> simp [threeRow0, threeCell, threeFourMiddle] <;> norm_num)
    simp only [f, along_threeFour_low (z := 1 / 4) (by norm_num)]
    fin_cases a <;> simp [threeRow0, threeCell, threeFourSpot] <;> norm_num

include hseen in
/-- **The row below the coupon of cell `0`.** -/
theorem isRowOf_three1 : h.drawing.IsRowOf (columnLevel (threeLevel 1))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow1)) := by
  rw [show threeLevel 1 = 1 / 2 - 1 / 1000 from rfl]
  refine isRowOf_three hrun h hseen threeRow1 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow1 a).IsValid by decide) a) (n := 1)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow1 (l := 1) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f₀ := (hu 0).plane_eq
      (by simp [threeRow1, threeCell, threeFourMiddle]; norm_num [abs_of_pos, abs_of_neg])
    have f₁ := along_threeBand (threeRow1 1) (z := 1 / 2 - 1 / 1000)
      (by simp [threeRow1, threeCell, threeFourMiddle]; norm_num) (u 1)
    have f₂ := along_threeBand (threeRow1 2) (z := 1 / 2 - 1 / 1000)
      (by simp [threeRow1, threeCell, threeFourMiddle]; norm_num) (u 2)
    have f₃ := along_threeBand (threeRow1 3) (z := 1 / 2 - 1 / 1000)
      (by simp [threeRow1, threeCell, threeFourMiddle]; norm_num) (u 3)
    have f₄ := along_threeBand (threeRow1 4) (z := 1 / 2 - 1 / 1000)
      (by simp [threeRow1, threeCell, threeFourMiddle]; norm_num) (u 4)
    have b₁ := (hu 1).offset_mem.1
    have b₂ := IsAt.offset_lt (t := 0) (j := 0) rfl (hu 1) (hu 2)
    have b₃ := IsAt.offset_lt_self hrun (t := 0) (j := 0) rfl rfl (hu 2) (hu 3)
      (by simp [threeCell, threeFourUp, threeFourMiddle, threeFourLoop, outward]; norm_num)
    have b₄ := (hu 3).offset_mem.2
    have b₅ := (hu 4).offset_past hrun rfl
      (by simp [threeRow1, threeCell, threeFourUp, threeFourMiddle, outward])
    simp only [threeRow1, Matrix.cons_val] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄ b₅
    simp [threeCell, threeFourReach, threeFourOffset,
      threeFourSpot] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄ b₅
    fin_cases a <;> simp [threeRow1] <;> (try simp only [f₁, f₂, f₃, f₄]) <;>
      first
        | linarith
        | (rcases b₄ with b₄ | b₄ <;> linarith)
        | (rw [f₀, along_threeFour_low (by norm_num)]
           rcases b₁ with b₁ | b₁ <;> linarith)

include hseen in
/-- **The row above the coupon of cell `0`.** -/
theorem isRowOf_three2 : h.drawing.IsRowOf (columnLevel (threeLevel 2))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow2)) := by
  rw [show threeLevel 2 = 1 / 2 + 1 / 1000 from rfl]
  refine isRowOf_three hrun h hseen threeRow2 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow2 a).IsValid by decide) a) (n := 2)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow2 (l := 2) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f₀ := (hu 0).plane_eq
      (by simp [threeRow2, threeCell, threeFourMiddle]; norm_num [abs_of_pos, abs_of_neg])
    have f₁ := along_threeBand (threeRow2 1) (z := 1 / 2 + 1 / 1000)
      (by simp [threeRow2, threeCell, threeFourMiddle]; norm_num) (u 1)
    have f₂ := along_threeBand (threeRow2 2) (z := 1 / 2 + 1 / 1000)
      (by simp [threeRow2, threeCell, threeFourMiddle]; norm_num) (u 2)
    have f₃ := along_threeBand (threeRow2 3) (z := 1 / 2 + 1 / 1000)
      (by simp [threeRow2, threeCell, threeFourMiddle]; norm_num) (u 3)
    have f₄ := along_threeBand (threeRow2 4) (z := 1 / 2 + 1 / 1000)
      (by simp [threeRow2, threeCell, threeFourMiddle]; norm_num) (u 4)
    have b₁ := (hu 1).offset_mem.1
    have b₂ := IsAt.offset_lt (t := 0) (j := 3) rfl (hu 1) (hu 2)
    have b₃ := IsAt.offset_lt_crossing_zero hrun (hu 2) (by norm_num)
    have b₄ := (hu 3).offset_past hrun rfl
      (by simp [threeRow2, threeCell, threeFourUp, threeFourMiddle, outward])
    have b₅ := (hu 4).offset_second hrun rfl rfl
      (by simp [threeRow2, threeCell, threeFourUp, threeFourMiddle, outward]; norm_num)
    simp only [threeRow2, Matrix.cons_val] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄ b₅
    simp [threeCell, threeFourReach, threeFourOffset,
      threeFourSpot] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄ b₅
    fin_cases a <;> simp [threeRow2] <;> (try simp only [f₁, f₂, f₃, f₄]) <;>
      first
        | linarith
        | (rw [f₀, along_threeFour_low (by norm_num)]
           rcases b₁ with b₁ | b₁ <;> linarith)

include hseen in
/-- **The row after the crossing over cell `0`.** -/
theorem isRowOf_three3 : h.drawing.IsRowOf (columnLevel (threeLevel 3))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow3)) := by
  rw [show threeLevel 3 = 1 / 2 + 7 / 4000 from rfl]
  refine isRowOf_three hrun h hseen threeRow3 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow3 a).IsValid by decide) a) (n := 3)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow3 (l := 3) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f₀ := (hu 0).plane_eq
      (by simp [threeRow3, threeCell, threeFourMiddle]; norm_num [abs_of_pos, abs_of_neg])
    have f₁ := along_threeBand (threeRow3 1) (z := 1 / 2 + 7 / 4000)
      (by simp [threeRow3, threeCell, threeFourMiddle]; norm_num) (u 1)
    have f₂ := along_threeBand (threeRow3 2) (z := 1 / 2 + 7 / 4000)
      (by simp [threeRow3, threeCell, threeFourMiddle]; norm_num) (u 2)
    have f₃ := along_threeBand (threeRow3 3) (z := 1 / 2 + 7 / 4000)
      (by simp [threeRow3, threeCell, threeFourMiddle]; norm_num) (u 3)
    have f₄ := along_threeBand (threeRow3 4) (z := 1 / 2 + 7 / 4000)
      (by simp [threeRow3, threeCell, threeFourMiddle]; norm_num) (u 4)
    have b₁ := (hu 1).offset_mem.1
    have b₂ := (hu 1).offset_mem.2
    have b₃ := (hu 2).offset_past hrun rfl
      (by simp [threeRow3, threeCell, threeFourUp, threeFourMiddle, outward]; norm_num)
    have b₄ := IsAt.lt_offset_crossing_zero hrun (hu 3) (by norm_num)
    have b₅ := IsAt.offset_lt_self hrun (t := 0) (j := 3) rfl rfl (hu 3) (hu 4)
      (by simp [threeCell, threeFourUp, threeFourMiddle, threeFourLoop, outward]; norm_num)
    simp only [threeRow3, Matrix.cons_val] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄ b₅
    simp [threeCell, threeFourReach, threeFourOffset,
      threeFourSpot] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄ b₅
    fin_cases a <;> simp [threeRow3] <;> (try simp only [f₁, f₂, f₃, f₄]) <;>
      first
        | linarith
        | (rcases b₂ with b₂ | b₂ <;> linarith)
        | (rw [f₀, along_threeFour_low (by norm_num)]
           rcases b₁ with b₁ | b₁ <;> linarith)

include hseen in
/-- **The row below the coupon of cell `2`.** -/
theorem isRowOf_three4 : h.drawing.IsRowOf (columnLevel (threeLevel 4))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow4)) := by
  rw [show threeLevel 4 = 1 from rfl]
  refine isRowOf_three hrun h hseen threeRow4 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow4 a).IsValid by decide) a) (n := 4)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow4 (l := 4) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f := fun a => (hu a).plane_eq
      (by fin_cases a <;> simp [threeRow4, threeCell, threeFourMiddle] <;> norm_num)
    simp only [f, along_threeFour_low (z := 1) (by norm_num)]
    fin_cases a <;> simp [threeRow4, threeCell, threeFourSpot] <;> norm_num

include hseen in
/-- **The row above the coupon of cell `2`.** -/
theorem isRowOf_three5 : h.drawing.IsRowOf (columnLevel (threeLevel 5))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow5)) := by
  rw [show threeLevel 5 = 11 / 5 from rfl]
  refine isRowOf_three hrun h hseen threeRow5 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow5 a).IsValid by decide) a) (n := 5)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow5 (l := 5) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f := fun a => (hu a).plane_eq
      (by fin_cases a <;> simp [threeRow5, threeCell, threeFourMiddle] <;> norm_num)
    simp only [f, along_threeFour_low (z := 11 / 5) (by norm_num)]
    fin_cases a <;> simp [threeRow5, threeCell, threeFourSpot] <;> norm_num

include hseen in
/-- **The row after the crossing of the third gap.** -/
theorem isRowOf_three6 : h.drawing.IsRowOf (columnLevel (threeLevel 6))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow6)) := by
  rw [show threeLevel 6 = 29 / 10 from rfl]
  refine isRowOf_three hrun h hseen threeRow6 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow6 a).IsValid by decide) a) (n := 6)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow6 (l := 6) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f := fun a => (hu a).plane_eq
      (by fin_cases a <;> simp [threeRow6, threeCell, threeFourMiddle] <;> norm_num)
    simp only [f, along_threeFour_mid (z := 29 / 10) (by norm_num) (by norm_num)]
    fin_cases a <;> simp [threeRow6, threeCell, threeFourSpot] <;> norm_num

include hseen in
/-- **The row before the crossing under cell `1`.** -/
theorem isRowOf_three7 : h.drawing.IsRowOf (columnLevel (threeLevel 7))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow7)) := by
  rw [show threeLevel 7 = 7 / 2 - 33 / 10000 from rfl]
  refine isRowOf_three hrun h hseen threeRow7 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow7 a).IsValid by decide) a) (n := 7)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow7 (l := 7) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f₄ := (hu 4).plane_eq
      (by simp [threeRow7, threeCell, threeFourMiddle]; norm_num [abs_of_pos, abs_of_neg])
    have f₀ := along_threeBand (threeRow7 0) (z := 7 / 2 - 33 / 10000)
      (by simp [threeRow7, threeCell, threeFourMiddle]; norm_num) (u 0)
    have f₁ := along_threeBand (threeRow7 1) (z := 7 / 2 - 33 / 10000)
      (by simp [threeRow7, threeCell, threeFourMiddle]; norm_num) (u 1)
    have f₂ := along_threeBand (threeRow7 2) (z := 7 / 2 - 33 / 10000)
      (by simp [threeRow7, threeCell, threeFourMiddle]; norm_num) (u 2)
    have f₃ := along_threeBand (threeRow7 3) (z := 7 / 2 - 33 / 10000)
      (by simp [threeRow7, threeCell, threeFourMiddle]; norm_num) (u 3)
    have b₁ := IsAt.offset_lt (t := 1) (j := 3) rfl (hu 0) (hu 1)
    have b₂ := IsAt.offset_lt_self hrun (t := 1) (j := 3) rfl rfl (hu 1) (hu 2)
      (by simp [threeCell, threeFourUp, threeFourMiddle, threeFourLoop, outward]; norm_num)
    have b₃ := IsAt.offset_lt_crossing_one hrun (hu 2) (by norm_num)
    have b₄ := (hu 3).offset_past hrun rfl
      (by simp [threeRow7, threeCell, threeFourUp, threeFourMiddle, outward]; norm_num)
    simp only [threeRow7, Matrix.cons_val] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄
    simp [threeCell, threeFourOffset, threeFourSpot] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄
    fin_cases a <;> simp [threeRow7] <;> (try simp only [f₀, f₁, f₂, f₃]) <;>
      first
        | linarith
        | (rw [f₄, along_threeFour_top (by norm_num)]
           linarith)

include hseen in
/-- **The row below the coupon of cell `1`.** -/
theorem isRowOf_three8 : h.drawing.IsRowOf (columnLevel (threeLevel 8))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow8)) := by
  rw [show threeLevel 8 = 7 / 2 - 1 / 1000 from rfl]
  refine isRowOf_three hrun h hseen threeRow8 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow8 a).IsValid by decide) a) (n := 8)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow8 (l := 8) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f₄ := (hu 4).plane_eq
      (by simp [threeRow8, threeCell, threeFourMiddle]; norm_num [abs_of_pos, abs_of_neg])
    have f₀ := along_threeBand (threeRow8 0) (z := 7 / 2 - 1 / 1000)
      (by simp [threeRow8, threeCell, threeFourMiddle]; norm_num) (u 0)
    have f₁ := along_threeBand (threeRow8 1) (z := 7 / 2 - 1 / 1000)
      (by simp [threeRow8, threeCell, threeFourMiddle]; norm_num) (u 1)
    have f₂ := along_threeBand (threeRow8 2) (z := 7 / 2 - 1 / 1000)
      (by simp [threeRow8, threeCell, threeFourMiddle]; norm_num) (u 2)
    have f₃ := along_threeBand (threeRow8 3) (z := 7 / 2 - 1 / 1000)
      (by simp [threeRow8, threeCell, threeFourMiddle]; norm_num) (u 3)
    have b₁ := IsAt.offset_lt (t := 1) (j := 3) rfl (hu 0) (hu 1)
    have b₂ := IsAt.offset_le_sample_one hrun (hu 1) (by norm_num)
    have b₃ := (hu 2).offset_past hrun rfl
      (by simp [threeRow8, threeCell, threeFourUp, threeFourMiddle, outward])
    have b₄ := (hu 3).offset_second hrun rfl rfl
      (by simp [threeRow8, threeCell, threeFourUp, threeFourMiddle, outward]; norm_num)
    simp only [threeRow8, Matrix.cons_val] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄
    simp [threeCell, threeFourOffset, threeFourSpot] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄
    fin_cases a <;> simp [threeRow8] <;> (try simp only [f₀, f₁, f₂, f₃]) <;>
      first
        | linarith
        | (rw [f₄, along_threeFour_top (by norm_num)]
           linarith)

include hseen in
/-- **The row above the coupon of cell `1`.** -/
theorem isRowOf_three9 : h.drawing.IsRowOf (columnLevel (threeLevel 9))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow9)) := by
  rw [show threeLevel 9 = 7 / 2 + 1 / 1000 from rfl]
  refine isRowOf_three hrun h hseen threeRow9 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => crosses_span hrun h ((show ∀ a, (threeRow9 a).IsValid by decide) a) (n := 9)
      (by decide) (by decide) (by revert a; decide))
    (out_span threeRow9 (l := 9) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · have f₄ := (hu 4).plane_eq
      (by simp [threeRow9, threeCell, threeFourMiddle]; norm_num [abs_of_pos, abs_of_neg])
    have f₀ := along_threeBand (threeRow9 0) (z := 7 / 2 + 1 / 1000)
      (by simp [threeRow9, threeCell, threeFourMiddle]; norm_num) (u 0)
    have f₁ := along_threeBand (threeRow9 1) (z := 7 / 2 + 1 / 1000)
      (by simp [threeRow9, threeCell, threeFourMiddle]; norm_num) (u 1)
    have f₂ := along_threeBand (threeRow9 2) (z := 7 / 2 + 1 / 1000)
      (by simp [threeRow9, threeCell, threeFourMiddle]; norm_num) (u 2)
    have f₃ := along_threeBand (threeRow9 3) (z := 7 / 2 + 1 / 1000)
      (by simp [threeRow9, threeCell, threeFourMiddle]; norm_num) (u 3)
    have b₁ := IsAt.offset_lt (t := 1) (j := 0) rfl (hu 0) (hu 1)
    have b₂ := IsAt.offset_lt_self hrun (t := 1) (j := 0) rfl rfl (hu 1) (hu 2)
      (by simp [threeCell, threeFourUp, threeFourMiddle, threeFourLoop, outward]; norm_num)
    have b₃ := (hu 2).offset_second hrun rfl rfl
      (by simp [threeRow9, threeCell, threeFourUp, threeFourMiddle, outward]; norm_num)
    have b₄ := (hu 3).offset_past hrun rfl
      (by simp [threeRow9, threeCell, threeFourUp, threeFourMiddle, outward])
    simp only [threeRow9, Matrix.cons_val] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄
    simp [threeCell, threeFourOffset, threeFourSpot] at f₀ f₁ f₂ f₃ f₄ b₁ b₂ b₃ b₄
    fin_cases a <;> simp [threeRow9] <;> (try simp only [f₀, f₁, f₂, f₃]) <;>
      first
        | linarith
        | (rw [f₄, along_threeFour_top (by norm_num)]
           linarith)

include hseen in
/-- **The top row.** -/
theorem isRowOf_three10 : h.drawing.IsRowOf (columnLevel (threeLevel 10))
    (tiltBranch threeFour_places_mem isCoreTilt_threeFourPlan isSteep_threeFourPlan hrun h ∘
      (threeBranch ∘ threeRow10)) := by
  rw [show threeLevel 10 = 15 / 4 from rfl]
  refine isRowOf_three hrun h hseen threeRow10 (by decide) ⟨by norm_num, by norm_num⟩
    (fun a => ?_) (out_span threeRow10 (l := 10) (by decide))
    fun u hu => Fin.strictMono_iff_lt_succ.2 fun a => ?_
  · fin_cases a <;> refine crosses_three_cut hrun h (by decide) (by decide) (by decide) ?_ <;>
      simp [threeRow10, threeCell, threeFourEnd]
  · have f := fun a => (hu a).plane_eq
      (by fin_cases a <;> simp [threeRow10, threeCell, threeFourMiddle] <;> norm_num)
    simp only [f, along_threeFour_top (z := 15 / 4) (by norm_num)]
    fin_cases a <;> simp [threeRow10, threeCell, threeFourSpot] <;> norm_num

end DefectTQFT.MoveBall

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedMeet
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedRows

/-!
# The slabs of staged legs

Staged legs between spectators are a germ of a picture up to the height above all stages.  A slab
between two levels of one side has the turns of that side at the stages between them as its only
horizontal points, and two branches keep their order across it unless their lines exchange it at
an even stage between the levels.

## Main definitions

* `RibbonGraphB.Diagram.StagedGerm`: staged legs between spectators.
* `RibbonGraphB.Diagram.StagedGerm.toGerm`: their germ.
* `RibbonGraphB.Diagram.StagedGerm.Reversed`: two lines that exchange their order at a stage.

## Main results

* `RibbonGraphB.Diagram.StagedGerm.isRow`: rows from the tables.
* `RibbonGraphB.Diagram.StagedGerm.deriv_end_ne_zero`, `deriv_end_ne_zero_middle`: slabs without
  turns.
* `RibbonGraphB.Diagram.StagedGerm.joins`: a turn in its slab.
* `RibbonGraphB.Diagram.StagedGerm.leftOn_slab`: order kept across a slab.
* `RibbonGraphB.Diagram.StagedGerm.front_iff`: who is in front at a crossing.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open RibbonGraphB.ScreenShear
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- Two lines exchange their order at the stage `i`. -/
def Reversed (g : ℕ → ℝ × ℝ) (v v' : ℝ × ℝ × ℝ) (i : ℕ) : Prop :=
  0 < kept i (state g v i) * kept i (state g v' i) ∧
    ((slopes g v i).1 - (slopes g v' i).1) * ((slopes g v i).2 - (slopes g v' i).2) < 0

/-- **Staged legs between spectators** up to the height above all stages, seen without double
points except where two lines exchange their order. -/
structure StagedGerm (D : Diagram A B) extends StagedPlaces D where
  start_pos : 0 < start
  /-- The spectators on the left, from left to right. -/
  left : List D.Branch
  /-- The spectators on the right, from left to right. -/
  right' : List D.Branch
  covered : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
    (D.strand r t).2.2 ∈ Icc (toStagedPlaces.rowHeight false 0) (toStagedPlaces.rowHeight true 0) →
      (∃ β ∈ left ++ right', β.ribbon = r ∧ t ∈ Icc β.start β.stop) ∨
        ∃ j, r = (leg j).ribbon ∧ (t ∈ Icc (core j).start (core j).stop ∨
          ∃ u ∈ Icc start (stop j), (leg j).time u = t)
  through : ∀ β ∈ left ++ right', β.bottom < toStagedPlaces.rowHeight false 0 ∧
    toStagedPlaces.rowHeight true 0 < β.top
  ordered : (left ++ right').Pairwise (Branch.LeftOn
    (Icc (toStagedPlaces.rowHeight false 0) (toStagedPlaces.rowHeight true 0)))
  left_lt : ∀ β ∈ left, ∀ j, β.LeftOn
      (Icc (toStagedPlaces.rowHeight false 0) (toStagedPlaces.rowHeight true 0)) (core j) ∧
    ∀ t ∈ Icc β.start β.stop, ∀ u ∈ Icc start (stop j),
      β.height t ∈ Icc (toStagedPlaces.rowHeight false 0) (toStagedPlaces.rowHeight true 0) →
        (D.strand (leg j).ribbon ((leg j).time u)).2.2 = β.height t →
          (D.strand β.ribbon t).2.1 < (D.strand (leg j).ribbon ((leg j).time u)).2.1
  lt_right : ∀ β ∈ right', ∀ j, (core j).LeftOn
      (Icc (toStagedPlaces.rowHeight false 0) (toStagedPlaces.rowHeight true 0)) β ∧
    ∀ t ∈ Icc β.start β.stop, ∀ u ∈ Icc start (stop j),
      β.height t ∈ Icc (toStagedPlaces.rowHeight false 0) (toStagedPlaces.rowHeight true 0) →
        (D.strand (leg j).ribbon ((leg j).time u)).2.2 = β.height t →
          (D.strand (leg j).ribbon ((leg j).time u)).2.1 < (D.strand β.ribbon t).2.1
  injective : ∀ j, InjOn (fun s => (staged forms ratio range 1 (s • line j)).2)
    (Icc start (stop j))
  meet : ∀ j j', j ≠ j' → ∀ s ∈ Icc start (stop j), ∀ s' ∈ Icc start (stop j'),
    (staged forms ratio range 1 (s • line j)).2 = (staged forms ratio range 1 (s' • line j')).2 →
      ∃ i < 4, Reversed forms (line j) (line j') i ∧
        s * kept i (state forms (line j) i) = s' * kept i (state forms (line j') i) ∧
        (i % 2 = 0 → toStagedPlaces.level (i + 1) < |(staged forms ratio range 1 (s • line j)).2.2|
          ∧ |(staged forms ratio range 1 (s • line j)).2.2| < toStagedPlaces.level i)
  depth_lt : ∀ j j', ∀ s ∈ Icc start (stop j), ∀ s' ∈ Icc start (stop j'),
    (staged forms ratio range 1 (s • line j)).2 = (staged forms ratio range 1 (s' • line j')).2 →
      ((D.strand (leg j).ribbon ((leg j).time s)).1 <
        (D.strand (leg j').ribbon ((leg j').time s')).1 ↔ s * (line j).1 < s' * (line j').1)
  core_deriv : ∀ j, (deriv (D.strand (core j).ribbon)
    (if (leg j).forward then (core j).start else (core j).stop)).2.2 ≠ 0

namespace StagedGerm

variable {D : Diagram A B} (G : StagedGerm D)

/-- The branches of the legs. -/
abbrev Index : Type :=
  {p : Fin 4 × Fin 3 // G.IsSegment p}

/-- The band of the germ. -/
abbrev band : Set ℝ :=
  Icc (G.rowHeight false 0) (G.rowHeight true 0)

/-- The end at the coupon of the branch from the coupon. -/
def couponEnd (j : Fin 4) : ℝ :=
  if (G.leg j).forward then (G.core j).start else (G.core j).stop

theorem segBranch_ribbon (p : Fin 4 × Fin 3) :
    (G.segBranch p).ribbon = (G.leg p.1).ribbon := by
  unfold StagedLegs.segBranch
  split_ifs
  exacts [G.core_ribbon p.1, rfl, rfl]

/-- The times of a branch. -/
theorem mem_segBranch {p : Fin 4 × Fin 3} {t : ℝ}
    (ht : t ∈ Icc (G.segBranch p).start (G.segBranch p).stop) :
    (p.2 = 0 ∧ t ∈ Icc (G.core p.1).start (G.core p.1).stop) ∨
      ∃ u ∈ Icc (G.segStart p) (G.segEnd p), (G.leg p.1).time u = t := by
  have h : t ∈ Icc (G.stretch p).start (G.stretch p).stop →
      ∃ u ∈ Icc (G.segStart p) (G.segEnd p), (G.leg p.1).time u = t := fun h =>
    (FollowsCurve.mem_branch_iff _).1 h
  unfold StagedLegs.segBranch at ht
  split_ifs at ht with h₀ hf
  · exact (Branch.mem_glue_iff.1 ht).imp (fun a => ⟨h₀, a⟩) h
  · exact ((Branch.mem_glue_iff.1 ht).imp h fun a => ⟨h₀, a⟩).symm
  · exact Or.inr (h ht)

/-- The ends of a branch: the coupon, turns, and the last parameter. -/
theorem segBranch_end {p : Fin 4 × Fin 3} (hp : G.IsSegment p) {t : ℝ}
    (ht : t = (G.segBranch p).start ∨ t = (G.segBranch p).stop) :
    p.2 = 0 ∧ t = G.couponEnd p.1 ∨
      (∃ i, Turns G.forms (G.line p.1) i ∧ t = (G.leg p.1).time (G.turnTime p.1 i)) ∨
        t = (G.leg p.1).time (G.stop p.1) := by
  obtain ⟨j, m⟩ := p
  have he : t = (G.leg j).time (G.segEnd (j, m)) →
      (∃ i, Turns G.forms (G.line j) i ∧ t = (G.leg j).time (G.turnTime j i)) ∨
        t = (G.leg j).time (G.stop j) := by
    intro h
    have h3 := G.turns_three_iff j
    have h1 := G.turns_one_iff j
    fin_cases m <;> simp only [StagedLegs.segEnd] at h
    · split_ifs at h with a b
      exacts [Or.inl ⟨3, h3.2 a, h⟩, Or.inl ⟨1, h1.2 b, h⟩, Or.inr h]
    · split_ifs at h with b
      exacts [Or.inl ⟨1, h1.2 b, h⟩, Or.inr h]
    · exact Or.inr h
  by_cases h₀ : m = 0
  · subst h₀
    have hc : t = G.couponEnd j ∨ t = (G.leg j).time (G.segEnd (j, 0)) := by
      cases hf : (G.leg j).forward <;>
        simp [StagedLegs.segBranch, hf, Branch.glue, StagedLegs.stretch, FollowsCurve.branch,
          couponEnd] at ht ⊢ <;> tauto
    rcases hc with hc | hc
    exacts [Or.inl ⟨rfl, hc⟩, Or.inr (he hc)]
  · have hc : t = (G.leg j).time (G.segStart (j, m)) ∨
        t = (G.leg j).time (G.segEnd (j, m)) := by
      cases hf : (G.leg j).forward <;>
        simp [StagedLegs.segBranch, h₀, hf, StagedLegs.stretch, FollowsCurve.branch] at ht ⊢ <;>
        tauto
    rcases hc with hc | hc
    · refine Or.inr (Or.inl ?_)
      rcases hp with h | ⟨h, a⟩ | ⟨h, a⟩
      · exact absurd h h₀
      · dsimp only at h; subst h
        exact ⟨3, (G.turns_three_iff j).2 a, hc⟩
      · dsimp only at h; subst h
        exact ⟨1, (G.turns_one_iff j).2 a, hc⟩
    · exact Or.inr (he hc)

/-- The scaled height at a parameter. -/
theorem height_time {j : Fin 4} {u : ℝ} (hu : u ∈ Icc G.start (G.stop j)) :
    (D.strand (G.leg j).ribbon ((G.leg j).time u)).2.2 =
      G.centre.2 + G.scale.2 * G.curveHeight j u := by
  have h := (G.leg j).height_eq hu
  rwa [G.scale_leg, G.centre_leg] at h

theorem mem_time (j : Fin 4) {i : ℕ} (hi : Turns G.forms (G.line j) i) :
    G.turnTime j i ∈ Ioo G.start (G.stop j) := by
  have h₃ := G.start_lt_three j
  have h₁ := G.three_lt_one j
  have h₀ := G.one_lt_stop j
  obtain rfl | rfl : i = 1 ∨ i = 3 := by have := hi.1; have := hi.2.1; omega
  all_goals constructor <;> linarith

/-- The side of a turn. -/
def turnSide (j : Fin 4) (i : ℕ) : Bool :=
  if i = 3 then G.up j 0 else G.up j 1

theorem endsAt_turnTime (j : Fin 4) {i : ℕ} (hi : Turns G.forms (G.line j) i) :
    G.EndsAt (G.curveHeight j (G.turnTime j i)) (G.turnSide j i, i + 1) := by
  obtain rfl | rfl : i = 1 ∨ i = 3 := by have := hi.1; have := hi.2.1; omega
  · exact (G.endsAt_turn j).2 ((G.turns_one_iff j).1 hi)
  · exact (G.endsAt_turn j).1 ((G.turns_three_iff j).1 hi)

/-- A value has one direction. -/
theorem eq_of_outward {x : ℝ} {b c : Bool} (hb : 0 < outward b * x) (hc : 0 < outward c * x) :
    b = c :=
  of_not_not fun hne => (mul_self_nonneg x).not_gt ((StagedLegs.mul_neg_iff_ne hb hc).2 hne)

/-- Levels of one sign. -/
theorem mem_uIcc_level {σ : Bool} {n n' : ℕ} (h : n' ≤ n) {x : ℝ}
    (hx : x ∈ uIcc (G.levelHeight σ n) (G.levelHeight σ n')) :
    0 < outward σ * x ∧ G.level n ≤ |x| ∧ |x| ≤ G.level n' := by
  have hle := G.level_anti h
  have hpos := G.level_pos n
  cases σ <;> simp only [StagedPlaces.levelHeight, outward, Bool.false_eq_true, if_false, if_true,
    neg_one_mul, one_mul] at hx ⊢
  · rw [uIcc_of_ge (neg_le_neg hle), mem_Icc] at hx
    rw [abs_of_neg (by linarith)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [uIcc_of_le hle, mem_Icc] at hx
    rw [abs_of_pos (by linarith)]
    exact ⟨by linarith, hx.1, hx.2⟩

/-- A slab between two levels of one side, scaled. -/
theorem mem_slab_iff {σ : Bool} {n n' : ℕ} {x : ℝ} :
    G.centre.2 + G.scale.2 * x ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n') ↔
      x ∈ uIcc (G.levelHeight σ n) (G.levelHeight σ n') := by
  rw [show uIcc (G.rowHeight σ n) (G.rowHeight σ n') =
    (fun y => G.centre.2 + G.scale.2 * y) '' uIcc (G.levelHeight σ n) (G.levelHeight σ n') by
      rw [← image_image (g := fun y => G.centre.2 + y), image_const_mul_uIcc,
        image_const_add_uIcc]
      rfl]
  exact ((add_right_injective _).comp (mul_right_injective₀ G.scale_pos.ne')).mem_set_image

/-- An end in a slab of one side is a turn of that side at a stage between its levels. -/
theorem exists_turn_of_end {p : Fin 4 × Fin 3} (hp : G.IsSegment p) {σ : Bool} {n n' : ℕ}
    (hn : n ≤ 4) (h : n' ≤ n) {t : ℝ}
    (ht : t = (G.segBranch p).start ∨ t = (G.segBranch p).stop)
    (hm : (G.segBranch p).height t ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n')) :
    ∃ i, Turns G.forms (G.line p.1) i ∧ t = (G.leg p.1).time (G.turnTime p.1 i) ∧
      G.turnSide p.1 i = σ ∧ n' < i + 1 ∧ i + 1 ≤ n := by
  rw [Branch.height, G.segBranch_ribbon] at hm
  rcases G.segBranch_end hp ht with ⟨-, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
  · exfalso
    have hc := G.core_small p.1 (G.couponEnd p.1) (by
      unfold couponEnd; split_ifs <;> simp [(G.core p.1).start_lt_stop.le])
    rw [Branch.height, G.core_ribbon] at hc
    rw [show (D.strand (G.leg p.1).ribbon (G.couponEnd p.1)).2.2 = G.centre.2 + G.scale.2 *
      (((D.strand (G.leg p.1).ribbon (G.couponEnd p.1)).2.2 - G.centre.2) / G.scale.2) by
        rw [mul_div_cancel₀ _ G.scale_pos.ne']; ring, mem_slab_iff] at hm
    have h' := (G.mem_uIcc_level h hm).2.1
    rw [abs_div, abs_of_pos G.scale_pos, le_div_iff₀ G.scale_pos] at h'
    have h4 : (stage G.forms G.ratio G.range 3).width / G.ratio ≤ G.level n := G.level_anti hn
    nlinarith [G.scale_pos]
  · rw [G.height_time (Ioo_subset_Icc_self (G.mem_time p.1 hi)), mem_slab_iff] at hm
    obtain ⟨hs, hlo, hhi⟩ := G.mem_uIcc_level h hm
    have e := G.endsAt_turnTime p.1 hi
    have hi4 := hi.2.1
    refine ⟨i, hi, rfl, eq_of_outward (e.sign (show i + 1 < 5 by omega)) hs, ?_, ?_⟩
    · by_contra hc
      exact ((e.above n' (not_lt.1 hc) (h.trans hn)).trans_le hhi).false
    · by_contra hc
      exact ((e.below n (not_le.1 hc) hn).trans_le hlo).false
  · exfalso
    have hlt : G.start ≤ G.stop p.1 :=
      ((G.start_lt_three p.1).trans (G.three_lt_one p.1)).trans (G.one_lt_stop p.1) |>.le
    rw [G.height_time (right_mem_Icc.2 hlt), mem_slab_iff] at hm
    exact (((G.endsAt_stop p.1).above n' (Nat.zero_le _) (h.trans hn)).trans_le
      (G.mem_uIcc_level h hm).2.2).false

/-- **The germ.** -/
def toGerm : Germ D (G.rowHeight false 0) (G.rowHeight true 0) G.Index where
  branch p := G.segBranch p.1
  left := G.left
  right := G.right'
  through := G.through
  ordered := G.ordered
  covered r t ht hz := by
    rcases G.covered r t ht hz with ⟨β, hβ, hr, hm⟩ | ⟨j, rfl, hm⟩
    · exact ⟨β, Or.inl hβ, hr, hm⟩
    rcases hm with hm | ⟨u, hu, rfl⟩
    · refine ⟨_, Or.inr ⟨⟨(j, 0), Or.inl rfl⟩, rfl⟩, G.segBranch_ribbon _, ?_⟩
      simp only [StagedLegs.segBranch, dif_pos]
      split_ifs
      exacts [Branch.mem_glue_iff.2 (Or.inl hm), Branch.mem_glue_iff.2 (Or.inr hm)]
    -- the stretches cover the parameters
    obtain ⟨m, hm, hu'⟩ : ∃ m, G.IsSegment (j, m) ∧
        u ∈ Icc (G.segStart (j, m)) (G.segEnd (j, m)) := by
      by_cases h₃ : G.up j 0 ≠ G.up j 1 <;> by_cases h₁ : G.up j 1 ≠ G.up j 2
      · rcases le_total u (G.turnTime j 3) with a | a
        · exact ⟨0, Or.inl rfl, hu.1, by simp [StagedLegs.segEnd, h₃, a]⟩
        rcases le_total u (G.turnTime j 1) with b | b
        · exact ⟨1, Or.inr (Or.inl ⟨rfl, h₃⟩), a, by simp [StagedLegs.segEnd, h₁, b]⟩
        · exact ⟨2, Or.inr (Or.inr ⟨rfl, h₁⟩), b, hu.2⟩
      · rcases le_total u (G.turnTime j 3) with a | a
        · exact ⟨0, Or.inl rfl, hu.1, by simp [StagedLegs.segEnd, h₃, a]⟩
        · exact ⟨1, Or.inr (Or.inl ⟨rfl, h₃⟩), a, by simp [StagedLegs.segEnd, h₁, hu.2]⟩
      · rcases le_total u (G.turnTime j 1) with b | b
        · exact ⟨0, Or.inl rfl, hu.1, by simp [StagedLegs.segEnd, h₃, h₁, b]⟩
        · exact ⟨2, Or.inr (Or.inr ⟨rfl, h₁⟩), b, hu.2⟩
      · exact ⟨0, Or.inl rfl, hu.1, by simp [StagedLegs.segEnd, h₃, h₁, hu.2]⟩
    have ht' : (G.leg j).time u ∈ Icc (G.stretch (j, m)).start (G.stretch (j, m)).stop :=
      (FollowsCurve.mem_branch_iff _).2 ⟨u, hu', rfl⟩
    refine ⟨_, Or.inr ⟨⟨(j, m), hm⟩, rfl⟩, G.segBranch_ribbon _, ?_⟩
    by_cases h₀ : m = 0 <;> cases hf : (G.leg j).forward <;>
      simp only [StagedLegs.segBranch, h₀, hf, dite_true, dite_false, Bool.false_eq_true] at * <;>
      first
        | exact ht'
        | exact Branch.mem_glue_iff.2 (Or.inr ht')
        | exact Branch.mem_glue_iff.2 (Or.inl ht')
  left_lt β hβ := fun ⟨p, _⟩ t ht t' ht' hm e => by
    simp only [G.segBranch_ribbon, Branch.height] at e ⊢
    rcases G.mem_segBranch ht' with ⟨-, h⟩ | ⟨u, hu, rfl⟩
    · have := (G.left_lt β hβ p.1).1 t ht t' h hm (by rwa [Branch.height, G.core_ribbon])
      rwa [G.core_ribbon] at this
    · exact (G.left_lt β hβ p.1).2 t ht u (G.segment_subset p hu) hm e
  lt_right β hβ := fun ⟨p, _⟩ t ht t' ht' hm e => by
    simp only [G.segBranch_ribbon, Branch.height] at hm e ⊢
    rcases G.mem_segBranch ht with ⟨-, h⟩ | ⟨u, hu, rfl⟩
    · have := (G.lt_right β hβ p.1).1 t h t' ht' (by rwa [Branch.height, G.core_ribbon])
        (by rwa [Branch.height, Branch.height, G.core_ribbon])
      rwa [G.core_ribbon] at this
    · exact (G.lt_right β hβ p.1).2 t' ht' u (G.segment_subset p hu) (by rwa [Branch.height, e])
        e.symm

theorem rowHeight_mem (σ : Bool) (n : ℕ) : G.rowHeight σ n ∈ G.band := by
  have h := G.level_anti (Nat.zero_le n)
  have := G.level_pos n
  have hs := G.scale_pos
  cases σ <;> simp only [band, StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward,
    Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul, mem_Icc] <;>
    constructor <;> nlinarith

/-- **A row of the germ** from the tables. -/
theorem isRow (σ : Bool) {n : ℕ} (hn : n ≤ 4) (es : List G.Index)
    (hmem : ∀ p, p ∈ es ↔ reachesLevel (G.up p.1.1) σ n p.1.2 = true)
    (hord : es.Pairwise fun p q =>
      outerRank (G.right p.1.1) n p.1.2 < outerRank (G.right q.1.1) n q.1.2 ∨
        outerRank (G.right p.1.1) n p.1.2 = 0 ∧ outerRank (G.right q.1.1) n q.1.2 = 0 ∧
          (state G.forms (G.line p.1.1) n).2.1 / |(state G.forms (G.line p.1.1) n).2.2| <
            (state G.forms (G.line q.1.1) n).2.1 / |(state G.forms (G.line q.1.1) n).2.2|) :
    G.toGerm.IsRow (G.rowHeight σ n) es where
  mem := G.rowHeight_mem σ n
  crosses p hp := G.crosses_segBranch p.2 σ hn ((hmem p).1 hp)
  off p hp := G.off_segBranch p.2 σ hn (Bool.eq_false_iff.2 fun h => hp ((hmem p).2 h))
  ordered := hord.imp fun {p q} h => G.leftOn_segBranch p.2 q.2 σ hn h

/-- **A slab of one side without turns** has no horizontal point. -/
theorem deriv_end_ne_zero {σ : Bool} {n n' : ℕ} (hn : n ≤ 4) (h : n' ≤ n)
    (hno : ∀ j i, Turns G.forms (G.line j) i → n' < i + 1 → i + 1 ≤ n → G.turnSide j i ≠ σ)
    (p : G.Index) (t : ℝ)
    (ht : t = (G.toGerm.branch p).start ∨ t = (G.toGerm.branch p).stop)
    (hm : (G.toGerm.branch p).height t ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n')) :
    (deriv (D.strand (G.toGerm.branch p).ribbon) t).2.2 ≠ 0 := by
  obtain ⟨i, hi, -, hs, h₁, h₂⟩ := G.exists_turn_of_end p.2 hn h ht hm
  exact absurd hs (hno p.1.1 i hi h₁ h₂)

/-- **The slab about the middle**, inside all turns, has no horizontal point. -/
theorem deriv_end_ne_zero_middle {n : ℕ} (hn : n ≤ 4)
    (hno : ∀ j i, Turns G.forms (G.line j) i → i + 1 ≤ n)
    (p : G.Index) (t : ℝ)
    (ht : t = (G.toGerm.branch p).start ∨ t = (G.toGerm.branch p).stop)
    (hm : (G.toGerm.branch p).height t ∈ Icc (G.rowHeight false n) (G.rowHeight true n)) :
    (deriv (D.strand (G.toGerm.branch p).ribbon) t).2.2 ≠ 0 := by
  change (deriv (D.strand (G.segBranch p.1).ribbon) t).2.2 ≠ 0
  rw [G.segBranch_ribbon]
  have key : ∀ x, G.centre.2 + G.scale.2 * x ∈ Icc (G.rowHeight false n) (G.rowHeight true n) →
      |x| ≤ G.level n := fun x hx => by
    simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
      if_false, if_true, neg_one_mul, one_mul, mem_Icc, add_le_add_iff_left,
      mul_le_mul_iff_right₀ G.scale_pos] at hx
    exact abs_le.2 hx
  rw [Branch.height] at hm
  change (D.strand (G.segBranch p.1).ribbon t).2.2 ∈ _ at hm
  rw [G.segBranch_ribbon] at hm
  rcases G.segBranch_end p.2 ht with ⟨-, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
  · rw [← G.core_ribbon]
    exact G.core_deriv p.1.1
  · rw [G.height_time (Ioo_subset_Icc_self (G.mem_time _ hi))] at hm
    exact absurd (((G.endsAt_turnTime _ hi).above n (hno _ i hi) hn).trans_le (key _ hm))
      (lt_irrefl _)
  · have hlt : G.start ≤ G.stop p.1.1 :=
      ((G.start_lt_three _).trans (G.three_lt_one _)).trans (G.one_lt_stop _) |>.le
    rw [G.height_time (right_mem_Icc.2 hlt)] at hm
    exact absurd (((G.endsAt_stop _).above n (Nat.zero_le _) hn).trans_le (key _ hm))
      (lt_irrefl _)

/-- The branches before and after a turn. -/
def beforeTurn (j : Fin 4) (i : ℕ) : Fin 4 × Fin 3 :=
  (j, if i = 1 ∧ G.up j 0 ≠ G.up j 1 then 1 else 0)

/-- The branch after a turn. -/
def afterTurn (j : Fin 4) (i : ℕ) : Fin 4 × Fin 3 :=
  (j, if i = 3 then 1 else 2)

/-- **A turn in its slab** is the join of the branches before and after it. -/
theorem joins {σ : Bool} {n n' : ℕ} (hn : n ≤ 4) (h : n' ≤ n) {j : Fin 4} {i : ℕ}
    (hi : Turns G.forms (G.line j) i) (hσ : G.turnSide j i = σ) (h₁ : n' < i + 1)
    (h₂ : i + 1 ≤ n)
    (honly : ∀ j' i', Turns G.forms (G.line j') i' → n' < i' + 1 → i' + 1 ≤ n →
      G.turnSide j' i' = σ → j' = j ∧ i' = i)
    {p q : G.Index} (hpq : p.1 = G.beforeTurn j i ∧ q.1 = afterTurn j i ∨
      q.1 = G.beforeTurn j i ∧ p.1 = afterTurn j i) {z z' : ℝ} (hz : z < z')
    (hzz : uIcc (G.rowHeight σ n) (G.rowHeight σ n') = Icc z z') :
    G.toGerm.Joins z z' p q ((G.leg j).time (G.turnTime j i)) := by
  have hu := G.mem_time j hi
  have hmem : ∀ r : G.Index, r.1 = G.beforeTurn j i ∨ r.1 = afterTurn j i →
      (G.toGerm.branch r).ribbon = (G.leg j).ribbon ∧ (G.leg j).time (G.turnTime j i) ∈
        Icc (G.toGerm.branch r).start (G.toGerm.branch r).stop := by
    intro r hr
    have hseg : ∀ m : Fin 3, (G.segStart (j, m) = G.turnTime j i ∨
        G.segEnd (j, m) = G.turnTime j i) → (G.segBranch (j, m)).ribbon = (G.leg j).ribbon ∧
        (G.leg j).time (G.turnTime j i) ∈
          Icc (G.segBranch (j, m)).start (G.segBranch (j, m)).stop := by
      intro m hm
      refine ⟨G.segBranch_ribbon _, ?_⟩
      have hu' : G.turnTime j i ∈ Icc (G.segStart (j, m)) (G.segEnd (j, m)) := by
        have := (G.segStart_lt_segEnd (j, m)).le
        rcases hm with hm | hm <;> rw [← hm] <;> simp [this]
      have ht := (FollowsCurve.mem_branch_iff (G.leg j) (hab := G.segStart_lt_segEnd (j, m))
        (h := G.segment_subset (j, m)) (up := G.up j m)
        (hup := fun _ hs => G.deriv_segment hs)).2 ⟨_, hu', rfl⟩
      unfold StagedLegs.segBranch
      split_ifs
      exacts [Branch.mem_glue_iff.2 (Or.inr ht), Branch.mem_glue_iff.2 (Or.inl ht), ht]
    obtain ⟨r, hr'⟩ := r
    rcases hr with rfl | rfl
    · refine hseg _ (Or.inr ?_)
      obtain rfl | rfl : i = 1 ∨ i = 3 := by have := hi.1; have := hi.2.1; omega
      · have := (G.turns_one_iff j).1 hi
        by_cases h₃ : G.up j 0 ≠ G.up j 1 <;> simp [StagedLegs.segEnd, h₃, this]
      · simp [StagedLegs.segEnd, (G.turns_three_iff j).1 hi]
    · refine hseg _ (Or.inl ?_)
      obtain rfl | rfl : i = 1 ∨ i = 3 := by have := hi.1; have := hi.2.1; omega
      all_goals simp [StagedLegs.segStart]
  obtain ⟨rp, mp⟩ := hmem p (hpq.elim (fun a => Or.inl a.1) fun a => Or.inr a.2)
  obtain ⟨rq, mq⟩ := hmem q (hpq.elim (fun a => Or.inr a.2) fun a => Or.inl a.1)
  have hE := G.endsAt_turnTime j hi
  have hmI : G.centre.2 + G.scale.2 * G.curveHeight j (G.turnTime j i) ∈ Ioo z z' := by
    have hi4 := hi.2.1
    have hs := hE.sign (show i + 1 < 5 by omega)
    have ha := hE.above n h₂ hn
    have hb := hE.below n' h₁ (by omega)
    rw [hσ] at hs
    have hl := G.level_pos n
    have hI : G.curveHeight j (G.turnTime j i) ∈ uIcc (G.levelHeight σ n) (G.levelHeight σ n') ∧
        G.curveHeight j (G.turnTime j i) ≠ G.levelHeight σ n ∧
        G.curveHeight j (G.turnTime j i) ≠ G.levelHeight σ n' := by
      cases σ <;> simp [StagedPlaces.levelHeight, outward] at hs ⊢
      · rw [abs_of_neg hs] at ha hb
        rw [uIcc_of_ge (by linarith), mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, by intro e; linarith, by intro e; linarith⟩
      · rw [abs_of_pos hs] at ha hb
        rw [uIcc_of_le (by linarith), mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, by intro e; linarith, by intro e; linarith⟩
    have hm := G.mem_slab_iff.2 hI.1
    rw [hzz] at hm
    have hzz' : ({G.rowHeight σ n, G.rowHeight σ n'} : Set ℝ) = {z, z'} := by
      rcases le_total (G.rowHeight σ n) (G.rowHeight σ n') with a | a
      · rw [uIcc_of_le a] at hzz
        obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff a).1 hzz
        rfl
      · rw [uIcc_of_ge a] at hzz
        obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff a).1 hzz
        exact pair_comm _ _
    have hne : G.centre.2 + G.scale.2 * G.curveHeight j (G.turnTime j i) ∉
        ({z, z'} : Set ℝ) := by
      rw [← hzz', mem_insert_iff, mem_singleton_iff, not_or, StagedPlaces.rowHeight,
        StagedPlaces.rowHeight, add_right_inj, add_right_inj, mul_right_inj' G.scale_pos.ne',
        mul_right_inj' G.scale_pos.ne']
      exact hI.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact ⟨lt_of_le_of_ne hm.1 (Ne.symm hne.1), lt_of_le_of_ne hm.2 hne.2⟩
  refine ⟨rp.trans rq.symm, mp, mq, ?_, ?_, fun k t hk hm h0 => ?_⟩
  · rw [Branch.height, rp, G.height_time (Ioo_subset_Icc_self hu)]
    exact hmI
  · have he : (G.toGerm.branch p).height = fun t => (D.strand (G.leg j).ribbon t).2.2 :=
      funext fun t => by rw [Branch.height, rp]
    rw [he]
    exact (G.leg j).iteratedDeriv_ne_zero (by rwa [interior_Icc])
      ((G.pass j).turn i hi).2.1 ((G.pass j).turn i hi).2.2.1
  · rw [← hzz] at hm
    obtain ⟨i', hi', rfl, hs', a, b⟩ := G.exists_turn_of_end k.2 hn h hk hm
    obtain ⟨hj, rfl⟩ := honly _ i' hi' a b hs'
    refine ⟨(G.segBranch_ribbon k.1).trans ?_, by rw [hj]⟩
    rw [hj, rp]

/-- The parameter of a time of a branch at a height between two levels. -/
theorem exists_param_slab {p : G.Index} {σ : Bool} {n n' : ℕ} (hn : n ≤ 4) (h : n' ≤ n) {t : ℝ}
    (ht : t ∈ Icc (G.toGerm.branch p).start (G.toGerm.branch p).stop)
    (hm : (G.toGerm.branch p).height t ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n')) :
    ∃ u ∈ Icc (G.segStart p.1) (G.segEnd p.1), (G.leg p.1.1).time u = t ∧
      (D.strand (G.toGerm.branch p).ribbon t).2 =
        (G.centre.1 + G.scale.1 * (G.curve p.1.1 u).1,
          G.centre.2 + G.scale.2 * (G.curve p.1.1 u).2) ∧
      G.level n ≤ |(G.curve p.1.1 u).2| ∧ |(G.curve p.1.1 u).2| ≤ G.level n' := by
  change t ∈ Icc (G.segBranch p.1).start (G.segBranch p.1).stop at ht
  change (D.strand (G.segBranch p.1).ribbon t).2.2 ∈ _ at hm
  change ∃ u, _ ∧ _ ∧ (D.strand (G.segBranch p.1).ribbon t).2 = _ ∧ _
  rw [G.segBranch_ribbon] at hm ⊢
  rcases G.mem_segBranch ht with ⟨-, hc⟩ | ⟨u, hu, rfl⟩
  · exfalso
    have hs := G.core_small p.1.1 t hc
    rw [Branch.height, G.core_ribbon] at hs
    rw [show (D.strand (G.leg p.1.1).ribbon t).2.2 = G.centre.2 + G.scale.2 *
      (((D.strand (G.leg p.1.1).ribbon t).2.2 - G.centre.2) / G.scale.2) by
        rw [mul_div_cancel₀ _ G.scale_pos.ne']; ring, mem_slab_iff] at hm
    have h' := (G.mem_uIcc_level h hm).2.1
    rw [abs_div, abs_of_pos G.scale_pos, le_div_iff₀ G.scale_pos] at h'
    have h4 : (stage G.forms G.ratio G.range 3).width / G.ratio ≤ G.level n := G.level_anti hn
    nlinarith [G.scale_pos]
  · have hd := G.segment_subset p.1 hu
    have e := (G.leg p.1.1).strand_time u hd
    rw [G.scale_leg, G.centre_leg] at e
    rw [e] at hm
    exact ⟨u, hu, rfl, e, (G.mem_uIcc_level h (G.mem_slab_iff.1 hm)).2⟩

/-- Behind the outer turn a line is beyond the level of the stage `2`. -/
theorem level_two_lt {j : Fin 4} {u : ℝ} (hu : G.turnTime j 1 ≤ u) :
    G.level 2 < u * |(state G.forms (G.line j) 2).2.2| := by
  have hH : 0 < |(state G.forms (G.line j) 2).2.2| :=
    abs_pos.2 (right_ne_zero_of_mul (G.up_spec j 1).ne')
  have hs : 0 < G.level 2 / |(state G.forms (G.line j) 2).2.2| := div_pos (G.level_pos 2) hH
  by_contra hc
  rw [not_lt, ← le_div_iff₀ hH] at hc
  have h := ((G.pass j).line 1 (by norm_num) _ hs (by
    rw [abs_mul, abs_of_pos hs, div_mul_cancel₀ _ hH.ne']
    exact G.level_mem 1)).2.2 1 le_rfl
  exact ((((G.pass j).time_mem 1 (by norm_num) rfl).1.trans hu).trans hc).not_gt h

/-- In the zone of the stage `2` a branch that is not behind the outer turn has its height
there. -/
theorem height_zone_two {p : G.Index} (hm : p.1.2 ≠ 2) {u : ℝ}
    (hu : u ∈ Icc (G.segStart p.1) (G.segEnd p.1)) (h₁ : G.level 3 < |(G.curve p.1.1 u).2|)
    (h₂ : |(G.curve p.1.1 u).2| < G.level 2) :
    (G.curve p.1.1 u).2 = u * (state G.forms (G.line p.1.1) 2).2.2 := by
  have hu₀ := G.start_pos.trans_le (G.segment_subset p.1 hu).1
  rcases (G.pass p.1.1).slab 2 (by norm_num) u hu₀
    (fun _ => (G.level_mem 2).1.trans h₁.le) (fun _ => h₂.le.trans (G.level_mem 1).2)
    with h | ⟨i, hi, ht, hmem⟩
  · exact h.height_even G.ratio_pos (G.pass p.1.1).scale_pos (by norm_num) rfl
  obtain rfl : i = 1 := by have := ht.1; omega
  have hne := (G.turns_one_iff p.1.1).1 ht
  have h31 := G.three_lt_one p.1.1
  have hle : G.segEnd p.1 ≤ G.turnTime p.1.1 1 := by
    have key : ∀ (j : Fin 4) (m : Fin 3), m ≠ 2 → G.up j 1 ≠ G.up j 2 →
        G.turnTime j 3 < G.turnTime j 1 → G.segEnd (j, m) ≤ G.turnTime j 1 :=
      fun j m hm hne h31 => by
        fin_cases m
        · simp only [StagedLegs.segEnd, if_pos hne]
          split_ifs <;> linarith
        · simp [StagedLegs.segEnd, hne]
        · exact absurd rfl hm
    exact key _ _ hm hne h31
  exact absurd (hu.2.trans hle) hmem.1.not_ge

/-- Two branches meet in a slab only where their lines exchange their order in its zone. -/
theorem exists_reversed {p q : G.Index} (hpq : p ≠ q) {σ : Bool} {n n' : ℕ} (hn : n ≤ 4)
    (h : n' ≤ n)
    (hno : ∀ i, Turns G.forms (G.line p.1.1) i → n' < i + 1 → i + 1 ≤ n →
      G.turnSide p.1.1 i ≠ σ)
    {t t' : ℝ} (ht : t ∈ Icc (G.toGerm.branch p).start (G.toGerm.branch p).stop)
    (ht' : t' ∈ Icc (G.toGerm.branch q).start (G.toGerm.branch q).stop)
    (hm : (G.toGerm.branch p).height t ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n'))
    (e : (D.strand (G.toGerm.branch p).ribbon t).2 = (D.strand (G.toGerm.branch q).ribbon t').2) :
    p.1.1 ≠ q.1.1 ∧ ∃ i < 4, Reversed G.forms (G.line p.1.1) (G.line q.1.1) i ∧
      (i % 2 = 0 → n' < i + 1 ∧ i < n ∧ (i = 2 → (p.1.2 = 2 ↔ q.1.2 = 2))) ∧
      ((D.strand (G.toGerm.branch p).ribbon t).1 < (D.strand (G.toGerm.branch q).ribbon t').1 ↔
        (G.line p.1.1).1 / |kept i (state G.forms (G.line p.1.1) i)| <
          (G.line q.1.1).1 / |kept i (state G.forms (G.line q.1.1) i)|) := by
  obtain ⟨u, hu, hut, hp, hlo, hhi⟩ := G.exists_param_slab hn h ht hm
  obtain ⟨u', hu', hut', hq, -, -⟩ := G.exists_param_slab hn h ht' (by
    rw [Branch.height, ← e]
    exact hm)
  rw [hp, hq, Prod.mk.injEq, add_right_inj, add_right_inj, mul_right_inj' G.scale_pos.ne',
    mul_right_inj' (G.scale_leg 0 ▸ (G.leg 0).scale_pos.1).ne'] at e
  have e' : G.curve p.1.1 u = G.curve q.1.1 u' := Prod.ext e.1 e.2
  have hd := G.segment_subset p.1 hu
  have hd' := G.segment_subset q.1 hu'
  have hj : p.1.1 ≠ q.1.1 := by
    intro hj
    obtain ⟨⟨j, m⟩, hpm⟩ := p
    obtain ⟨⟨j', m'⟩, hqm⟩ := q
    dsimp only at hj hu hu' hd hd' e' hlo hhi hut hno
    subst hj
    obtain rfl := G.injective j hd hd' e'
    -- the parameter ends both stretches, so it is that of a turn
    have key : u = G.turnTime j 3 ∧ Turns G.forms (G.line j) 3 ∨
        u = G.turnTime j 1 ∧ Turns G.forms (G.line j) 1 := by
      have h₃ := G.three_lt_one j
      have t3 := G.turns_three_iff j
      have t1 := G.turns_one_iff j
      obtain ⟨a₁, a₂⟩ := hu
      obtain ⟨b₁, b₂⟩ := hu'
      have hne : m ≠ m' := fun hm => hpq (Subtype.ext (Prod.ext rfl hm))
      rcases hpm with a | ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hqm with b | ⟨b, hb⟩ | ⟨b, hb⟩ <;>
        (dsimp only at a b; subst a b) <;>
        simp only [StagedLegs.segStart, StagedLegs.segEnd] at a₁ a₂ b₁ b₂ <;>
        first
          | exact absurd rfl hne
          | (split_ifs at * <;> first
              | exact Or.inl ⟨by linarith, t3.2 (by assumption)⟩
              | exact Or.inr ⟨by linarith, t1.2 (by assumption)⟩)
    have hend : ∀ i, Turns G.forms (G.line j) i → u = G.turnTime j i → False := fun i hi hu => by
      have hE := G.endsAt_turnTime j hi
      rw [show G.curveHeight j (G.turnTime j i) = (G.curve j u).2 by rw [hu]; rfl] at hE
      have hi4 := hi.2.1
      have hmem := G.mem_uIcc_level h (G.mem_slab_iff.1 (show G.centre.2 + G.scale.2 *
        (G.curve j u).2 ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n') by
          have := congrArg Prod.snd hp
          rwa [show (G.toGerm.branch ⟨(j, m), hpm⟩).height t = _ from this] at hm))
      refine hno i hi ?_ ?_ ?_
      · by_contra hc
        exact ((hE.above n' (not_lt.1 hc) (h.trans hn)).trans_le hhi).false
      · by_contra hc
        exact ((hE.below n (not_le.1 hc) hn).trans_le hlo).false
      · exact eq_of_outward (hE.sign (show i + 1 < 5 by omega)) hmem.1
    rcases key with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hend _ b a
  refine ⟨hj, ?_⟩
  obtain ⟨i, hi4, hrev, hk, hlev⟩ := G.meet _ _ hj u hd u' hd' e'
  have hu₀ : 0 < u := G.start_pos.trans_le hd.1
  refine ⟨i, hi4, hrev, fun hev => ?_, ?_⟩
  · obtain ⟨a, b⟩ := hlev hev
    refine ⟨?_, ?_, ?_⟩
    · by_contra hc
      exact (((G.level_anti (not_lt.1 hc)).trans_lt a).trans_le hhi).false
    · by_contra hc
      exact ((b.trans_le (G.level_anti (not_lt.1 hc))).trans_le hlo).false
    rintro rfl
    replace a : G.level 3 < |(G.curve p.1.1 u).2| := a
    replace b : |(G.curve p.1.1 u).2| < G.level 2 := b
    -- a branch behind the outer turn is not at the height of a line of this zone
    have key : ∀ (p q : G.Index) (u u' : ℝ), u ∈ Icc (G.segStart p.1) (G.segEnd p.1) →
        u' ∈ Icc (G.segStart q.1) (G.segEnd q.1) → p.1.2 = 2 →
        u * kept 2 (state G.forms (G.line p.1.1) 2) = u' * kept 2 (state G.forms (G.line q.1.1) 2) →
        G.level 3 < |(G.curve q.1.1 u').2| → |(G.curve q.1.1 u').2| < G.level 2 → q.1.2 = 2 :=
      fun p q u u' hu hu' hm hk a b => by
        by_contra hq
        obtain ⟨⟨j, m⟩, hpm⟩ := p
        obtain rfl : m = 2 := hm
        have h := G.level_two_lt (show G.turnTime j 1 ≤ u from hu.1)
        rw [G.height_zone_two hq hu' a b] at b
        simp only [kept, show ((2 : ℕ) % 2 == 1) = false from rfl, cond_false] at hk
        rw [← hk, abs_mul, abs_of_pos (G.start_pos.trans_le (G.segment_subset (j, 2) hu).1)] at b
        exact h.not_gt b
    exact ⟨fun h => key p q u u' hu hu' h hk (e' ▸ a) (e' ▸ b),
      fun h => key q p u' u hu' hu h hk.symm a b⟩
  · have hk' : u * |kept i (state G.forms (G.line p.1.1) i)| =
        u' * |kept i (state G.forms (G.line q.1.1) i)| := by
      rw [← abs_of_pos hu₀, ← abs_of_pos (G.start_pos.trans_le hd'.1), ← abs_mul, ← abs_mul, hk]
    have h₁ : 0 < |kept i (state G.forms (G.line p.1.1) i)| :=
      abs_pos.2 (left_ne_zero_of_mul hrev.1.ne')
    have h₂ : 0 < |kept i (state G.forms (G.line q.1.1) i)| :=
      abs_pos.2 (right_ne_zero_of_mul hrev.1.ne')
    change (D.strand (G.segBranch p.1).ribbon t).1 < (D.strand (G.segBranch q.1).ribbon t').1 ↔ _
    rw [G.segBranch_ribbon, G.segBranch_ribbon, ← hut, ← hut',
      G.depth_lt _ _ u hd u' hd' e', div_lt_div_iff₀ h₁ h₂]
    constructor <;> intro hlt
    · refine lt_of_mul_lt_mul_left ?_ hu₀.le
      have := mul_lt_mul_of_pos_right hlt h₂
      linear_combination this - (G.line q.1.1).1 * hk'
    · refine lt_of_mul_lt_mul_right ?_ h₂.le
      have := mul_lt_mul_of_pos_left hlt hu₀
      linear_combination this + (G.line q.1.1).1 * hk'

/-- **Order is kept across a slab** by branches that do not exchange it in its zones. -/
theorem leftOn_slab {p q : G.Index} (hpq : p ≠ q) {σ : Bool} {n n' : ℕ} (hn : n ≤ 4) (h : n' ≤ n)
    (hno : ∀ i, Turns G.forms (G.line p.1.1) i → n' < i + 1 → i + 1 ≤ n →
      G.turnSide p.1.1 i ≠ σ)
    (hrev : ∀ i < 4, Reversed G.forms (G.line p.1.1) (G.line q.1.1) i →
      i % 2 = 0 ∧ (i + 1 ≤ n' ∨ n ≤ i ∨ i = 2 ∧ ¬(p.1.2 = 2 ↔ q.1.2 = 2)))
    (hp : ∀ k, k = n ∨ k = n' → reachesLevel (G.up p.1.1) σ k p.1.2 = true)
    (hq : ∀ k, k = n ∨ k = n' → reachesLevel (G.up q.1.1) σ k q.1.2 = true)
    (hat : (G.toGerm.branch p).LeftOn {G.rowHeight σ n} (G.toGerm.branch q) ∨
      (G.toGerm.branch p).LeftOn {G.rowHeight σ n'} (G.toGerm.branch q)) :
    (G.toGerm.branch p).LeftOn (uIcc (G.rowHeight σ n) (G.rowHeight σ n'))
      (G.toGerm.branch q) := by
  set z := G.rowHeight σ n ⊓ G.rowHeight σ n'
  set z' := G.rowHeight σ n ⊔ G.rowHeight σ n'
  have hsub : ∀ r : G.Index, (∀ k, k = n ∨ k = n' →
      reachesLevel (G.up r.1.1) σ k r.1.2 = true) →
      Icc z z' ⊆ Icc (G.toGerm.branch r).bottom (G.toGerm.branch r).top := fun r hr => by
    have hk : ∀ k, k = n ∨ k = n' → G.rowHeight σ k ∈
        Icc (G.toGerm.branch r).bottom (G.toGerm.branch r).top := fun k hk => by
      obtain ⟨⟨s, hs, e⟩, -⟩ := G.crosses_segBranch r.2 σ (by omega) (hr k hk)
      exact e ▸ (G.segBranch r.1).height_mem hs
    exact Icc_subset_Icc (le_inf (hk n (Or.inl rfl)).1 (hk n' (Or.inr rfl)).1)
      (sup_le (hk n (Or.inl rfl)).2 (hk n' (Or.inr rfl)).2)
  have hne : ∀ t ∈ Icc (G.toGerm.branch p).start (G.toGerm.branch p).stop,
      ∀ t' ∈ Icc (G.toGerm.branch q).start (G.toGerm.branch q).stop,
      (G.toGerm.branch p).height t ∈ Icc z z' →
        (G.toGerm.branch q).height t' = (G.toGerm.branch p).height t →
          (D.strand (G.toGerm.branch p).ribbon t).2.1 ≠
            (D.strand (G.toGerm.branch q).ribbon t').2.1 := fun t ht t' ht' hm e he => by
    obtain ⟨-, i, hi4, hi, hzone, -⟩ := G.exists_reversed hpq hn h hno ht ht' hm (Prod.ext he e.symm)
    obtain ⟨hev, hh⟩ := hrev i hi4 hi
    obtain ⟨a, b, c⟩ := hzone hev
    rcases hh with hh | hh | ⟨rfl, hh⟩
    exacts [by omega, by omega, hh (c rfl)]
  rcases hat with hat | hat
  · exact Branch.leftOn_of_forall_ne (hsub p hp) (hsub q hq) hne ⟨inf_le_left, le_sup_left⟩ hat
  · exact Branch.leftOn_of_forall_ne (hsub p hp) (hsub q hq) hne ⟨inf_le_right, le_sup_right⟩ hat

/-- **Who is in front at a crossing.** -/
theorem front_iff {p q : G.Index} (hpq : p ≠ q) {σ : Bool} {n n' : ℕ} (hn : n ≤ 4) (h : n' ≤ n)
    (hno : ∀ i, Turns G.forms (G.line p.1.1) i → n' < i + 1 → i + 1 ≤ n →
      G.turnSide p.1.1 i ≠ σ)
    {i₀ : ℕ} (hrev : ∀ i < 4, Reversed G.forms (G.line p.1.1) (G.line q.1.1) i → i = i₀)
    {t t' : ℝ} (ht : t ∈ Icc (G.toGerm.branch p).start (G.toGerm.branch p).stop)
    (ht' : t' ∈ Icc (G.toGerm.branch q).start (G.toGerm.branch q).stop)
    (hm : (G.toGerm.branch p).height t ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n'))
    (e : (D.strand (G.toGerm.branch p).ribbon t).2 = (D.strand (G.toGerm.branch q).ribbon t').2) :
    ((D.strand (G.toGerm.branch p).ribbon t).1 < (D.strand (G.toGerm.branch q).ribbon t').1 ↔
        (G.line p.1.1).1 / |kept i₀ (state G.forms (G.line p.1.1) i₀)| <
          (G.line q.1.1).1 / |kept i₀ (state G.forms (G.line q.1.1) i₀)|) := by
  obtain ⟨-, i, hi4, hi, -, hfront⟩ := G.exists_reversed hpq hn h hno ht ht' hm e
  rwa [hrev i hi4 hi] at hfront

end StagedGerm

end RibbonGraphB.Diagram

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedSegments

/-!
# The rows of staged legs

The level `n` of a germ of staged legs is a height between the stages `n - 1` and `n`, on either
side of the middle; the level `0` is above all stages.  A branch of a leg reaches a level exactly
if the level is between the two ends of the branch, whose heights are known by sign and size.  At
a level it is either the line of the state `n` or the pass behind a turn at a stage below `n`, and
the passes are further out the coarser their stage.  So membership and order in a row are read
from the directions and sides alone, and from the slopes where two lines are compared.

## Main definitions

* `RibbonGraphB.Diagram.reachesLevel`, `outerRank`: the rows from the directions and sides.
* `RibbonGraphB.Diagram.StagedPlaces`: staged legs with the sides of their passes.

## Main results

* `RibbonGraphB.Diagram.StagedPlaces.crosses_segBranch`, `off_segBranch`: who is in a row.
* `RibbonGraphB.Diagram.StagedPlaces.leftOn_segBranch`: the order in a row.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open RibbonGraphB.ScreenShear
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

/-- The sign and the size of the first end of a branch: the size `5` is below all levels, `4` and
`2` are those of the turns, `0` is above all levels. -/
def branchBegin (u : Fin 3 → Bool) : Fin 3 → Bool × ℕ
  | 0 => (u 0, 5)
  | 1 => (u 0, 4)
  | 2 => (u 1, 2)

/-- The sign and the size of the last end of a branch. -/
def branchEnd (u : Fin 3 → Bool) : Fin 3 → Bool × ℕ
  | 0 => if u 0 ≠ u 1 then (u 0, 4) else if u 1 ≠ u 2 then (u 0, 2) else (u 0, 0)
  | 1 => if u 1 ≠ u 2 then (u 1, 2) else (u 1, 0)
  | 2 => (u 2, 0)

/-- Whether the level `n` on the side `σ` is below an end. -/
def belowEnd (σ : Bool) (n : ℕ) (e : Bool × ℕ) : Bool :=
  if σ == e.1 then decide (e.2 ≤ n) == σ else e.1

/-- **Whether a branch reaches a level.** -/
def reachesLevel (u : Fin 3 → Bool) (σ : Bool) (n : ℕ) (m : Fin 3) : Bool :=
  belowEnd σ n (branchBegin u m) != belowEnd σ n (branchEnd u m)

/-- **The rank across of a branch at a level**: `0` for the line, otherwise the side of the pass,
further out for the coarser turn. -/
def outerRank (r : Fin 2 → Bool) (n : ℕ) : Fin 3 → ℤ
  | 0 => 0
  | 1 => if n = 4 then (if r 0 then 1 else -1) else 0
  | 2 => if 2 ≤ n then (if r 1 then 2 else -2) else 0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Staged legs with their places**: the sides of the passes, a height above all stages, and
passes that are out of the way of the lines and of finer passes. -/
structure StagedPlaces (D : Diagram A B) extends StagedLegs D where
  /-- The height above all stages. -/
  edge : ℝ
  /-- The sides of the passes behind the turns at the stages `3` and `1`. -/
  right : Fin 4 → Fin 2 → Bool
  right_spec : ∀ j, 0 < outward (right j 0) * (state forms (line j) 3).2.1 ∧
    0 < outward (right j 1) * (state forms (line j) 1).2.1
  one_le_margin : 1 ≤ margin
  range_le_edge : range ≤ edge
  high_le_edge : ∀ j, high j * range ≤ edge
  edge_lt : ∀ j, edge < stop j * |(state forms (line j) 0).2.2|
  core_small : ∀ j, ∀ t ∈ Icc (core j).start (core j).stop,
    |(core j).height t - centre.2| < scale.2 * ((stage forms ratio range 3).width / ratio)
  apart : ∀ j j', ∀ k < 4, ∀ i ≤ k, i % 2 = 1 →
    (stage forms ratio range k).width / ratio *
        |(state forms (line j) (k + 1)).2.1 / (state forms (line j) (k + 1)).2.2| <
      low j' * (stage forms ratio range i).width * |(state forms (line j') i).2.1|
  nested : ∀ j j', high j * (stage forms ratio range 3).width * |(state forms (line j) 3).2.1| <
      low j' * (stage forms ratio range 1).width * |(state forms (line j') 1).2.1|

namespace StagedPlaces

variable {D : Diagram A B} (G : StagedPlaces D)

/-- The width of a stage. -/
abbrev width (i : ℕ) : ℝ :=
  (stage G.forms G.ratio G.range i).width

/-- The height of a level. -/
def level : ℕ → ℝ
  | 0 => G.edge
  | n + 1 => G.width n / G.ratio

theorem ratio_pos : 0 < G.ratio :=
  zero_lt_one.trans (G.pass 0).one_lt_ratio

theorem level_pos : ∀ n, 0 < G.level n
  | 0 => (G.pass 0).scale_pos.trans_le G.range_le_edge
  | _ + 1 => div_pos (ScreenShear.width_pos G.ratio_pos (G.pass 0).scale_pos _) G.ratio_pos

theorem level_anti : Antitone G.level := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hP := (G.pass 0).one_lt_ratio.le
  have hP₀ := G.ratio_pos
  have hξ := (G.pass 0).scale_pos
  have hle : ∀ m, G.width m ≤ G.range := fun m => div_le_self hξ.le (one_le_pow₀ hP)
  show G.width n / G.ratio ≤ _
  cases n with
  | zero =>
    exact (div_le_self (ScreenShear.width_pos hP₀ hξ 0).le hP).trans
      ((hle 0).trans G.range_le_edge)
  | succ n =>
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hξ.le (pow_pos hP₀ _)
      (pow_le_pow_right₀ hP (by omega))) hP₀.le

theorem level_mem (k : ℕ) : G.level (k + 1) ∈ Icc (G.width k / (G.margin * G.ratio))
    (G.margin * G.width k / G.ratio) := by
  have hw := (ScreenShear.width_pos (g := G.forms) G.ratio_pos (G.pass 0).scale_pos k).le
  exact ⟨div_le_div_of_nonneg_left hw G.ratio_pos
      (le_mul_of_one_le_left G.ratio_pos.le G.one_le_margin),
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hw G.one_le_margin) G.ratio_pos.le⟩

/-- The signed height of a level. -/
def levelHeight (σ : Bool) (n : ℕ) : ℝ :=
  outward σ * G.level n

theorem abs_levelHeight (σ : Bool) (n : ℕ) : |G.levelHeight σ n| = G.level n := by
  rw [levelHeight, abs_mul, abs_of_pos (G.level_pos n)]
  cases σ <;> simp [outward]

/-- The height of the curve of a leg. -/
abbrev curveHeight (j : Fin 4) (s : ℝ) : ℝ :=
  legHeight G.forms G.ratio G.range (G.line j) s

/-- A height is of the sign and the size of an end. -/
structure EndsAt (x : ℝ) (e : Bool × ℕ) : Prop where
  sign : e.2 < 5 → 0 < outward e.1 * x
  above : ∀ n, e.2 ≤ n → n ≤ 4 → G.level n < |x|
  below : ∀ n, n < e.2 → n ≤ 4 → |x| < G.level n

variable {G}

/-- Being below an end is read from the table. -/
theorem EndsAt.lt_iff {x : ℝ} {e : Bool × ℕ} (h : G.EndsAt x e) (σ : Bool) {n : ℕ} (hn : n ≤ 4) :
    (G.levelHeight σ n < x ↔ belowEnd σ n e = true) ∧ G.levelHeight σ n ≠ x := by
  obtain ⟨s, r⟩ := e
  have hL := G.level_pos n
  rcases le_or_gt r n with hr | hr
  · have ha := h.above n hr hn
    have hs := h.sign (show r < 5 by omega)
    rcases abs_cases x with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at ha <;>
      cases s <;> cases σ <;> simp [belowEnd, levelHeight, outward, hr] at hs ⊢ <;>
      (constructor <;> linarith)
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 (h.below n hr hn)
    cases s <;> cases σ <;> simp [belowEnd, levelHeight, outward, hr.not_ge] <;>
      (constructor <;> linarith)

variable (G)

/-- The heights at the turns. -/
theorem endsAt_turn (j : Fin 4) :
    (G.up j 0 ≠ G.up j 1 → G.EndsAt (G.curveHeight j (G.turnTime j 3)) (G.up j 0, 4)) ∧
      (G.up j 1 ≠ G.up j 2 → G.EndsAt (G.curveHeight j (G.turnTime j 1)) (G.up j 1, 2)) := by
  have key : ∀ i, Turns G.forms (G.line j) i → ∀ b : Bool,
      0 < outward b * (state G.forms (G.line j) (i + 1)).2.2 →
        G.EndsAt (G.curveHeight j (G.turnTime j i)) (b, i + 1) := fun i hi b hb => by
    obtain ⟨-, -, -, hsign, -, habove, hbelow⟩ := (G.pass j).turn i hi
    have hodd := hi.1
    refine ⟨fun _ => StagedLegs.outward_mul_pos hb hsign, fun n hn _ => ?_, fun n hn _ => ?_⟩
    · exact (G.level_anti hn).trans_lt ((G.level_mem i).2.trans_lt habove)
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      exact (hbelow.trans_le (G.level_mem m).1).trans_le
        (G.level_anti (Nat.lt_succ_iff.1 hn))
  exact ⟨fun h => key 3 ((G.turns_three_iff j).2 h) _ (G.up_spec j 0),
    fun h => key 1 ((G.turns_one_iff j).2 h) _ (G.up_spec j 1)⟩

/-- The height at the last parameter. -/
theorem endsAt_stop (j : Fin 4) :
    G.EndsAt (G.curveHeight j (G.stop j)) (G.up j 2, 0) := by
  have hs : 0 < G.stop j :=
    ((G.start_nonneg.trans_lt (G.start_lt_three j)).trans (G.three_lt_one j)).trans
      (G.one_lt_stop j)
  have hlt := G.edge_lt j
  have hle : G.high j * G.range ≤ |G.stop j * (G.line j).2.2| := by
    rw [abs_mul, abs_of_pos hs]
    exact (G.high_le_edge j).trans hlt.le
  have e : G.curveHeight j (G.stop j) = G.stop j * (state G.forms (G.line j) 0).2.2 := by
    rw [curveHeight, legHeight, (G.pass j).line_top _ hs hle]
    rfl
  refine ⟨fun _ => ?_, fun n _ _ => ?_, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  · rw [e, mul_left_comm]
    exact mul_pos hs (G.up_spec j 2)
  · rw [e, abs_mul, abs_of_pos hs]
    exact (G.level_anti (Nat.zero_le n)).trans_lt hlt

/-- The height, above the middle and scaled, of the first end of a branch. -/
def beginHeight (p : Fin 4 × Fin 3) : ℝ :=
  if p.2 = 0 then
    ((G.core p.1).height (if (G.leg p.1).forward then (G.core p.1).start else (G.core p.1).stop) -
      G.centre.2) / G.scale.2
  else G.curveHeight p.1 (G.segStart p)

/-- The height of the last end. -/
def endHeight (p : Fin 4 × Fin 3) : ℝ :=
  G.curveHeight p.1 (G.segEnd p)

theorem scale_pos : 0 < G.scale.2 :=
  G.scale_leg 0 ▸ (G.leg 0).scale_pos.2

theorem endsAt_begin {p : Fin 4 × Fin 3} (hp : G.IsSegment p) :
    G.EndsAt (G.beginHeight p) (branchBegin (G.up p.1) p.2) := by
  obtain ⟨j, m⟩ := p
  rcases hp with h | ⟨h, e⟩ | ⟨h, e⟩ <;> (dsimp only at h; subst h)
  · refine ⟨fun h => absurd h (lt_irrefl 5), fun n h h' =>
      absurd (h.trans h') (by simp [branchBegin]),
      fun n _ hn => ?_⟩
    have hc := G.core_small j (if (G.leg j).forward then (G.core j).start else (G.core j).stop)
      (by split_ifs <;> simp [(G.core j).start_lt_stop.le])
    simp only [beginHeight, if_true]
    rw [abs_div, abs_of_pos G.scale_pos, div_lt_iff₀ G.scale_pos, mul_comm]
    exact hc.trans_le (mul_le_mul_of_nonneg_left (G.level_anti hn) G.scale_pos.le)
  · exact (G.endsAt_turn j).1 e
  · exact (G.endsAt_turn j).2 e

theorem endsAt_end (p : Fin 4 × Fin 3) :
    G.EndsAt (G.endHeight p) (branchEnd (G.up p.1) p.2) := by
  obtain ⟨j, m⟩ := p
  fin_cases m <;> simp only [endHeight, StagedLegs.segEnd, branchEnd]
  · split_ifs with e e'
    · exact (G.endsAt_turn j).1 e
    · rw [not_not.1 e]
      exact (G.endsAt_turn j).2 e'
    · rw [not_not.1 e, not_not.1 e']
      exact G.endsAt_stop j
  · split_ifs with e
    · exact (G.endsAt_turn j).2 e
    · rw [not_not.1 e]
      exact G.endsAt_stop j
  · exact G.endsAt_stop j

/-- **The ends of a branch.** -/
theorem segBranch_ends (p : Fin 4 × Fin 3) :
    (G.segBranch p).bottom = G.centre.2 + G.scale.2 *
        (if G.up p.1 p.2 then G.beginHeight p else G.endHeight p) ∧
      (G.segBranch p).top = G.centre.2 + G.scale.2 *
        (if G.up p.1 p.2 then G.endHeight p else G.beginHeight p) := by
  have hF := (G.leg p.1).height_eq (G.segment_subset p (right_mem_Icc.2
    (G.segStart_lt_segEnd p).le))
  rw [G.scale_leg, G.centre_leg] at hF
  have hF' := (G.leg p.1).height_eq (G.segment_subset p (left_mem_Icc.2
    (G.segStart_lt_segEnd p).le))
  rw [G.scale_leg, G.centre_leg] at hF'
  have hs := G.scale_pos.ne'
  by_cases h : p.2 = 0
  · obtain ⟨j, m⟩ := p
    dsimp only at h
    subst h
    have hr := G.core_ribbon j
    cases hf : (G.leg j).forward <;> cases hu : G.up j 0 <;>
      simp [StagedLegs.segBranch, Branch.bottom, Branch.top, Branch.height, Branch.glue, hf, hu,
        G.core_up j, StagedLegs.stretch, FollowsCurve.branch, beginHeight, endHeight, hr, hF,
        mul_div_cancel₀ _ hs, legHeight]
  · cases hf : (G.leg p.1).forward <;> cases hu : G.up p.1 p.2 <;>
      simp [StagedLegs.segBranch, h, Branch.bottom, Branch.top, Branch.height, hf, hu,
        StagedLegs.stretch, FollowsCurve.branch, beginHeight, endHeight, hF, hF',
        legHeight]

/-- The scaled height of a level. -/
def rowHeight (σ : Bool) (n : ℕ) : ℝ :=
  G.centre.2 + G.scale.2 * G.levelHeight σ n

theorem segBranch_bottom_le (p : Fin 4 × Fin 3) :
    (G.segBranch p).bottom ≤ (G.segBranch p).top :=
  let h := (G.segBranch p).height_mem (left_mem_Icc.2 (G.segBranch p).start_lt_stop.le)
  h.1.trans h.2

/-- **A branch reaches a level** as the table says. -/
theorem crosses_segBranch {p : Fin 4 × Fin 3} (hp : G.IsSegment p) (σ : Bool) {n : ℕ}
    (hn : n ≤ 4) (h : reachesLevel (G.up p.1) σ n p.2 = true) :
    (G.segBranch p).Crosses (G.rowHeight σ n) := by
  refine Branch.crosses_of_mem _ ?_
  obtain ⟨hb, hb'⟩ := (G.endsAt_begin hp).lt_iff σ hn
  obtain ⟨he, he'⟩ := (G.endsAt_end p).lt_iff σ hn
  have hle := G.segBranch_bottom_le p
  obtain ⟨e₁, e₂⟩ := G.segBranch_ends p
  rw [e₁, e₂, add_le_add_iff_left, mul_le_mul_iff_right₀ G.scale_pos] at hle
  rw [e₁, e₂, rowHeight, mem_Ioo, add_lt_add_iff_left, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ G.scale_pos, mul_lt_mul_iff_right₀ G.scale_pos]
  rw [reachesLevel, bne_iff_ne] at h
  have key : G.levelHeight σ n < G.beginHeight p ↔ ¬G.levelHeight σ n < G.endHeight p := by
    rw [hb, he]
    revert h
    cases belowEnd σ n (branchBegin (G.up p.1) p.2) <;>
      cases belowEnd σ n (branchEnd (G.up p.1) p.2) <;> simp
  rcases lt_or_gt_of_ne hb' with a | a <;> rcases lt_or_gt_of_ne he' with b | b
  · exact absurd b (key.1 a)
  rotate_right
  · exact absurd (key.2 b.not_gt) a.not_gt
  all_goals
    cases hu : G.up p.1 p.2 <;> simp only [hu, Bool.false_eq_true, if_false, if_true] at hle ⊢ <;>
      constructor <;> linarith

/-- **A branch misses a level** as the table says. -/
theorem off_segBranch {p : Fin 4 × Fin 3} (hp : G.IsSegment p) (σ : Bool) {n : ℕ}
    (hn : n ≤ 4) (h : reachesLevel (G.up p.1) σ n p.2 = false) :
    G.rowHeight σ n ∉ Icc (G.segBranch p).bottom (G.segBranch p).top := by
  obtain ⟨hb, hb'⟩ := (G.endsAt_begin hp).lt_iff σ hn
  obtain ⟨he, he'⟩ := (G.endsAt_end p).lt_iff σ hn
  obtain ⟨e₁, e₂⟩ := G.segBranch_ends p
  rw [e₁, e₂, rowHeight, mem_Icc, add_le_add_iff_left, add_le_add_iff_left,
    mul_le_mul_iff_right₀ G.scale_pos, mul_le_mul_iff_right₀ G.scale_pos]
  rw [reachesLevel, bne_eq_false_iff_eq] at h
  rintro ⟨h₁, h₂⟩
  by_cases hlt : G.levelHeight σ n < G.beginHeight p
  · have := he.2 (h ▸ hb.1 hlt)
    cases hu : G.up p.1 p.2 <;> simp only [hu, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;>
      linarith
  · have : ¬G.levelHeight σ n < G.endHeight p := fun a => hlt (hb.2 (h ▸ he.1 a))
    have := lt_of_le_of_ne (not_lt.1 this) he'.symm
    have := lt_of_le_of_ne (not_lt.1 hlt) hb'.symm
    cases hu : G.up p.1 p.2 <;> simp only [hu, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;>
      linarith

/-- The times of a branch at a level are those of parameters of its stretch. -/
theorem exists_param {p : Fin 4 × Fin 3} (σ : Bool) {n : ℕ} (hn : n ≤ 4) {t : ℝ}
    (ht : t ∈ Icc (G.segBranch p).start (G.segBranch p).stop)
    (e : (G.segBranch p).height t = G.rowHeight σ n) :
    ∃ s ∈ Icc (G.segStart p) (G.segEnd p), 0 < s ∧ G.curveHeight p.1 s = G.levelHeight σ n ∧
      (D.strand (G.segBranch p).ribbon t).2.1 =
        G.centre.1 + G.scale.1 * (staged G.forms G.ratio G.range 1 (s • G.line p.1)).2.1 := by
  obtain ⟨j, m⟩ := p
  have hne : (j, m).2 = 0 → t ∈ Icc (G.core j).start (G.core j).stop →
      (G.core j).height t ≠ G.rowHeight σ n := fun _ h e => by
    have hc := G.core_small j t h
    rw [e, rowHeight, add_sub_cancel_left, abs_mul, abs_of_pos G.scale_pos, abs_levelHeight]
      at hc
    exact hc.not_ge (mul_le_mul_of_nonneg_left (G.level_anti hn) G.scale_pos.le)
  obtain ⟨hrib, hmem⟩ : (G.segBranch (j, m)).ribbon = (G.leg j).ribbon ∧
      t ∈ Icc (G.stretch (j, m)).start (G.stretch (j, m)).stop := by
    unfold StagedLegs.segBranch at ht e ⊢
    split_ifs at ht e ⊢ with h hf
    · refine ⟨G.core_ribbon j, (Branch.mem_glue_iff.1 ht).resolve_left fun hm => ?_⟩
      exact hne h hm e
    · refine ⟨rfl, (Branch.mem_glue_iff.1 ht).resolve_right fun hm => ?_⟩
      refine hne h hm ?_
      rw [← e]
      simp [Branch.height, StagedLegs.stretch, G.core_ribbon j]
      rfl
    · exact ⟨rfl, ht⟩
  obtain ⟨s, hs, rfl⟩ := (FollowsCurve.mem_branch_iff _).1 hmem
  have hd := G.segment_subset (j, m) hs
  have eh := (G.leg j).height_eq hd
  rw [G.scale_leg, G.centre_leg] at eh
  rw [Branch.height, hrib, eh, rowHeight, add_right_inj,
    mul_right_inj' G.scale_pos.ne'] at e
  refine ⟨s, hs, ?_, e, ?_⟩
  · refine lt_of_le_of_ne (G.start_nonneg.trans hd.1) fun h0 => ?_
    have he : G.levelHeight σ n = 0 :=
      e.symm.trans ((congrArg _ h0.symm).trans (legHeight_zero G.ratio_pos (G.pass j).scale_pos))
    have := G.abs_levelHeight σ n
    rw [he, abs_zero] at this
    exact (G.level_pos n).ne this
  · rw [hrib, (G.leg j).across_eq hd, G.scale_leg, G.centre_leg]

/-- The place across of the line of the state `n` at a level. -/
def linePlace (j : Fin 4) (n : ℕ) : ℝ :=
  G.level n * ((state G.forms (G.line j) n).2.1 / |(state G.forms (G.line j) n).2.2|)

/-- **Where a branch is at a level**: on the line, or on the pass behind a turn. -/
theorem across_at_level {p : Fin 4 × Fin 3} (hp : G.IsSegment p) (σ : Bool) {n : ℕ} (hn : n ≤ 4)
    {s : ℝ} (hs : s ∈ Icc (G.segStart p) (G.segEnd p)) (hs₀ : 0 < s)
    (e : G.curveHeight p.1 s = G.levelHeight σ n) :
    (outerRank (G.right p.1) n p.2 = 0 ∧
      (staged G.forms G.ratio G.range 1 (s • G.line p.1)).2.1 = G.linePlace p.1 n) ∨
    (∃ b : Fin 2, ∃ i, i = ![3, 1] b ∧ i < n ∧
      outerRank (G.right p.1) n p.2 = (if G.right p.1 b then 1 else -1) * ![1, 2] b ∧
      s ∈ Ioc (G.turnTime p.1 i) (G.high p.1 * G.width i) ∧
      (staged G.forms G.ratio G.range 1 (s • G.line p.1)).2.1 =
        s * (state G.forms (G.line p.1) i).2.1) := by
  obtain ⟨j, m⟩ := p
  have hp' := G.pass j
  have hP := G.ratio_pos
  have hξ := hp'.scale_pos
  -- the line, and the pass behind a turn, at the parameter
  have hline : G.curveHeight j s = s * (state G.forms (G.line j) n).2.2 →
      (staged G.forms G.ratio G.range 1 (s • G.line j)).2.1 = G.linePlace j n ∧
        ∀ i, i % 2 = 1 → i < n → s < G.turnTime j i := fun h => by
    have hL : |s * (state G.forms (G.line j) n).2.2| = G.level n := by
      rw [← h, e, abs_levelHeight]
    have hne : (state G.forms (G.line j) n).2.2 ≠ 0 := fun h0 => by
      rw [h0, mul_zero, abs_zero] at hL
      exact (G.level_pos n).ne hL
    have key : staged G.forms G.ratio G.range 1 (s • G.line j) = s • state G.forms (G.line j) n ∧
        ∀ i, i % 2 = 1 → i < n → s < G.turnTime j i := by
      rcases n with _ | k
      · exact ⟨hp'.line_top s hs₀ ((G.high_le_edge j).trans_eq hL.symm), fun i _ h => absurd h
          (Nat.not_lt_zero i)⟩
      · obtain ⟨h₁, -, h₂⟩ := hp'.line k (by omega) s hs₀ (hL ▸ G.level_mem k)
        exact ⟨h₁, fun i hi hik => (h₂ i (by omega)).trans_le
          (hp'.time_mem i (by omega) hi).1⟩
    refine ⟨?_, key.2⟩
    rw [key.1, linePlace, ← hL, abs_mul, abs_of_pos hs₀]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  have hpass : ∀ i, i % 2 = 1 → i < n → s ∈ Ioc (G.turnTime j i) (G.high j * G.width i) →
      (staged G.forms G.ratio G.range 1 (s • G.line j)).2.1 =
        s * (state G.forms (G.line j) i).2.1 := fun i hi hin h =>
    InZone.across (hp'.inZone_window i (by omega) hi s
      ⟨(hp'.time_mem i (by omega) hi).1.trans h.1.le, h.2⟩) hP hξ (by omega) hi
  have hcase : G.curveHeight j s = s * (state G.forms (G.line j) n).2.2 ∨
      ∃ i, Turns G.forms (G.line j) i ∧ i < n ∧
        s ∈ Ioc (G.turnTime j i) (G.high j * G.width i) := by
    have he : |G.curveHeight j s| = G.level n := by rw [e, abs_levelHeight]
    rcases n with _ | k
    · exact Or.inl (hp'.row_top s hs₀ (he ▸ G.high_le_edge j))
    · rcases hp'.row k (by omega) s hs₀ (he ▸ G.level_mem k) with h | ⟨i, hik, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, hi, by omega, h⟩
  have h31 := G.three_lt_one j
  have h3 : ∀ i, Turns G.forms (G.line j) i →
      i = 1 ∧ G.up j 1 ≠ G.up j 2 ∨ i = 3 ∧ G.up j 0 ≠ G.up j 1 := fun i hi => by
    obtain rfl | rfl : i = 1 ∨ i = 3 := by have := hi.1; have := hi.2.1; omega
    exacts [Or.inl ⟨rfl, (G.turns_one_iff j).1 hi⟩, Or.inr ⟨rfl, (G.turns_three_iff j).1 hi⟩]
  obtain ⟨hs1, hs2⟩ := hs
  rcases hp with h | ⟨h, e'⟩ | ⟨h, e'⟩ <;> (dsimp only at h; subst h) <;>
    simp only [StagedLegs.segStart, StagedLegs.segEnd] at hs1 hs2
  · -- the first branch is before all turns
    rcases hcase with h | ⟨i, hi, hin, hm⟩
    · exact Or.inl ⟨rfl, (hline h).1⟩
    · exfalso
      rcases h3 i hi with ⟨rfl, a⟩ | ⟨rfl, a⟩
      · split_ifs at hs2 <;> linarith [hm.1]
      · rw [if_pos a] at hs2
        linarith [hm.1]
  · -- the second is behind the turn at the stage `3` and before the other
    rcases hcase with h | ⟨i, hi, hin, hm⟩
    · have hlt : ¬3 < n := fun hn3 => ((hline h).2 3 rfl hn3).not_ge hs1
      exact Or.inl ⟨if_neg (by omega), (hline h).1⟩
    · rcases h3 i hi with ⟨rfl, a⟩ | ⟨rfl, a⟩
      · rw [if_pos a] at hs2
        linarith [hm.1]
      · refine Or.inr ⟨0, 3, rfl, hin, ?_, hm, hpass 3 rfl hin hm⟩
        simp only [outerRank, if_pos (show n = 4 by omega)]
        cases G.right j 0 <;> simp
  · -- the last is behind the turn at the stage `1`
    rcases hcase with h | ⟨i, hi, hin, hm⟩
    · have hlt : ¬1 < n := fun hn1 => ((hline h).2 1 rfl hn1).not_ge hs1
      exact Or.inl ⟨if_neg (by omega), (hline h).1⟩
    · rcases h3 i hi with ⟨rfl, a⟩ | ⟨rfl, a⟩
      · refine Or.inr ⟨1, 1, rfl, hin, ?_, hm, hpass 1 rfl hin hm⟩
        simp only [outerRank, if_pos (show 2 ≤ n by omega)]
        cases G.right j 1 <;> simp
      · linarith [hm.2, hp'.window_lt]

/-- **The order in a row.** -/
theorem leftOn_segBranch {p q : Fin 4 × Fin 3} (hp : G.IsSegment p) (hq : G.IsSegment q)
    (σ : Bool) {n : ℕ} (hn : n ≤ 4)
    (hrank : outerRank (G.right p.1) n p.2 < outerRank (G.right q.1) n q.2 ∨
      outerRank (G.right p.1) n p.2 = 0 ∧ outerRank (G.right q.1) n q.2 = 0 ∧
        (state G.forms (G.line p.1) n).2.1 / |(state G.forms (G.line p.1) n).2.2| <
          (state G.forms (G.line q.1) n).2.1 / |(state G.forms (G.line q.1) n).2.2|) :
    (G.segBranch p).LeftOn {G.rowHeight σ n} (G.segBranch q) := by
  intro t ht t' ht' hm e
  rw [mem_singleton_iff] at hm
  obtain ⟨s, hs, hs₀, hH, hY⟩ := G.exists_param σ hn ht hm
  obtain ⟨s', hs', hs₀', hH', hY'⟩ := G.exists_param σ hn ht' (e.trans hm)
  rw [hY, hY', add_lt_add_iff_left, mul_lt_mul_iff_right₀ (G.scale_leg 0 ▸ (G.leg 0).scale_pos.1)]
  set x := (staged G.forms G.ratio G.range 1 (s • G.line p.1)).2.1
  set x' := (staged G.forms G.ratio G.range 1 (s' • G.line q.1)).2.1
  -- a pass has the side of its rank and is further out than the lines
  have out : ∀ (j : Fin 4) (b : Fin 2) (i : ℕ) (u : ℝ), i = ![3, 1] b → i < n →
      u ∈ Ioc (G.turnTime j i) (G.high j * G.width i) →
      0 < outward (G.right j b) * (u * (state G.forms (G.line j) i).2.1) ∧
        |u * (state G.forms (G.line j) i).2.1| ≤
          G.high j * G.width i * |(state G.forms (G.line j) i).2.1| ∧
        G.low j * G.width i * |(state G.forms (G.line j) i).2.1| <
          |u * (state G.forms (G.line j) i).2.1| ∧
        ∀ k, |G.linePlace k n| < |u * (state G.forms (G.line j) i).2.1| := by
    intro j b i u hi hin hu
    have hodd : i % 2 = 1 ∧ i < 4 := by fin_cases b <;> simp at hi <;> omega
    have hlow := ((G.pass j).time_mem i hodd.2 hodd.1).1.trans_lt hu.1
    have hu₀ : 0 < u := lt_of_le_of_lt (mul_nonneg (G.low_pos j).le
      (ScreenShear.width_pos G.ratio_pos (G.pass j).scale_pos i).le) hlow
    have hsign : 0 < outward (G.right j b) * (state G.forms (G.line j) i).2.1 := by
      fin_cases b <;> simp at hi <;> subst hi
      exacts [(G.right_spec j).1, (G.right_spec j).2]
    have hw : 0 < |(state G.forms (G.line j) i).2.1| :=
      abs_pos.2 (right_ne_zero_of_mul hsign.ne')
    rw [mul_left_comm, abs_mul, abs_of_pos hu₀]
    refine ⟨mul_pos hu₀ hsign, mul_le_mul_of_nonneg_right hu.2 hw.le,
      mul_lt_mul_of_pos_right hlow hw, fun k => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine lt_of_le_of_lt (le_of_eq ?_) ((G.apart k j m (by omega) i (by omega) hodd.1).trans
      (mul_lt_mul_of_pos_right hlow hw))
    rw [linePlace, abs_mul, abs_of_pos (G.level_pos _), abs_div, abs_div, abs_abs]
    rfl
  rcases G.across_at_level hp σ hn hs hs₀ hH with ⟨r, hx⟩ | ⟨b, i, hi, hin, r, hu, hx⟩ <;>
    rcases G.across_at_level hq σ hn hs' hs₀' hH' with
      ⟨r', hx'⟩ | ⟨b', i', hi', hin', r', hu', hx'⟩ <;>
    rw [r, r'] at hrank
  · rw [show x = _ from hx, show x' = _ from hx']
    exact mul_lt_mul_of_pos_left (hrank.resolve_left (lt_irrefl 0)).2.2 (G.level_pos n)
  · obtain ⟨h₁, -, -, h₂⟩ := out q.1 b' i' s' hi' hin' hu'
    rw [← show x' = _ from hx'] at h₁ h₂
    have h := h₂ p.1
    rw [← show x = _ from hx] at h
    cases hr : G.right q.1 b' <;> simp [hr, outward] at hrank h₁
    · exfalso
      fin_cases b' <;> simp at hrank
    · exact (le_abs_self x).trans_lt (h.trans_eq (abs_of_pos h₁))
  · obtain ⟨h₁, -, -, h₂⟩ := out p.1 b i s hi hin hu
    rw [← show x = _ from hx] at h₁ h₂
    have h := h₂ q.1
    rw [← show x' = _ from hx'] at h
    cases hr : G.right p.1 b <;> simp [hr, outward] at hrank h₁
    · rw [abs_of_neg h₁] at h
      linarith [(abs_lt.1 h).1]
    · exfalso
      fin_cases b <;> simp at hrank
  · obtain ⟨h₁, hU, hL, -⟩ := out p.1 b i s hi hin hu
    obtain ⟨h₁', hU', hL', -⟩ := out q.1 b' i' s' hi' hin' hu'
    rw [← show x = _ from hx] at h₁ hU hL
    rw [← show x' = _ from hx'] at h₁' hU' hL'
    cases hr : G.right p.1 b <;> cases hr' : G.right q.1 b' <;>
      simp [hr, hr', outward] at hrank h₁ h₁'
    · fin_cases b <;> fin_cases b' <;> simp at hrank hi hi'
      subst hi hi'
      rw [abs_of_neg h₁] at hL
      rw [abs_of_neg h₁'] at hU'
      linarith [G.nested q.1 p.1]
    · linarith
    · exfalso
      fin_cases b <;> fin_cases b' <;> simp at hrank
    · fin_cases b <;> fin_cases b' <;> simp at hrank hi hi'
      subst hi hi'
      rw [abs_of_pos h₁] at hU
      rw [abs_of_pos h₁'] at hL'
      linarith [G.nested p.1 q.1]

end StagedPlaces

end RibbonGraphB.Diagram

end

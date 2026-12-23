/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermLeg
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedPass

/-!
# The branches of staged legs

A leg of a germ follows a staged line from a small distance on and before it climbs or falls from
its coupon.  Its height turns at most at the stages `3` and `1`, so it has up to three branches,
numbered from the middle outwards, with the directions of the states `4`, `2` and `0`.  Whether
there is a turn is read from these three directions.

## Main definitions

* `RibbonGraphB.Diagram.StagedLegs`: four legs along staged lines.
* `RibbonGraphB.Diagram.StagedLegs.IsSegment`, `segBranch`: the branches.

## Main results

* `RibbonGraphB.Diagram.StagedLegs.turns_iff`: the turns from the directions.
* `RibbonGraphB.Diagram.StagedLegs.segStart_lt_segEnd`, `deriv_segment`: the stretches.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open RibbonGraphB.ScreenShear
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The numbers of the states that give the directions of the branches of a leg. -/
def segState : Fin 3 → ℕ :=
  ![4, 2, 0]

/-- **The legs of a germ along staged lines**: the curve of the leg `j` is followed for parameters
in `Icc start (stop j)`, before it the leg is the branch `core j`, and the turns have the times
`turnTime j`, with heights of the sizes `low`, `high` and with the factor `margin` between the
gaps of the stages. -/
structure StagedLegs (D : Diagram A B) where
  /-- The forms of the shears. -/
  forms : ℕ → ℝ × ℝ
  /-- The ratio of their ranges. -/
  ratio : ℝ
  /-- The outer range. -/
  range : ℝ
  /-- The lines. -/
  line : Fin 4 → ℝ × ℝ × ℝ
  /-- The first parameter. -/
  start : ℝ
  /-- The last parameters. -/
  stop : Fin 4 → ℝ
  /-- The scales of the screen. -/
  scale : ℝ × ℝ
  /-- The middle of the screen. -/
  centre : ℝ × ℝ
  /-- The legs as curves of the screen. -/
  leg : ∀ j, D.FollowsCurve (fun s => (staged forms ratio range 1 (s • line j)).2)
    (Icc start (stop j))
  scale_leg : ∀ j, (leg j).scale = scale
  centre_leg : ∀ j, (leg j).centre = centre
  /-- The directions of the lines in the states `4`, `2` and `0`. -/
  up : Fin 4 → Fin 3 → Bool
  up_spec : ∀ j m, 0 < outward (up j m) * (state forms (line j) (segState m)).2.2
  /-- The factor between gaps. -/
  margin : ℝ
  /-- The lower constants of the lines. -/
  low : Fin 4 → ℝ
  /-- The upper constants of the lines. -/
  high : Fin 4 → ℝ
  /-- The times of the turns. -/
  turnTime : Fin 4 → ℕ → ℝ
  pass : ∀ j, IsPass forms ratio range (line j) margin (low j) (high j) (turnTime j)
  margin_pos : 0 < margin
  low_pos : ∀ j, 0 < low j
  start_nonneg : 0 ≤ start
  start_lt : ∀ j, start < low j * (stage forms ratio range 3).width
  lt_stop : ∀ j, high j * (stage forms ratio range 1).width ≤ stop j
  /-- The branches from the coupon. -/
  core : Fin 4 → D.Branch
  core_ribbon : ∀ j, (core j).ribbon = (leg j).ribbon
  core_up : ∀ j, (core j).up = ((leg j).forward == up j 0)
  core_end : ∀ j, (if (leg j).forward then (core j).stop else (core j).start) =
    (leg j).time start

namespace StagedLegs

variable {D : Diagram A B} (G : StagedLegs D)

/-- The curve of a leg. -/
def curve (j : Fin 4) (s : ℝ) : ℝ × ℝ :=
  (staged G.forms G.ratio G.range 1 (s • G.line j)).2

theorem contDiff_height (j : Fin 4) : ContDiff ℝ ∞ fun s => (G.curve j s).2 :=
  (G.leg j).contDiff_curve

/-- Whether the branch `m` of the leg `j` is there: the first always, the other two after turns. -/
def IsSegment (p : Fin 4 × Fin 3) : Prop :=
  p.2 = 0 ∨ p.2 = 1 ∧ G.up p.1 0 ≠ G.up p.1 1 ∨ p.2 = 2 ∧ G.up p.1 1 ≠ G.up p.1 2

instance : DecidablePred G.IsSegment := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The parameter where a branch starts. -/
def segStart : Fin 4 × Fin 3 → ℝ
  | (_, 0) => G.start
  | (j, 1) => G.turnTime j 3
  | (j, 2) => G.turnTime j 1

/-- The parameter where a branch ends: at the next turn, or at the last one. -/
def segEnd : Fin 4 × Fin 3 → ℝ
  | (j, 0) => if G.up j 0 ≠ G.up j 1 then G.turnTime j 3
      else if G.up j 1 ≠ G.up j 2 then G.turnTime j 1 else G.stop j
  | (j, 1) => if G.up j 1 ≠ G.up j 2 then G.turnTime j 1 else G.stop j
  | (j, 2) => G.stop j

theorem state_three (j : Fin 4) :
    (state G.forms (G.line j) 3).2.2 = (state G.forms (G.line j) 2).2.2 := by
  simpa [kept] using (moved_state_succ (g := G.forms) (v := G.line j) 2).2

theorem state_one (j : Fin 4) :
    (state G.forms (G.line j) 1).2.2 = (state G.forms (G.line j) 0).2.2 := by
  simpa [kept] using (moved_state_succ (g := G.forms) (v := G.line j) 0).2

/-- Two values with their signs are of opposite signs exactly when the signs differ. -/
theorem mul_neg_iff_ne {x y : ℝ} {b c : Bool} (hx : 0 < outward b * x) (hy : 0 < outward c * y) :
    x * y < 0 ↔ b ≠ c := by
  have h := mul_pos hx hy
  cases b <;> cases c <;> simp [outward] at h ⊢ <;> linarith

/-- A value of the sign of a direction has that direction. -/
theorem outward_mul_pos {x d : ℝ} {b : Bool} (hx : 0 < outward b * x) (h : 0 < x * d) :
    0 < outward b * d := by
  refine pos_of_mul_pos_left (b := outward b * x) ?_ hx.le
  calc (0 : ℝ) < x * d := h
    _ = outward b * d * (outward b * x) := by
      linear_combination (-(x * d)) * FollowsCurve.outward_mul_self b

/-- **The turn at the stage `3`.** -/
theorem turns_three_iff (j : Fin 4) : Turns G.forms (G.line j) 3 ↔ G.up j 0 ≠ G.up j 1 := by
  have h₀ := G.up_spec j 0
  have h₁ := G.up_spec j 1
  rw [show segState 0 = 4 from rfl] at h₀
  rw [show segState 1 = 2 from rfl, ← G.state_three j] at h₁
  rw [Turns, mul_comm, mul_neg_iff_ne h₀ h₁]
  simp

/-- **The turn at the stage `1`.** -/
theorem turns_one_iff (j : Fin 4) : Turns G.forms (G.line j) 1 ↔ G.up j 1 ≠ G.up j 2 := by
  have h₁ := G.up_spec j 1
  have h₂ := G.up_spec j 2
  rw [show segState 1 = 2 from rfl] at h₁
  rw [show segState 2 = 0 from rfl, ← G.state_one j] at h₂
  rw [Turns, mul_comm, mul_neg_iff_ne h₁ h₂]
  simp

theorem start_lt_three (j : Fin 4) : G.start < G.turnTime j 3 :=
  (G.start_lt j).trans_le ((G.pass j).time_mem 3 (by norm_num) rfl).1

theorem three_lt_one (j : Fin 4) : G.turnTime j 3 < G.turnTime j 1 :=
  ((G.pass j).time_mem 3 (by norm_num) rfl).2.trans (G.pass j).window_lt

theorem one_lt_stop (j : Fin 4) : G.turnTime j 1 < G.stop j :=
  ((G.pass j).time_mem 1 (by norm_num) rfl).2.trans_le (G.lt_stop j)

theorem segStart_lt_segEnd (p : Fin 4 × Fin 3) : G.segStart p < G.segEnd p := by
  obtain ⟨j, m⟩ := p
  have h₀ := G.start_lt_three j
  have h₁ := G.three_lt_one j
  have h₂ := G.one_lt_stop j
  fin_cases m <;> simp only [segStart, segEnd] <;> (try split_ifs) <;> linarith

theorem segment_subset (p : Fin 4 × Fin 3) :
    Icc (G.segStart p) (G.segEnd p) ⊆ Icc G.start (G.stop p.1) := by
  obtain ⟨j, m⟩ := p
  have h₀ := G.start_lt_three j
  have h₁ := G.three_lt_one j
  have h₂ := G.one_lt_stop j
  refine Icc_subset_Icc ?_ ?_ <;> fin_cases m <;> simp only [segStart, segEnd] <;>
    (try split_ifs) <;> linarith

theorem deriv_height (j : Fin 4) (s : ℝ) : deriv (fun s => (G.curve j s).2) s =
    deriv (legHeight G.forms G.ratio G.range (G.line j)) s :=
  rfl

/-- The height climbs or falls along a branch as its direction says. -/
theorem deriv_segment {p : Fin 4 × Fin 3} {s : ℝ}
    (hs : s ∈ Ioo (G.segStart p) (G.segEnd p)) :
    0 < outward (G.up p.1 p.2) * deriv (fun s => (G.curve p.1 s).2) s := by
  obtain ⟨j, m⟩ := p
  have hp := G.pass j
  have sign : ∀ m : Fin 3, ∀ d : ℝ, 0 < (state G.forms (G.line j) (segState m)).2.2 * d →
      0 < outward (G.up j m) * d := fun m d h => outward_mul_pos (G.up_spec j m) h
  have h₁ : G.up j 0 = G.up j 1 →
      0 < outward (G.up j 0) * deriv (fun s => (G.curve j s).2) (G.turnTime j 3) := fun e => by
    have h := hp.deriv_ne 3 (by norm_num) rfl (fun ht => (G.turns_three_iff j).1 ht e)
    rw [G.state_three j] at h
    exact e ▸ sign 1 _ h
  have h₂ : G.up j 1 = G.up j 2 →
      0 < outward (G.up j 1) * deriv (fun s => (G.curve j s).2) (G.turnTime j 1) := fun e => by
    have h := hp.deriv_ne 1 (by norm_num) rfl (fun ht => (G.turns_one_iff j).1 ht e)
    rw [G.state_one j] at h
    exact e ▸ sign 2 _ h
  have hbefore : ∀ s, G.start < s → s < G.turnTime j 3 →
      0 < outward (G.up j 0) * deriv (fun s => (G.curve j s).2) s := fun s hs hs' =>
    sign 0 _ (hp.deriv_before s (G.start_nonneg.trans hs.le) hs')
  have hbetween : ∀ s, G.turnTime j 3 < s → s < G.turnTime j 1 →
      0 < outward (G.up j 1) * deriv (fun s => (G.curve j s).2) s := fun s hs hs' =>
    sign 1 _ (hp.deriv_between s hs hs')
  have hafter : ∀ s, G.turnTime j 1 < s →
      0 < outward (G.up j 2) * deriv (fun s => (G.curve j s).2) s := fun s hs =>
    sign 2 _ (hp.deriv_after s hs)
  obtain ⟨ha, hb⟩ := hs
  fin_cases m <;> simp only [segStart, segEnd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    at ha hb ⊢
  · rcases lt_trichotomy s (G.turnTime j 3) with hlt | rfl | hlt
    · exact hbefore s ha hlt
    · split_ifs at hb with e
      · exact absurd hb (lt_irrefl _)
      all_goals exact h₁ (not_not.1 e)
    split_ifs at hb with e e'
    · exact absurd hb hlt.not_gt
    · rw [not_not.1 e]
      exact hbetween s hlt hb
    rw [not_not.1 e]
    rcases lt_trichotomy s (G.turnTime j 1) with h | rfl | h
    · exact hbetween s hlt h
    · exact h₂ (not_not.1 e')
    · rw [not_not.1 e']
      exact hafter s h
  · split_ifs at hb with e
    · exact hbetween s ha hb
    rcases lt_trichotomy s (G.turnTime j 1) with h | rfl | h
    · exact hbetween s ha h
    · exact h₂ (not_not.1 e)
    · rw [not_not.1 e]
      exact hafter s h
  · exact hafter s ha

/-- The stretch of the curve of a branch. -/
def stretch (p : Fin 4 × Fin 3) : D.Branch :=
  (G.leg p.1).branch (G.segStart_lt_segEnd p) (G.segment_subset p) (G.up p.1 p.2)
    fun _ hs => G.deriv_segment hs

theorem stretch_ends (p : Fin 4 × Fin 3) : (G.stretch p).start =
    (if (G.leg p.1).forward then (G.leg p.1).time (G.segStart p)
      else (G.leg p.1).time (G.segEnd p)) ∧ (G.stretch p).stop =
    (if (G.leg p.1).forward then (G.leg p.1).time (G.segEnd p)
      else (G.leg p.1).time (G.segStart p)) :=
  ⟨rfl, rfl⟩

/-- The slope of the ribbon at the first parameter. -/
theorem deriv_start (j : Fin 4) : 0 < outward ((G.leg j).forward == G.up j 0) *
    (deriv (D.strand (G.leg j).ribbon) ((G.leg j).time G.start)).2.2 := by
  have hlt : G.start < G.stop j :=
    ((G.start_lt_three j).trans (G.three_lt_one j)).trans (G.one_lt_stop j)
  have hd : 0 < outward (G.up j 0) * deriv (fun s => (G.curve j s).2) G.start :=
    outward_mul_pos (G.up_spec j 0) ((G.pass j).deriv_before G.start G.start_nonneg
      (G.start_lt_three j))
  -- the rates agree at the end of the interval too
  have hF := (G.leg j)
  have key : (deriv (D.strand (G.leg j).ribbon) ((G.leg j).time G.start)).2.2 *
      deriv (G.leg j).time G.start =
        (G.leg j).scale.2 * deriv (fun s => (G.curve j s).2) G.start := by
    have hu : UniqueDiffWithinAt ℝ (Icc G.start (G.stop j)) G.start :=
      uniqueDiffOn_Icc hlt _ (left_mem_Icc.2 hlt.le)
    have h₁ := (((G.leg j).hasDerivAt_strand_height ((G.leg j).time G.start)).comp G.start
      (((G.leg j).contDiff.differentiable (by simp) G.start).hasDerivAt)).hasDerivWithinAt
      (s := Icc G.start (G.stop j))
    have h₂ := ((((G.contDiff_height j).differentiable (by simp) G.start).hasDerivAt.const_mul
      (G.leg j).scale.2).const_add (G.leg j).centre.2).hasDerivWithinAt
      (s := Icc G.start (G.stop j))
    exact hu.eq_deriv _ h₁ (h₂.congr (fun y hy => (G.leg j).height_eq hy)
      ((G.leg j).height_eq (left_mem_Icc.2 hlt.le)))
  have ht := (G.leg j).deriv_time G.start (left_mem_Icc.2 hlt.le)
  have hs := mul_pos (G.leg j).scale_pos.2 hd
  rw [mul_left_comm, ← key] at hs
  rw [show outward ((G.leg j).forward == G.up j 0) =
    outward (G.leg j).forward * outward (G.up j 0) by
      cases (G.leg j).forward <;> cases G.up j 0 <;> simp [outward]]
  refine pos_of_mul_pos_left (b := outward (G.leg j).forward * deriv (G.leg j).time G.start) ?_
    ht.le
  refine hs.trans_eq ?_
  linear_combination (-(outward (G.up j 0) * ((deriv (D.strand (G.leg j).ribbon)
    ((G.leg j).time G.start)).2.2 * deriv (G.leg j).time G.start))) *
      FollowsCurve.outward_mul_self (G.leg j).forward

/-- **The branches of the legs**, the first continued to the coupon. -/
def segBranch (p : Fin 4 × Fin 3) : D.Branch :=
  if h : p.2 = 0 then
    if hf : (G.leg p.1).forward then
      (G.core p.1).glue (G.stretch p) (G.core_ribbon p.1)
        (by rw [G.core_up p.1, ← h]; rfl)
        (by
          have e := G.core_end p.1
          rw [if_pos hf] at e
          rw [e, (G.stretch_ends p).1, if_pos hf]
          obtain ⟨j, m⟩ := p
          cases h
          rfl)
        (by
          have e := G.core_end p.1
          rw [if_pos hf] at e
          rw [e, G.core_ribbon p.1, G.core_up p.1]
          exact G.deriv_start p.1)
    else
      (G.stretch p).glue (G.core p.1) (G.core_ribbon p.1).symm
        (by rw [G.core_up p.1, ← h]; rfl)
        (by
          have e := G.core_end p.1
          rw [if_neg hf] at e
          rw [e, (G.stretch_ends p).2, if_neg hf]
          obtain ⟨j, m⟩ := p
          cases h
          rfl)
        (by
          rw [(G.stretch_ends p).2, if_neg hf]
          obtain ⟨j, m⟩ := p
          cases h
          exact G.deriv_start j)
  else G.stretch p

end StagedLegs

end RibbonGraphB.Diagram

end

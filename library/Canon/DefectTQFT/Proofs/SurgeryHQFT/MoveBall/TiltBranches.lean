/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanDrawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TurnShape

/-!
# The branches of a drawing with turns

In the drawing of a side of a plan with turns a straight leg is one branch from its coupon to its
end, and a leg that turns is two: away from its face up to the turn, then back to the end.  The
first branches point up and the second down.  These branches cover the drawing, and the only
horizontal points are the turns, each nondegenerate.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.IsRunning`: the legs run as their directions say and are cut
  in the bands of their faces.
* `DefectTQFT.MoveBall.PatternPlan.tiltBranch`: the branches.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.isCoveredBy_tiltBranch`: they cover.
* `DefectTQFT.MoveBall.PatternPlan.eq_turn_of_deriv_eq_zero`: horizontal points are turns.
* `DefectTQFT.MoveBall.PatternPlan.hasOneHorizontalBetween_tilt`: one turn in a slab.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped Topology
open DefectTQFT.MoveBall (Bands EndTurns)
open DefectTQFT.FrobeniusNetwork (HasOneHorizontalBetween)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable {plan : PatternPlan} {P : Finset (Fin 5)}
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) (σ i : Bool)

/-- **The legs of a side run with their directions**: the rate of a coupon agrees with the
directions of its legs, a leg to the other side is cut in the band of its face, and every leg
reaches its end level. -/
structure IsRunning
    (cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ) :
    Prop where
  signed : ∀ c, 0 < plan.couponRate (plan.places.symm (missed P i c.1)) *
    outward (DualModel.isUpper c.2) *
      outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c)
  late : ∀ c, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c = none →
    1 - band < shareAt (cut c)
  reach : ∀ c, plan.legZ (missed P i c.1) c.2 (TetraSystem.IsDrawnBy.legEnd (cut := cut) c) =
    plan.endLevel P i (missed P i c.1) c.2

variable {σ i} {ht : plan.IsTurning} {E : EndTurns} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}

/-- The legs of a drawable plan run with their directions. -/
theorem isRunning_cuts (hd : plan.IsDrawable P spotOf σ ht E) :
    IsRunning ho σ i (plan.cuts P spotOf i) := by
  refine ⟨fun c => ?_, fun c hm => (past_cut hd ho hm le_rfl ?_).1, fun c => ?_⟩
  · have h := hd.signed i _ (missed_mem P i c.1)
    show 0 < _ * outward (cellSign σ i (missed P i c.1) == DualModel.isUpper c.2)
    cases hc : cellSign σ i (missed P i c.1) <;> cases DualModel.isUpper c.2 <;>
      simp [hc, outward] at h ⊢ <;> linarith
  · exact (legTime_spec hd.coreTilt hd.steep.slow
      (isReached_cutHeight hd.reaching (outer_of_mate_eq_none ho hm)).1).1.2.le
  · cases hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c with
    | some b =>
      have hmem : (missed P i c.1).succAbove c.2 ∈ sideSet P i := by
        by_contra hn
        exact Option.some_ne_none b (hm.symm.trans (dif_neg hn))
      simp only [TetraSystem.IsDrawnBy.legEnd, hm, Option.elim, endLevel, if_pos hmem]
      exact plan.legZ_one _ _
    | none =>
      have hmem : (missed P i c.1).succAbove c.2 ∉ sideSet P i := fun hn =>
        Option.some_ne_none _ ((dif_pos hn).symm.trans hm)
      have hout := outer_of_mate_eq_none ho hm
      simp only [TetraSystem.IsDrawnBy.legEnd, hm, Option.elim, endLevel, if_neg hmem,
        (hd.reaching.outer _ _ hout).2.1]
      exact (legTime_spec hd.coreTilt hd.steep.slow (isReached_cutHeight hd.reaching hout).1).2.1

variable {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}

omit ht E in
/-- Short of the faces the height on a leg is that of the plan. -/
theorem legHeight_eq_legZ (ht : plan.IsTurning) (E : EndTurns)
    (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight ((bands ht).shape.turnedRead E)
        c u =
      columnLevel (plan.legZ (missed P i c.1) c.2 u) := by
  rw [legHeight_eq ho σ ht E, legSpace_system ho σ i c hu, legZ]

/-- The velocity of the height on a leg. -/
theorem deriv_legHeight (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : deriv (((squeezedCells plan.isTilt_tiltMap ho).system σ
        i).legHeight ((bands ht).shape.turnedRead E) c) u =
      deriv columnLevel (plan.legZ (missed P i c.1) c.2 u) *
        deriv (plan.legZ (missed P i c.1) c.2) u := by
  have hev : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight ((bands
      ht).shape.turnedRead E) c =ᶠ[𝓝 u]
      fun v => columnLevel (plan.legZ (missed P i c.1) c.2 v) := by
    filter_upwards [(DualModel.contDiff_leg c.2).continuous.continuousAt.eventually
      (plan.cellChart_squeezedCells_eventuallyEq (missed P i c.1) ho
        (DualModel.leg_mem_openTetrahedron c.2 hu))] with v hv
    exact congrArg (fun x : ℝ × ℝ × ℝ => columnLevel x.2.2) hv
  rw [hev.deriv_eq]
  exact (((hasDerivAt_columnLevel _).differentiableAt.hasDerivAt).comp u
    (differentiableAt_legZ (plan := plan) (k := missed P i c.1) (j := c.2) hu).hasDerivAt).deriv

variable (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hrun : IsRunning ho σ i cut)
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)

include hrun in
/-- A leg turns when its face is against its direction. -/
theorem slotSign_eq_outgoing
    (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) :
    (plan.IsTurned (missed P i c.1) c.2 →
        plan.slotSign (missed P i c.1) c.2 = -outward (((squeezedCells plan.isTilt_tiltMap
            ho).system σ i).outgoing c)) ∧
      (¬ plan.IsTurned (missed P i c.1) c.2 →
        plan.slotSign (missed P i c.1) c.2 = outward (((squeezedCells plan.isTilt_tiltMap
            ho).system σ i).outgoing c)) := by
  have h₀ := hrun.signed c
  constructor <;> intro h₁ <;> simp only [IsTurned, not_lt] at h₁ <;>
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign (missed P i c.1) c.2) with e | e <;>
    rcases (abs_eq zero_le_one).1 (DualModel.abs_outward (((squeezedCells plan.isTilt_tiltMap
        ho).system σ i).outgoing c)) with e' | e' <;>
    rw [e] at h₁ ⊢ <;> rw [e'] at h₀ ⊢ <;> linarith

include hrun in
/-- The end of a leg in the drawing is in the band of its face. -/
theorem band_lt_legEnd (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) :
    1 - band < shareAt (TetraSystem.IsDrawnBy.legEnd (cut := cut) c) := by
  cases hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c with
  | none =>
    simp only [TetraSystem.IsDrawnBy.legEnd, hm, Option.elim]
    exact hrun.late c hm
  | some a =>
    simp only [TetraSystem.IsDrawnBy.legEnd, hm, Option.elim, shareAt_one, band]
    norm_num

include hc hs in
/-- A turn is short of the band of the face. -/
theorem shareAt_turnTime_lt {k : Fin 5} {j : Fin 4} (hn : plan.IsTurned k j) :
    shareAt (plan.turnTime k j) < 1 - band := by
  obtain ⟨hu₀, -, hd, -⟩ := turnTime_spec hc hs hn
  by_contra hle
  have := slotSign_mul_deriv_band (plan := plan) (k := k) (j := j)
    ⟨by linarith [hu₀.1], hu₀.2⟩ (not_lt.1 hle)
  rw [hd, mul_zero] at this
  exact lt_irrefl _ this

include hc hs hrun in
/-- A leg turns before its end. -/
theorem turnTime_lt_legEnd
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) :
    plan.turnTime (missed P i c.1) c.2 < TetraSystem.IsDrawnBy.legEnd (cut := cut) c :=
  strictMono_shareAt.lt_iff_lt.1
    ((shareAt_turnTime_lt hc hs hn).trans (band_lt_legEnd ho hrun c))

/-- The end of the first branch of a leg: the turn, or the end. -/
def firstEnd (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    (cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ) : ℝ :=
  min (plan.turnTime (missed P i c.1) c.2) (TetraSystem.IsDrawnBy.legEnd (cut := cut) c)

include hc hs h in
theorem firstEnd_of_straight
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : ¬ plan.IsTurned (missed P i c.1) c.2) :
    firstEnd ho c cut = TetraSystem.IsDrawnBy.legEnd (cut := cut) c := by
  rw [firstEnd, turnTime_eq_one hc hs hn, min_eq_right (h.legEnd_mem c).2.1.2]

include hc hs hrun in
theorem firstEnd_of_turned
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) :
    firstEnd ho c cut = plan.turnTime (missed P i c.1) c.2 :=
  min_eq_left (turnTime_lt_legEnd ho hc hs hrun hn).le

include hc hs h in
theorem firstEnd_pos (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) :
    0 < firstEnd ho c cut := by
  refine lt_min ?_ (h.legEnd_mem c).1
  by_cases hn : plan.IsTurned (missed P i c.1) c.2
  · linarith [(turnTime_spec hc hs hn).1.1]
  · rw [turnTime_eq_one hc hs hn]
    norm_num

include hc hs hrun in
/-- Up to its turn a leg moves in its direction. -/
theorem outward_mul_deriv_pos
    (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hu' : u ≤ firstEnd ho c cut)
    (hne : plan.IsTurned (missed P i c.1) c.2 → u ≠ plan.turnTime (missed P i c.1) c.2) :
    0 < outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) * deriv
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight ((bands
            ht).shape.turnedRead E) c) u := by
  rw [deriv_legHeight ho c hu, mul_left_comm]
  refine mul_pos (deriv_columnLevel_pos _) ?_
  obtain ⟨e₁, e₀⟩ := slotSign_eq_outgoing ho hrun c
  by_cases hn : plan.IsTurned (missed P i c.1) c.2
  · rw [firstEnd_of_turned ho hc hs hrun hn] at hu'
    have := (turnTime_spec hc hs hn).2.1 u ⟨hu.1, lt_of_le_of_ne hu' (hne hn)⟩
    rw [e₁ hn] at this
    linarith
  · rw [← e₀ hn]
    exact legZ_deriv_straight hc hs hn hu

include hc hs hrun in
/-- After its turn a leg moves against its direction. -/
theorem outward_mul_deriv_pos_of_turn
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) {u : ℝ}
    (hu : u ∈ Ioo (plan.turnTime (missed P i c.1) c.2) 1) :
    0 < outward (!((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) * deriv
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight ((bands
            ht).shape.turnedRead E) c) u := by
  obtain ⟨hu₀, -, -, h₃, -⟩ := turnTime_spec hc hs hn
  rw [deriv_legHeight ho c ⟨by linarith [hu₀.1, hu.1], hu.2⟩, mul_left_comm]
  refine mul_pos (deriv_columnLevel_pos _) ?_
  have := h₃ u hu
  rw [(slotSign_eq_outgoing ho hrun c).1 hn] at this
  cases hb : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c <;> simp only [hb,
      outward, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul, neg_neg] at this ⊢ <;>
    exact this

variable [RightRigidCategory C]

omit [RightRigidCategory C] in
include hc hs hrun h in
theorem first_stretch (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (firstEnd ho c cut)) :
    0 < outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c) * deriv
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight ((bands
            ht).shape.turnedRead E) c) u :=
  outward_mul_deriv_pos (ht := ht) (E := E) ho hc hs hrun c
    ⟨hu.1.le, hu.2.trans_le ((min_le_right _ _).trans (h.legEnd_mem c).2.1.2)⟩ hu.2.le
    fun _ => ((hu.2.trans_le (min_le_left _ _)).ne)

/-- **The first branch of a leg.** -/
def firstBranch (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) :
    h.drawing.Branch :=
  h.legBranch c (firstEnd_pos ho hc hs h c) le_rfl
    ((min_le_right _ _).trans (h.legEnd_mem c).2.1.2)
    (fun hm => (min_le_right _ _).trans ((h.legEnd_mem c).2.2 hm)) (((squeezedCells
        plan.isTilt_tiltMap ho).system σ i).outgoing c)
    fun _ hu => first_stretch ho hc hs hrun h c hu

/-- **The branch of a leg after its turn.** -/
def secondBranch (c : {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 //
    plan.IsTurned (missed P i c.1) c.2}) : h.drawing.Branch :=
  h.legBranch c.1 (turnTime_lt_legEnd ho hc hs hrun c.2)
    (by linarith [(turnTime_spec hc hs c.2).1.1]) (h.legEnd_mem c.1).2.1.2 (h.legEnd_mem c.1).2.2
    (!((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c.1) fun _ hu =>
        outward_mul_deriv_pos_of_turn ho hc hs hrun c.2
      ⟨hu.1, hu.2.trans_le (h.legEnd_mem c.1).2.1.2⟩

/-- The indices of the branches. -/
abbrev TiltIndex (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) (σ i : Bool) : Type :=
  (Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4) ⊕
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 //
      plan.IsTurned (missed P i c.1) c.2}

/-- **The branches of the drawing.** -/
def tiltBranch : TiltIndex ho σ i → h.drawing.Branch :=
  Sum.elim (firstBranch ho hc hs hrun h) (secondBranch ho hc hs hrun h)

/-- The leg of a branch. -/
def tiltLeg
    : TiltIndex ho σ i → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 :=
  Sum.elim id Subtype.val

/-- The parameters of the leg on a branch. -/
def tiltTimes (cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ) :
    TiltIndex ho σ i → Set ℝ :=
  Sum.elim (fun c => Icc 0 (firstEnd ho c cut)) fun c =>
    Icc (plan.turnTime (missed P i c.1.1) c.1.2) (TetraSystem.IsDrawnBy.legEnd (cut := cut) c.1)

/-- First branches point up, second ones down, in the colour of the face. -/
theorem sign_tiltBranch (a : TiltIndex ho σ i) :
    (tiltBranch ho hc hs hrun h a).sign = a.isLeft ∧
      h.drawing.colouring.ribbon (tiltBranch ho hc hs hrun h a).ribbon = d.obj (tiltLeg ho a) := by
  rcases a with c | c <;> constructor <;>
    simp only [tiltBranch, tiltLeg, Sum.elim_inl, Sum.elim_inr, id_eq] <;>
    first | unfold firstBranch | unfold secondBranch
  · exact (h.sign_legBranch ..).trans (by simp)
  · exact h.colour_legBranch ..
  · refine (h.sign_legBranch ..).trans ?_
    cases ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c.1 <;> rfl
  · exact h.colour_legBranch ..

/-- The times of a branch are those of the points of its stretch. -/
theorem mem_tiltBranch_iff (a : TiltIndex ho σ i) {s : ℝ} :
    s ∈ Icc (tiltBranch ho hc hs hrun h a).start (tiltBranch ho hc hs hrun h a).stop ↔
      ∃ u ∈ tiltTimes ho cut a, s = ((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam
          cut (tiltLeg ho a) u := by
  rcases a with c | c <;>
    simp only [tiltBranch, tiltTimes, tiltLeg, Sum.elim_inl, Sum.elim_inr, id_eq]
  · unfold firstBranch; exact h.mem_legBranch_iff ..
  · unfold secondBranch; exact h.mem_legBranch_iff ..

omit [RightRigidCategory C] in
include hc hs h in
theorem tiltTimes_subset (a : TiltIndex ho σ i) {u : ℝ} (hu : u ∈ tiltTimes ho cut a) :
    u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut (tiltLeg ho a) := by
  rcases a with c | c
  · exact (h.mem_legTimes_iff c).2 ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  · exact (h.mem_legTimes_iff c.1).2 ⟨(by linarith [(turnTime_spec hc hs c.2).1.1, hu.1]), hu.2⟩

/-- A point of a branch is a point of its leg, in space. -/
theorem exists_point_tiltBranch (a : TiltIndex ho σ i) {s : ℝ}
    (hs' : s ∈ Icc (tiltBranch ho hc hs hrun h a).start (tiltBranch ho hc hs hrun h a).stop) :
    ∃ u ∈ tiltTimes ho cut a, s = ((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam
        cut (tiltLeg ho a) u ∧
      h.drawing.strand (tiltBranch ho hc hs hrun h a).ribbon s =
        ((bands ht).shape.turnedRead E) (plan.cellSpace (missed P i (tiltLeg ho a).1) (leg
            (tiltLeg ho a).2 u)) := by
  obtain ⟨u, hu, rfl⟩ := (mem_tiltBranch_iff ho hc hs hrun h a).1 hs'
  have hu' := tiltTimes_subset ho hc hs h a hu
  refine ⟨u, hu, rfl, ?_⟩
  rcases a with c | c <;>
    exact ((h.strand_readParam _ hu'.1 hu'.2).2).trans
      (congrArg ((bands ht).shape.turnedRead E) (legSpace_system ho σ i _ hu'.1))

/-- **The branches cover the drawing.** -/
theorem isCoveredBy_tiltBranch : h.drawing.IsCoveredBy 0 1 (tiltBranch ho hc hs hrun h) := by
  refine h.isCoveredBy_drawing _ fun c u hu hle _ => ?_
  rcases le_or_gt u (firstEnd ho c cut) with hle' | hlt
  · exact ⟨Sum.inl c, rfl, (mem_tiltBranch_iff ho hc hs hrun h (Sum.inl c)).2
      ⟨u, ⟨hu.1, hle'⟩, rfl⟩⟩
  have hend := ((h.mem_legTimes_iff c).1 ⟨hu, hle⟩).2
  have hn : plan.IsTurned (missed P i c.1) c.2 := by
    by_contra hn
    rw [firstEnd_of_straight ho hc hs h hn] at hlt
    linarith
  rw [firstEnd_of_turned ho hc hs hrun hn] at hlt
  exact ⟨Sum.inr ⟨c, hn⟩, rfl,
    (mem_tiltBranch_iff ho hc hs hrun h (Sum.inr ⟨c, hn⟩)).2 ⟨u, ⟨hlt.le, hend⟩, rfl⟩⟩

/-- The least height of a first branch and of a second. -/
theorem bottom_tiltBranch (a : TiltIndex ho σ i) : (tiltBranch ho hc hs hrun h a).bottom =
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight ((bands ht).shape.turnedRead E)
        (tiltLeg ho a) (a.elim
      (fun c => if ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c then 0 else
          firstEnd ho c cut)
      fun c => if (!((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c.1) = true then
          plan.turnTime (missed P i c.1.1) c.1.2
        else TetraSystem.IsDrawnBy.legEnd (cut := cut) c.1) := by
  rcases a with c | c <;>
    simp only [tiltBranch, tiltLeg, Sum.elim_inl, Sum.elim_inr, id_eq]
  · unfold firstBranch; exact h.bottom_legBranch ..
  · unfold secondBranch; exact h.bottom_legBranch ..

/-- The greatest height of a first branch and of a second. -/
theorem top_tiltBranch (a : TiltIndex ho σ i) : (tiltBranch ho hc hs hrun h a).top =
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legHeight ((bands ht).shape.turnedRead E)
        (tiltLeg ho a) (a.elim
      (fun c => if ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c then firstEnd
          ho c cut else 0)
      fun c => if (!((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing c.1) = true then
          TetraSystem.IsDrawnBy.legEnd (cut := cut) c.1
        else plan.turnTime (missed P i c.1.1) c.1.2) := by
  rcases a with c | c <;>
    simp only [tiltBranch, tiltLeg, Sum.elim_inl, Sum.elim_inr, id_eq]
  · unfold firstBranch; exact h.top_legBranch ..
  · unfold secondBranch; exact h.top_legBranch ..

omit [RightRigidCategory C] in
include hc hs hrun in
/-- **The only horizontal points are turns**, when no face is in the band of a coupon. -/
theorem eq_turn_of_deriv_eq_zero
    (hface : ∀ c, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c ≠ none → 1 / 50 <
        |faceLevel (plan.places.symm (missed P i c.1))
      (faceSlot plan.places (missed P i c.1) c.2) -
        middleLevel (plan.places.symm (missed P i c.1))|)
    (r : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).dualGraph.ribbons) {s : ℝ} (hs'
        : s ∈ Icc (0 : ℝ) 1)
    (h0 : (deriv (h.strand r) s).2.2 = 0) :
    ∃ c, plan.IsTurned (missed P i c.1) c.2 ∧ r = ((squeezedCells plan.isTilt_tiltMap ho).system
        σ i).arcEquiv (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcOf c) ∧
      s = ((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c (plan.turnTime
          (missed P i c.1) c.2) := by
  obtain ⟨c, u, hu, hle, -, rfl, rfl⟩ := h.exists_point r hs'
  rcases hu.2.lt_or_eq with hlt | rfl
  · obtain ⟨k, hk, e⟩ := h.exists_deriv_height c ⟨hu.1, hlt⟩ hle
    rw [e] at h0
    have hd := (mul_eq_zero.1 h0).resolve_left fun e' => by simp [e'] at hk
    have hend := ((h.mem_legTimes_iff c).1 ⟨hu, hle⟩).2
    by_cases hn : plan.IsTurned (missed P i c.1) c.2
    · refine ⟨c, hn, rfl, congrArg (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam
        cut c) ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · have := outward_mul_deriv_pos (ht := ht) (E := E) ho hc hs hrun c ⟨hu.1, hlt⟩
          (h'.le.trans_eq (firstEnd_of_turned ho hc hs hrun hn).symm) fun _ => hne
        rw [hd, mul_zero] at this
        exact lt_irrefl _ this
      · have := outward_mul_deriv_pos_of_turn (ht := ht) (E := E) ho hc hs hrun hn ⟨h', hlt⟩
        rw [hd, mul_zero] at this
        exact lt_irrefl _ this
    · have := outward_mul_deriv_pos (ht := ht) (E := E) ho hc hs hrun c ⟨hu.1, hlt⟩
        (hend.trans_eq (firstEnd_of_straight ho hc hs h hn).symm) fun e => absurd e hn
      rw [hd, mul_zero] at this
      exact absurd this (lt_irrefl _)
  cases hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c with
  | none => linarith [hle hm, (h.cut_mem c hm).2]
  | some b =>
    refine absurd h0 (TetraSystem.IsDrawnBy.deriv_height_ne_zero_face h c (by simp [hm])
      (plan.faceSpot (missed P i c.1) c.2) (middleLevel (plan.places.symm (missed P i c.1))) ?_
      fun w hw hfar => ?_)
    · rw [legSpace_system ho σ i c ⟨zero_le_one, le_rfl⟩, ← legZ, plan.legZ_one]
      exact hface c (by simp [hm])
    · rw [legSpace_system ho σ i c hw] at hfar ⊢
      have e := plan.cellSpace_leg_vertical (missed P i c.1) hc hs.slow c.2 hw
        (lt_of_lt_of_le (by norm_num) hfar)
      exact Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg Prod.snd e :) rfl)

omit [RightRigidCategory C] in
include hc hs hrun in
/-- A turn is nondegenerate. -/
theorem iteratedDeriv_turn_ne_zero
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) :
    iteratedDeriv 2 (fun s => (h.strand (((squeezedCells plan.isTilt_tiltMap ho).system σ
        i).arcEquiv (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcOf c)) s).2.2)
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c (plan.turnTime (missed
          P i c.1) c.2)) ≠ 0 := by
  obtain ⟨a, b, hab, hkl⟩ := TetraSystem.readParam_affine (cut := cut) h.cut_mem c
  have ha : a ≠ 0 := fun e => by simp [e] at hab
  set k := missed P i c.1
  set u₀ := plan.turnTime k c.2
  obtain ⟨hu₀, -, -, -, h₄⟩ := turnTime_spec hc hs hn
  have hlt := turnTime_lt_legEnd ho hc hs hrun hn
  have hzu : |plan.legZ k c.2 u₀ - middleLevel (plan.places.symm k)| ≤ 1 / 160 :=
    abs_legZ_sub_le hc hs.slow ⟨by linarith [hu₀.1], hu₀.2⟩
      (by linarith [shareAt_turnTime_lt hc hs hn])
  have hz : plan.legZ k c.2 u₀ ∈ Ioo (1 / 4 : ℝ) (15 / 4) := by
    obtain ⟨m₀, m₁⟩ := DefectTQFT.MoveBall.middleLevel_mem_Icc (plan.places.symm k)
    obtain ⟨z₀, z₁⟩ := abs_le.1 hzu
    constructor <;> linarith
  -- near the turn the height is linear in the level of the plan
  have hnear : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo (0 : ℝ) 1 ∧ u < TetraSystem.IsDrawnBy.legEnd (cut := cut) c ∧
      plan.legZ k c.2 u ∈ Ioo (1 / 4 : ℝ) (15 / 4) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show u₀ ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hu₀.1], hu₀.2⟩),
      eventually_lt_nhds hlt,
      (differentiableAt_legZ (plan := plan) (k := k) (j := c.2)
        ⟨by linarith [hu₀.1], hu₀.2⟩).continuousAt.eventually (isOpen_Ioo.mem_nhds hz)]
      with u hu hu' hu''
    exact ⟨hu, hu', hu''⟩
  set g : ℝ → ℝ := fun s => 2 / 7 * (plan.legZ k c.2 (a⁻¹ * (s - b)) - 1 / 4) with hg
  have hev : (fun s => (h.strand (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcEquiv
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcOf c)) s).2.2)
      =ᶠ[𝓝 (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c u₀)] g := by
    have hinv : Tendsto (fun s => a⁻¹ * (s - b)) (𝓝 (((squeezedCells plan.isTilt_tiltMap
        ho).system σ i).readParam cut c u₀)) (𝓝 u₀) := by
      have := (show Continuous fun s : ℝ => a⁻¹ * (s - b) by fun_prop).tendsto
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c u₀)
      rwa [hkl, add_sub_cancel_right, inv_mul_cancel_left₀ ha, ← hkl] at this
    filter_upwards [hinv.eventually hnear] with s hs''
    obtain ⟨hu, hu', hu''⟩ := hs''
    have hmem := (h.mem_legTimes_iff c).2 ⟨hu.1.le, hu'.le⟩
    have e := (h.strand_readParam c hmem.1 hmem.2).2
    rw [hkl, mul_inv_cancel_left₀ ha, sub_add_cancel] at e
    rw [e, hg]
    dsimp only
    rw [← columnLevel_of_mem ⟨hu''.1.le, hu''.2.le⟩,
      ← legHeight_eq_legZ ho ht E c hmem.1]
    rfl
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv g = fun s => 2 / 7 * (a⁻¹ * deriv (plan.legZ k c.2) (a⁻¹ * (s - b))) := by
    funext s
    rw [hg, deriv_const_mul_field, deriv_sub_const,
      deriv_comp_sub_const (f := fun x => plan.legZ k c.2 (a⁻¹ * x)), deriv_comp_mul_left,
      smul_eq_mul]
  rw [hd, deriv_const_mul_field, deriv_const_mul_field,
    deriv_comp_sub_const (f := fun x => deriv (plan.legZ k c.2) (a⁻¹ * x)), deriv_comp_mul_left,
    smul_eq_mul, hkl, add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h₄
  exact mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero ha)
    (mul_ne_zero (inv_ne_zero ha) h₄))

include hc hs hrun in
/-- **One turn in a slab.** -/
theorem hasOneHorizontalBetween_tilt
    (hface : ∀ c, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c ≠ none → 1 / 50 <
        |faceLevel (plan.places.symm (missed P i c.1))
      (faceSlot plan.places (missed P i c.1) c.2) -
        middleLevel (plan.places.symm (missed P i c.1))|)
    {z z' : ℝ} {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2)
    (hin : plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∈ Ioo z z')
    (hout : ∀ c', c' ≠ c → plan.IsTurned (missed P i c'.1) c'.2 →
      plan.legZ (missed P i c'.1) c'.2 (plan.turnTime (missed P i c'.1) c'.2) ∉ Icc z z') :
    HasOneHorizontalBetween h.drawing (columnLevel z) (columnLevel z') := by
  have hmem : ∀ {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4},
      plan.IsTurned (missed P i c.1) c.2 →
      plan.turnTime (missed P i c.1) c.2 ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ
          i).legTimes cut c := fun {c} hn =>
    (h.mem_legTimes_iff c).2 ⟨by linarith [(turnTime_spec hc hs hn).1.1],
      (turnTime_lt_legEnd ho hc hs hrun hn).le⟩
  have hheight : ∀ {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
      (hn : plan.IsTurned (missed P i c.1) c.2),
      (h.strand (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcEquiv (((squeezedCells
          plan.isTilt_tiltMap ho).system σ i).arcOf c))
          (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c (plan.turnTime
              (missed P i c.1) c.2))).2.2 =
        columnLevel (plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2)) :=
    fun {c} hn => by
      rw [(h.strand_readParam c (hmem hn).1 (hmem hn).2).2]
      exact legHeight_eq_legZ ho ht E c (hmem hn).1
  intro r s hs' hz h0
  obtain ⟨c', hn', rfl, rfl⟩ := eq_turn_of_deriv_eq_zero ho hc hs hrun h hface r hs' h0
  have hz' : plan.legZ (missed P i c'.1) c'.2 (plan.turnTime (missed P i c'.1) c'.2) ∈
      Icc z z' := by
    have hz₂ : (h.strand _ _).2.2 ∈ _ := hz
    rw [hheight hn'] at hz₂
    exact ⟨strictMono_columnLevel.le_iff_le.1 hz₂.1, strictMono_columnLevel.le_iff_le.1 hz₂.2⟩
  obtain rfl : c' = c := by_contra fun hne => hout c' hne hn' hz'
  refine ⟨?_, iteratedDeriv_turn_ne_zero ho hc hs hrun h hn, fun r' s' hs'' hz'' h0' => ?_⟩
  · show (h.strand _ _).2.2 ∈ _
    rw [hheight hn]
    exact ⟨strictMono_columnLevel hin.1, strictMono_columnLevel hin.2⟩
  · obtain ⟨c'', hn'', rfl, rfl⟩ := eq_turn_of_deriv_eq_zero ho hc hs hrun h hface r' hs'' h0'
    have hz₃ : plan.legZ (missed P i c''.1) c''.2 (plan.turnTime (missed P i c''.1) c''.2) ∈
        Icc z z' := by
      have hz₂ : (h.strand _ _).2.2 ∈ _ := hz''
      rw [hheight hn''] at hz₂
      exact ⟨strictMono_columnLevel.le_iff_le.1 hz₂.1, strictMono_columnLevel.le_iff_le.1 hz₂.2⟩
    obtain rfl : c'' = c' := by_contra fun hne => hout c'' hne hn'' hz₃
    exact ⟨rfl, rfl⟩

end DefectTQFT.MoveBall.PatternPlan

end

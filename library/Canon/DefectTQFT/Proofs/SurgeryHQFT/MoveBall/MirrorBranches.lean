/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorDrawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plumb
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.UpsideDown

/-!
# The branches of the drawing of a mirror image

The drawing of the mirror image of five cells is the original one upside down, every ribbon run
the other way, and the branch of a leg is over the branch of that leg.  So rows, covers and slabs
of the original are those of the mirror image by `RibbonGraphB.Diagram.IsUpsideDown`.

## Main definitions

* `DefectTQFT.MoveBall.FiveCells.ribbonEquivMirror`: the ribbons of the mirror image are the
  ribbons.

## Main results

* `DefectTQFT.MoveBall.FiveCells.isUpsideDown_mirror`: the mirrored drawing is the drawing upside
  down.
* `DefectTQFT.MoveBall.FiveCells.branch_legBranch_mirror`,
  `DefectTQFT.MoveBall.FiveCells.branch_risingBranch_mirror`: its branches of legs.
* `DefectTQFT.MoveBall.FiveCells.branch_end_mirror`: where branches end at coupons.
* `DefectTQFT.MoveBall.FiveCells.isRising_mirror`: the legs of the mirror image rise.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ i : Bool)

/-- The ports of the mirror image on one side are those of the cells on the other. -/
theorem port_mirror (t : Fin (F.mirror.system (!σ) i).card) (top : Bool) (k : Fin 2) :
    (F.mirror.system (!σ) i).port t top k = (F.system σ i).port t (!top) k := by
  have hs : (F.mirror.system (!σ) i).positive t = !(F.system σ i).positive t := cellSign_not σ i _
  simp only [TetraSystem.port, hs]
  cases (F.system σ i).positive t <;> cases top <;> rfl

theorem legHeight_mirror (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (c : Fin (F.mirror.system (!σ) i).card × Fin 4) (u : ℝ) :
    (F.mirror.system (!σ) i).legHeight (fun x => upsideDown (f (MoveBall.mirror x))) c u =
      1 - (F.system σ i).legHeight f c u := by
  simp only [TetraSystem.legHeight, F.spaceChart_mirror σ i c.1, mirror_mirror]
  rfl

theorem readParam_mirror (cut : Fin (F.system σ i).card × Fin 4 → ℝ)
    (c : Fin (F.mirror.system (!σ) i).card × Fin 4) (u : ℝ) :
    (F.mirror.system (!σ) i).readParam cut c u = 1 - (F.system σ i).readParam cut c u := by
  cases hm : (F.system σ i).mate c with
  | none =>
    have hm' : (F.mirror.system (!σ) i).mate c = none := hm
    simp only [TetraSystem.readParam, hm, hm', Option.elim, F.outgoing_mirror σ i c]
    cases (F.system σ i).outgoing c <;> simp
  | some b =>
    have hm' : (F.mirror.system (!σ) i).mate c = some b := hm
    simp only [TetraSystem.readParam, hm, hm', Option.elim, F.outgoing_mirror σ i c]
    cases (F.system σ i).outgoing c <;> simp

/-- The ribbon of a face of the mirror image is over the ribbon of the face. -/
theorem arcOf_arcOf_mirror (c : Fin (F.mirror.system (!σ) i).card × Fin 4) :
    (F.system σ i).arcOf ((F.mirror.system (!σ) i).arcOf c).1 = (F.system σ i).arcOf c := by
  by_cases hc : (F.mirror.system (!σ) i).IsArc c
  · rw [TetraSystem.arcOf_of_isArc _ hc]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hc).2
    rw [TetraSystem.arcOf_val_of_not _ hc hb]
    exact (TetraSystem.arcOf_eq_of_mate (T := F.system σ i) hb).symm

/-- The ribbon of a face of the mirror image depends only on the ribbon of the face. -/
theorem mirror_arcOf_arcOf (c : Fin (F.system σ i).card × Fin 4) :
    (F.mirror.system (!σ) i).arcOf ((F.system σ i).arcOf c).1 =
      (F.mirror.system (!σ) i).arcOf c := by
  by_cases hc : (F.system σ i).IsArc c
  · rw [TetraSystem.arcOf_of_isArc _ hc]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (not_or.1 hc).2
    rw [TetraSystem.arcOf_val_of_not _ hc hb]
    exact (TetraSystem.arcOf_eq_of_mate (T := F.mirror.system (!σ) i) hb).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {cut : Fin (F.system σ i).card × Fin 4 → ℝ} {d : (F.system σ i).DualData C} {A B : Boundary C}
  (h : (F.system σ i).IsDrawnBy f cut d A B) (hreg : (F.mirror.system (!σ) i).IsInnerRegular)
  (d' : (F.mirror.system (!σ) i).DualData C) (hobj : ∀ a, d'.obj a = d.obj a)
include h hreg

omit hreg in
/-- The lower corner of a coupon of the mirror image. -/
theorem readSquare_low_mirror (t : Fin (F.mirror.system (!σ) i).card) :
    ((F.mirror.system (!σ) i).readSquare (fun x => upsideDown (f (MoveBall.mirror x)))
        t (0, 0)).2.2 = 1 - ((F.system σ i).readSquare f t (1, 1)).2.2 := by
  rw [F.readSquare_mirror σ i f t, upsideDown, (h.upright t).2.2 _ (by simp [unitSquare])]
  simp [TetraSystem.drawnPlaque]

omit hreg in
/-- The upper corner of a coupon of the mirror image. -/
theorem readSquare_high_mirror (t : Fin (F.mirror.system (!σ) i).card) :
    ((F.mirror.system (!σ) i).readSquare (fun x => upsideDown (f (MoveBall.mirror x)))
        t (1, 1)).2.2 = 1 - ((F.system σ i).readSquare f t (0, 0)).2.2 := by
  rw [F.readSquare_mirror σ i f t, upsideDown, (h.upright t).2.2 _ (by simp [unitSquare])]
  simp [TetraSystem.drawnPlaque]

/-- A ribbon of the mirror image is the ribbon of the same face upside down, run backwards. -/
theorem strand_mirror (c : Fin (F.mirror.system (!σ) i).card × Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (F.isDrawnBy_mirror σ i h hreg d' hobj).strand
        ((F.mirror.system (!σ) i).arcEquiv ((F.mirror.system (!σ) i).arcOf c)) s =
      upsideDown (h.strand ((F.system σ i).arcEquiv ((F.system σ i).arcOf c)) (1 - s)) := by
  refine ((F.isDrawnBy_mirror σ i h hreg d' hobj).strand_eq _ hs).trans ?_
  rw [Equiv.symm_apply_apply,
    (readCurves_mirror h hreg ((F.mirror.system (!σ) i).arcOf c).2 hs).1,
    F.arcOf_arcOf_mirror σ i c]
  refine congrArg upsideDown (Eq.trans ?_
    (h.strand_eq _ ⟨by linarith [hs.2], by linarith [hs.1]⟩).symm)
  rw [Equiv.symm_apply_apply]

omit h hreg in
/-- **The ribbons of the mirror image** are the ribbons of the same faces. -/
def ribbonEquivMirror :
    Fin (F.mirror.system (!σ) i).dualGraph.ribbons ≃ Fin (F.system σ i).dualGraph.ribbons :=
  (F.mirror.system (!σ) i).arcEquiv.symm.trans <| Equiv.trans
    { toFun := fun a => (F.system σ i).arcOf a.1
      invFun := fun a => (F.mirror.system (!σ) i).arcOf a.1
      left_inv := fun a => (F.mirror_arcOf_arcOf σ i a.1).trans (TetraSystem.arcOf_of_isArc _ a.2)
      right_inv := fun a =>
        (F.arcOf_arcOf_mirror σ i a.1).trans (TetraSystem.arcOf_of_isArc _ a.2) }
    (F.system σ i).arcEquiv

omit h hreg in
theorem ribbonEquivMirror_arcOf (c : Fin (F.mirror.system (!σ) i).card × Fin 4) :
    F.ribbonEquivMirror σ i ((F.mirror.system (!σ) i).arcEquiv
      ((F.mirror.system (!σ) i).arcOf c)) =
        (F.system σ i).arcEquiv ((F.system σ i).arcOf c) :=
  (congrArg (fun a : (F.mirror.system (!σ) i).Arc =>
    (F.system σ i).arcEquiv ((F.system σ i).arcOf a.1)) (Equiv.symm_apply_apply _ _)).trans
    (congrArg _ (F.arcOf_arcOf_mirror σ i c))

variable [RightRigidCategory C]

/-- **The drawing of the mirror image is the drawing upside down.** -/
theorem isUpsideDown_mirror :
    (F.isDrawnBy_mirror σ i h hreg d' hobj).drawing.IsUpsideDown h.drawing
      (F.ribbonEquivMirror σ i) where
  strand r s hs := by
    obtain ⟨a, rfl⟩ := (F.mirror.system (!σ) i).arcEquiv.surjective r
    rw [show a = (F.mirror.system (!σ) i).arcOf a.1 from
      (TetraSystem.arcOf_of_isArc _ a.2).symm]
    exact (F.strand_mirror σ i h hreg d' hobj a.1 hs).trans
      (congrArg (fun r => upsideDown (h.strand r (1 - s)))
        (F.ribbonEquivMirror_arcOf σ i a.1).symm)
  dir _ := rfl
  colour r :=
    (hobj ((F.mirror.system (!σ) i).arcEquiv.symm r).1).trans
      ((d.obj_arcOf _).symm.trans
        (congrArg (fun x : (F.system σ i).Arc => d.obj x.1)
          ((F.system σ i).arcEquiv.symm_apply_apply _).symm))
  plaque x q hq := by
    have hq' : (q.1, 1 - q.2) ∈ unitSquare := ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
    refine ⟨x, _, hq', ?_⟩
    show ((F.mirror.system (!σ) i).drawnPlaque
        (fun x => upsideDown (f (MoveBall.mirror x))) x q).2.2 =
      1 - ((F.system σ i).drawnPlaque f x (q.1, 1 - q.2)).2.2
    rw [← ((F.isDrawnBy_mirror σ i h hreg d' hobj).upright x).2.2 q hq,
      F.readSquare_mirror σ i f x, (h.upright x).2.2 _ hq']
    rfl

/-- **The end at a coupon**: a branch that starts at the top of a coupon is under one that stops
at the bottom of the coupon of the mirror image. -/
theorem branch_end_mirror {β : h.drawing.Branch} (t : Fin (F.system σ i).card) (k : Fin 2)
    (hk : β.ribbon = (F.system σ i).arcEquiv
      ((F.system σ i).arcOf (t, (F.system σ i).port t true k)))
    (h₀ : β.start = 0) :
    ((F.isUpsideDown_mirror σ i h hreg d' hobj).branch β).ribbon =
        (F.mirror.system (!σ) i).arcEquiv ((F.mirror.system (!σ) i).arcOf
          (t, (F.mirror.system (!σ) i).port t false k)) ∧
      ((F.isUpsideDown_mirror σ i h hreg d' hobj).branch β).stop = 1 := by
  refine ⟨(Equiv.symm_apply_eq _).2 ?_, show 1 - β.start = 1 by rw [h₀, sub_zero]⟩
  rw [hk, F.port_mirror σ i t false k]
  exact (F.ribbonEquivMirror_arcOf σ i _).symm

/-- **A stretch of a leg of the mirror image** is over the stretch of the leg, and points the
other way along the leg. -/
theorem branch_legBranch_mirror (c : Fin (F.system σ i).card × Fin 4) {u₀ u₁ : ℝ}
    (h01 : u₀ < u₁) (h₀ : 0 ≤ u₀) (h₁ : u₁ ≤ 1)
    (hle : (F.system σ i).mate c = none → u₁ ≤ cut c) (up : Bool)
    (hd : ∀ u ∈ Ioo u₀ u₁, 0 < outward up * deriv ((F.system σ i).legHeight f c) u)
    (hd' : ∀ u ∈ Ioo u₀ u₁, 0 < outward (!up) * deriv ((F.mirror.system (!σ) i).legHeight
      (fun x => upsideDown (f (MoveBall.mirror x))) c) u) :
    (F.isUpsideDown_mirror σ i h hreg d' hobj).branch (h.legBranch c h01 h₀ h₁ hle up hd) =
      (F.isDrawnBy_mirror σ i h hreg d' hobj).legBranch c h01 h₀ h₁ hle (!up) hd' := by
  refine Diagram.Branch.eq_of_fields ((Equiv.symm_apply_eq _).2
    (F.ribbonEquivMirror_arcOf σ i c).symm) ?_ ?_ ?_
  · show 1 - (F.system σ i).readParam cut c _ = (F.mirror.system (!σ) i).readParam cut c _
    rw [F.readParam_mirror σ i cut c, F.outgoing_mirror σ i c]
    cases (F.system σ i).outgoing c <;> rfl
  · show 1 - (F.system σ i).readParam cut c _ = (F.mirror.system (!σ) i).readParam cut c _
    rw [F.readParam_mirror σ i cut c, F.outgoing_mirror σ i c]
    cases (F.system σ i).outgoing c <;> rfl
  · show (up == (F.system σ i).outgoing c) = ((!up) == (F.mirror.system (!σ) i).outgoing c)
    rw [F.outgoing_mirror σ i c]
    cases (F.system σ i).outgoing c <;> cases up <;> rfl

variable (hr : (F.system σ i).IsRising f cut)
include hr

omit [RightRigidCategory C] h hreg in
/-- **The legs of the mirror image rise.** -/
theorem isRising_mirror :
    (F.mirror.system (!σ) i).IsRising (fun x => upsideDown (f (MoveBall.mirror x))) cut := by
  intro c u hu hlt
  have e : (F.mirror.system (!σ) i).legHeight (fun x => upsideDown (f (MoveBall.mirror x))) c =
      fun u => 1 - (F.system σ i).legHeight f c u := funext (F.legHeight_mirror σ i f c)
  rw [e, deriv_const_sub, F.outgoing_mirror σ i c]
  have hd := hr c u hu hlt
  cases ho : (F.system σ i).outgoing c <;> simpa [ho, outward] using hd

/-- **The branch of a leg of the mirror image** is over the branch of the leg. -/
theorem branch_risingBranch_mirror (c : Fin (F.system σ i).card × Fin 4) :
    (F.isUpsideDown_mirror σ i h hreg d' hobj).branch (h.risingBranch hr c) =
      (F.isDrawnBy_mirror σ i h hreg d' hobj).risingBranch (F.isRising_mirror σ i hr) c := by
  refine Diagram.Branch.eq_of_fields ((Equiv.symm_apply_eq _).2
    (F.ribbonEquivMirror_arcOf σ i c).symm) ?_ ?_ ?_
  · show 1 - (F.system σ i).readParam cut c _ = (F.mirror.system (!σ) i).readParam cut c _
    rw [F.readParam_mirror σ i cut c, F.outgoing_mirror σ i c]
    cases (F.system σ i).outgoing c <;> rfl
  · show 1 - (F.system σ i).readParam cut c _ = (F.mirror.system (!σ) i).readParam cut c _
    rw [F.readParam_mirror σ i cut c, F.outgoing_mirror σ i c]
    cases (F.system σ i).outgoing c <;> rfl
  · exact (beq_self_eq_true _).trans (beq_self_eq_true _).symm

end DefectTQFT.MoveBall.FiveCells

end

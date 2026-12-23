/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorDrawing

/-!
# The column of the drawing of a mirror image

A reading that shows the legs beyond their cuts as ends of the column does so between the two
reflections for the mirror image, with the same cuts and ends.  The tails are then the reflected
tails, run the other way.

## Main results

* `DefectTQFT.MoveBall.FiveCells.isColumnedBy_mirror`: the column of the mirror image.
* `DefectTQFT.MoveBall.FiveCells.freeTail_mirror`: its tails.
-/

open Set CategoryTheory RibbonGraphB
open LatticeConjectures.Skein (IsPositiveMap)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ i : Bool)
  {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {cut far : Fin (F.system σ i).card × Fin 4 → ℝ}

/-- **The column of the mirror image**, with the same cuts and ends. -/
theorem isColumnedBy_mirror (hreg : (F.system σ i).IsInnerRegular) (hf : IsPositiveMap f univ)
    (hcut : ∀ a, (F.system σ i).mate a = none → 0 ≤ cut a)
    (h : (F.system σ i).IsColumnedBy f cut far) :
    (F.mirror.system (!σ) i).IsColumnedBy (fun x => upsideDown (f (MoveBall.mirror x)))
      cut far := by
  have hd : ∀ a, (F.system σ i).mate a = none → ∀ u ∈ Icc (cut a) (far a), ∀ v,
      fderiv ℝ ((fun x => upsideDown (f (MoveBall.mirror x))) ∘
          (F.mirror.system (!σ) i).spaceChart a.1) (DualModel.leg a.2 u) v =
        MoveBall.mirror
          (fderiv ℝ (f ∘ (F.system σ i).spaceChart a.1) (DualModel.leg a.2 u) v) := by
    intro a ha u hu v
    rw [F.read_comp_mirror σ i f a.1]
    exact fderiv_upsideDown_comp ((TetraSystem.spaceChart_differentiable hreg hf
      (TetraSystem.leg_mem_smoothSet a.2 ⟨(hcut a ha).trans hu.1,
        hu.2.trans_lt (h.lt_far a ha).2⟩)).1.differentiableAt (by simp)) v
  have hread : ∀ (t : Fin (F.mirror.system (!σ) i).card) (p : ℝ × ℝ × ℝ),
      upsideDown (f (MoveBall.mirror ((F.mirror.system (!σ) i).spaceChart t p))) =
        upsideDown (f ((F.system σ i).spaceChart t p)) := fun t p => by
    rw [F.spaceChart_mirror σ i t, mirror_mirror]
  refine
    { lt_far := fun a ha => h.lt_far a ha
      band := fun a ha u hu => ?_
      rising := fun a ha top htop => ?_
      tail := fun a ha u hu => ?_ }
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.band a ha u hu
    simp only [hread, hd a ha u hu]
    exact ⟨h₁, h₂, h₃, h₄⟩
  · simp only [hread] at htop ⊢
    have e : (f ((F.system σ i).spaceChart a.1 (DualModel.leg a.2 (cut a)))).2.2 =
        level (!top) := by
      rw [level_not, ← htop]
      simp [upsideDown]
    obtain ⟨hfar, hup⟩ := h.rising a ha (!top) e
    refine ⟨?_, fun u hu => ?_⟩
    · show 1 - _ = _
      rw [hfar]
      cases top <;> simp [level, outward]
    · rw [hd a ha u hu, mirror_apply]
      refine lt_of_lt_of_eq (hup u hu) ?_
      cases top <;> simp [outward]
  · simp only [hread]
    exact fun hm => h.tail a ha u hu (upsideDown_mem_columnSlab.1 hm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The tails of the mirror image** are the reflected tails, run the other way. -/
theorem freeTail_mirror (d : (F.system σ i).DualData C)
    (d' : (F.mirror.system (!σ) i).DualData C) (hobj : ∀ a, d'.obj a = d.obj a) :
    (d'.freeTail far).1 =
      (fun z => (MoveBall.mirror z.1, -MoveBall.mirror z.2.1, MoveBall.mirror z.2.2.1, z.2.2.2)) ''
        (d.freeTail far).1 := by
  have key : ∀ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) (o : ℝ) (X : C) (S : Set ℝ),
      TetraSystem.legPoints (fun w => MoveBall.mirror (Φ w)) j (-o) X S =
        (fun z => (MoveBall.mirror z.1, -MoveBall.mirror z.2.1, MoveBall.mirror z.2.2.1,
          z.2.2.2)) '' TetraSystem.legPoints Φ j o X S := by
    intro Φ j o X S
    have hd : ∀ t, deriv (fun u => MoveBall.mirror (Φ (DualModel.leg j u))) t =
        MoveBall.mirror (deriv (fun u => Φ (DualModel.leg j u)) t) := fun t => by
      rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
      exact congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ × ℝ => L 1)
        (MoveBall.mirror.comp_fderiv (f := fun u => Φ (DualModel.leg j u)))
    have hn : ∀ p v, fderiv ℝ (fun w => MoveBall.mirror (Φ w)) p v =
        MoveBall.mirror (fderiv ℝ Φ p v) := fun p v =>
      congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v)
        (MoveBall.mirror.comp_fderiv (f := Φ))
    simp only [TetraSystem.legPoints, ribbonSet, hd, hn]
    ext z
    constructor
    · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨t, ht, a, ha, b, hb, c, rfl⟩, by simp [map_smul, map_add, neg_smul, mul_neg]⟩
    · rintro ⟨_, ⟨t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨t, ht, a, ha, b, hb, c, by simp [map_smul, map_add, neg_smul, mul_neg]⟩
  simp only [TetraSystem.DualData.freeTail, image_iUnion, F.spaceChart_mirror σ i,
    F.outgoing_mirror σ i, hobj]
  refine iUnion_congr fun a => iUnion_congr fun _ => Eq.trans ?_ (key _ _ _ _ _)
  congr 1
  cases (F.system σ i).outgoing a <;> simp [outward]

end DefectTQFT.MoveBall.FiveCells

end

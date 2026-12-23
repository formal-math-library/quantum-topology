/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnSquash
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnFigure

/-!
# A drawing in the squashed column

When the legs and the coupons of a drawn system run over the fixed disc, the squash does nothing
where the figure is: the dual graph is the drawing in the squashed column and the tails, and the
tails stay outside the squashed column.

## Main results

* `DefectTQFT.TetraSystem.IsDrawnBy.image_spaceFigure_squash`: the dual graph.
* `DefectTQFT.TetraSystem.IsDrawnBy.freeTail_notMem_squash`: the tails.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.MoveBall (core squash image_squash_comp notMem_image_squash_comp)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace DefectTQFT.TetraSystem.IsDrawnBy

open DualModel (leg)

variable {K : Set (ℝ × ℝ × ℝ)} {T : TetraSystem K (Subtype.val ⁻¹' frontier K)}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {cut far : Fin T.card × Fin 4 → ℝ} {d : T.DualData C} {A B : Boundary C}
  (h : T.IsDrawnBy f cut d A B) (hc : T.IsColumnedBy f cut far)
  (hleg : ∀ c : Fin T.card × Fin 4, ∀ u ∈ Icc (0 : ℝ) 1, T.spaceChart c.1 (leg c.2 u) ∈ core)
include h hc hleg

/-- **The dual graph is the drawing in the squashed column and the tails.** -/
theorem image_spaceFigure_squash [RightRigidCategory C] (hgs : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f)
    (hsquare : ∀ t, ∀ q ∈ unitSquare, g (T.readSquare f t q) ∈ core) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id d.spaceFigure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (d.freeTail far) ⊔
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (squash ∘ g) (RT.drawingColumn A B h.drawing.figure) := by
  rw [h.image_spaceFigure hc hgs hgf, image_squash_comp hgs.continuous]
  · have hband : ∀ a, T.mate a = none → ∀ u ∈ Ico (cut a) (far a), u ∈ Icc (0 : ℝ) 1 :=
      fun a hm u hu => ⟨(h.cut_mem a hm).1.le.trans hu.1, (hu.2.trans (hc.lt_far a hm).2).le⟩
    rintro z ⟨(hz | hz) | hz, hslab⟩
    · obtain ⟨a, hm, hz⟩ := by
        simpa only [mem_iUnion] using (h.cylinders_eq hc).subset
          (show z ∈ _ from ⟨Or.inl hz, hslab⟩)
      obtain ⟨u, hu, e⟩ := fst_mem_of_mem_ribbonSet hz
      rw [← e]
      show g (f _) ∈ core
      rw [hgf]
      exact hleg a u (hband a hm u hu)
    · obtain ⟨r, s, hs, _, _, _, _, _, rfl⟩ := id hz
      obtain ⟨c, u, hu, -, he, -, -⟩ := h.exists_point r hs
      show g (h.strand r s) ∈ core
      rw [he, hgf]
      exact hleg c u hu
    · obtain ⟨a, hm, hz⟩ := by
        simpa only [mem_iUnion] using (h.cylinders_eq hc).subset
          (show z ∈ _ from ⟨Or.inr hz, hslab⟩)
      obtain ⟨u, hu, e⟩ := fst_mem_of_mem_ribbonSet hz
      rw [← e]
      show g (f _) ∈ core
      rw [hgf]
      exact hleg a u (hband a hm u hu)
  · rintro _ ⟨t, rfl⟩ q
    show g (T.drawnPlaque f t q) ∈ core
    rw [← (h.upright t).2.2 q q.2]
    exact hsquare t q q.2

/-- **The tails are outside the squashed column.** -/
theorem freeTail_notMem_squash (hfg : LeftInverse f g) :
    (∀ z ∈ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (d.freeTail far)).1,
        z.1 ∉ (squash ∘ g) '' columnSlab) ∧
      ∀ w ∈ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (d.freeTail far)).2, ∀ q,
        w.1 q ∉ (squash ∘ g) '' column := by
  obtain ⟨h₁, -⟩ := TetraSystem.IsDrawnBy.freeTail_notMem (d := d) hc hfg
  refine ⟨fun z hz => notMem_image_squash_comp ?_ (h₁ z hz), fun w ⟨w₀, hw, _⟩ =>
    absurd hw (notMem_empty _)⟩
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨a, hm, hy⟩ := by simpa only [DualData.freeTail, mem_iUnion] using hy
  obtain ⟨u, hu, e⟩ := fst_mem_of_mem_ribbonSet hy
  show id y.1 ∈ core
  rw [id, ← e]
  exact hleg a u ⟨((h.cut_mem a hm).1.trans (hc.lt_far a hm).1).le.trans hu.1, hu.2.le⟩

end DefectTQFT.TetraSystem.IsDrawnBy

end

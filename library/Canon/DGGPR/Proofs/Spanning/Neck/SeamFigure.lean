/-
The figure of a glued graph on the seam.
-/
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.Operations.Gluing

/-!
# Ribbons on the seam of a gluing

The coloured points of a glued graph on the seam are the straight ribbons over the marked points
along the bicollar, at the parameter zero.  So they follow every map that keeps the bicollar.

## Main results

* `DGGPR.DecoratedCobordism.figure_seam`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C} {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
  {X : BordismB S.surface S''.surface} {j₁ : M.toBordismB.carrier → X.carrier}
  {j₂ : N.toBordismB.carrier → X.carrier}

/-- **The figure on the seam.**  In a gluing, a joined graph has on the seam the straight ribbons
over the marked points along the bicollar, at the parameter zero. -/
theorem figure_seam (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
    (G : CobordismGraph (S := S) (S' := S'') X)
    (hsupp : G.support = j₁ '' M.graph.support ∪ j₂ '' N.graph.support)
    (hfig : {z ∈ G.figure.1 | z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd)} =
      (M.graph.figure.map j₁).1 ∪ (N.graph.figure.map j₂).1) :
    {z ∈ G.figure.1 | z.1 ∈ range (j₁ ∘ M.toBordismB.outEnd)} =
      ribbonsOver (bicollar M.toBordismB N.toBordismB j₁ j₂) S'.marks {0} := by
  obtain ⟨A⟩ := Gluing.exists_seams hg M.graph N.graph
  rw [figure_fst_eq_of_seam hg G (A.graph hg) hsupp (A.support_graph hg)
    (hfig.trans (A.figure_graph_fst hg).symm)]
  have hlevel : ∀ i : ↥S'.marks, ∃ t ∈ Icc (A.joint i).lo (A.joint i).hi,
      (A.joint i).level t = 0 := fun i =>
    A.exists_level_eq i (A.mem_levels (by simpa using A.width_pos.le))
  ext z
  constructor
  · rintro ⟨hz, hs⟩
    obtain ⟨y, ⟨p, hp, rfl⟩, hy⟩ :=
      fst_mem_of_mem_range_seam hg (A.graph hg) (A.support_graph hg) hz hs
    obtain ⟨h, w, hw, hwc, rfl⟩ := (CobordismGraph.mem_figure_fst_iff (A.graph hg) z).1 hz
    obtain ⟨t, ht, hl⟩ := hlevel ⟨p, hp⟩
    have hcore := A.chart_core h ⟨p, hp⟩ ht
    rw [hl] at hcore
    have he : w.1 = A.core ⟨p, hp⟩ t := by
      refine A.injOn_chart hg h
        (A.support_subset_nhd ⟨A.drawing.mem_support_of_mem_figure_fst hw, hwc⟩)
        (A.support_subset_nhd (A.core_mem_support ⟨p, hp⟩ ht)) (hy.symm.trans ?_)
      rw [hcore, bicollar_of_nonpos le_rfl, neg_zero]
      rfl
    refine mem_ribbonsOver_iff.2 ⟨p, hp, 0, rfl, ?_⟩
    rw [← hl]
    exact (A.image_core hg h ⟨p, hp⟩ ht).le ⟨w, ⟨hw, he⟩, rfl⟩
  · intro hz
    obtain ⟨p, hp, v, hv, hz'⟩ := mem_ribbonsOver_iff.1 hz
    obtain rfl : v = 0 := hv
    obtain ⟨t, ht, hl⟩ := hlevel ⟨p, hp⟩
    have hc := A.core_mem_support ⟨p, hp⟩ ht
    have h : A.nhd.Nonempty := ⟨_, A.support_subset_nhd hc⟩
    have hm := hz'
    rw [← hl] at hm
    obtain ⟨w, ⟨hw, he⟩, rfl⟩ := (A.image_core hg h ⟨p, hp⟩ ht).ge hm
    refine ⟨(CobordismGraph.mem_figure_fst_iff (A.graph hg) _).2
      ⟨h, w, hw, he ▸ hc.2, rfl⟩, p.pt, ?_⟩
    rw [fst_of_mem_coreFigure hz', bicollar_of_nonpos le_rfl, neg_zero]
    rfl

end DGGPR.DecoratedCobordism

end

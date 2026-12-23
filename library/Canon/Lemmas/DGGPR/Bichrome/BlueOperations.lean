import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.DGGPR.Bichrome.BlueLift
import Canon.Lemmas.DGGPR.EmptyUnion

/-!
# Operations on cobordisms with blue colours

Composites, diffeomorphisms and disjoint unions of decorated cobordisms are those of the cobordisms
with blue colours.

## Main results

* `DGGPR.DecoratedCobordism.IsGluing.blue`, `DGGPR.DecoratedCobordism.IsDiffeomorphic.blue`
-/

open BordismB CategoryTheory LatticeConjectures.Skein MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

section

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

omit [MonoidalCategory C] [RigidCategory C] in
/-- Blue colours are kept by maps. -/
theorem BordismFigure.map_blue (j : X → Y) (T : BordismFigure C X) :
    (BordismFigure.blue T).map j = BordismFigure.blue (T.map j) :=
  Prod.ext (by simp only [map, blue, image_image]) (by simp only [map, blue, image_image])

end

variable {R S T : DecoratedSurface C}

/-- The points of a graph with blue colours. -/
theorem CobordismGraph.support_blue {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) : G.blue.support = G.support := by
  have h : ∀ S : DecoratedSurface C, MarkedPoint.pt '' S.blue.marks = MarkedPoint.pt '' S.marks :=
    fun S => image_image _ _ _
  unfold support
  rw [h, h]
  rfl

namespace DecoratedCobordism

/-- Diffeomorphic cobordisms are diffeomorphic with blue colours. -/
theorem IsDiffeomorphic.blue {M M' : DecoratedCobordism S T} (h : M.IsDiffeomorphic M') :
    M.blue.IsDiffeomorphic M'.blue := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  refine ⟨ψ, hψ, ?_, hw⟩
  show M.graph.blue.figure.map ψ = M'.graph.blue.figure
  rw [CobordismGraph.figure_blue, CobordismGraph.figure_blue, BordismFigure.map_blue, hfig]

/-- Composites are composites with blue colours. -/
theorem IsGluing.blue {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (h : M.IsGluing N X) : M.blue.IsGluing N.blue X.blue := by
  obtain ⟨j₁, j₂, hg, hs, h₁, h₂, hw⟩ := h
  refine ⟨j₁, j₂, hg, ?_, ?_, ?_, hw⟩
  · show X.graph.blue.support = _ '' M.graph.blue.support ∪ _ '' N.graph.blue.support
    simp only [CobordismGraph.support_blue]
    exact hs
  · show {z ∈ X.graph.blue.figure.1 | _} = (M.graph.blue.figure.map j₁).1 ∪
      (N.graph.blue.figure.map j₂).1
    simp only [CobordismGraph.figure_blue, BordismFigure.map_blue]
    refine Eq.trans ?_ ((congrArg (image _) h₁).trans (image_union _ _ _))
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, ⟨hw, hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hz⟩
  · show X.graph.blue.figure.2 = (M.graph.blue.figure.map j₁).2 ∪ (N.graph.blue.figure.map j₂).2
    simp only [CobordismGraph.figure_blue, BordismFigure.map_blue]
    exact (congrArg (image _) h₂).trans (image_union _ _ _)

end DecoratedCobordism

end DGGPR

end

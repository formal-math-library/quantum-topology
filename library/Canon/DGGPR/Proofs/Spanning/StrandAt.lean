/-
Strands of a given colour in the component of a point of the outgoing end.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.Bordism.EndsEmbedding

/-!
# Strands in the components that touch a surface

Which components of a cobordism that touch the outgoing surface contain a strand of a given
colour.

## Main definitions

* `DGGPR.DecoratedCobordism.HasStrandAt`.

## Main results

* `DGGPR.DecoratedCobordism.exists_hasStrandAt`: in an admissible filling every component has
  a strand of a projective colour.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory Set

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {W : DecoratedCobordism S T} {G : C} {y : T.surface.carrier}

/-- The component of the point `y` of the outgoing end contains an inner point of a ribbon of
colour `G`. -/
def HasStrandAt (W : DecoratedCobordism S T) (G : C) (y : T.surface.carrier) : Prop :=
  ∃ (h : W.graph.nhd.Nonempty) (ρ : Fin W.graph.diagram.graph.ribbons) (s : ℝ),
    s ∈ Ioo (0 : ℝ) 1 ∧
      W.graph.chart h (W.graph.diagram.strand ρ s) ∈
        connectedComponent (W.toBordismB.outEnd y) ∧
      W.graph.diagram.colouring.ribbon ρ = G

/-- In an admissible filling the component of every point of the surface has a strand with a
projective colour. -/
theorem exists_hasStrandAt {W : DecoratedCobordism DecoratedSurface.empty T}
    (hW : W.IsAdmissible) (y : T.surface.carrier) :
    ∃ P : C, Projective P ∧ W.HasStrandAt P y := by
  obtain ⟨h, ρ, s, hs, hmem, hP⟩ :=
    hW (W.toBordismB.outEnd y) (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
  exact ⟨_, hP, h, ρ, s, hs, hmem, rfl⟩

end DGGPR.DecoratedCobordism

end

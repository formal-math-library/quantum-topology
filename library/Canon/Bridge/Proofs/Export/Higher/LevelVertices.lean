import Canon.Bridge.Proofs.Export.Higher.DiscreteLevels
import Canon.Bridge.Proofs.Export.Higher.HomotopyCategoryEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Levels

/-!
# Vertices of discretely fibrant Segal spaces

The vertices of the levels of a Segal space with discrete levels fill horns of index `0` whose
first edge becomes an isomorphism in the homotopy category.

## Main results

* `Export.Higher.exists_filler_levelVertices`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Export.Higher

/-- In the vertices of a Segal space with discrete levels a horn of index `0` whose first edge is
an isomorphism of the homotopy category extends to the simplex. -/
theorem exists_filler_levelVertices {X : SimplicialObject SSet.{u}}
    (hd : ∀ n, ∃ α : Type u, Nonempty (X _⦋n⦌ ≅ HigherCat.discrete.obj α))
    (hS : HigherCat.IsSegalSpace X) {n : ℕ}
    (f : (Λ[n + 2, 0] : SSet.{u}) ⟶ X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
    (h : IsIso (SSet.Truncated.HomotopyCategory.homMk
      (SSet.Edge.mk' (f.app _ (SSet.hornFirstEdge n))).toTruncated)) :
    ∃ g, Λ[n + 2, 0].ι ≫ g = f := by
  have hF := isDiscretelyFibrant_of_discreteLevels hd
  have hS' := HigherCat.Bridge.canon_isSegalSpace hS
  have := hF.quasicategory_levelVertices hS'
  exact hF.hasEquivalenceHornFillers_levelVertices hS' f
    (isEquivalenceEdge_of_isIso_homMk (X := Canon.SimplicialSpace.levelVertices X) _ h)

end Export.Higher

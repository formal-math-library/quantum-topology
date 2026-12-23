import Canon.Export.Higher.HasEquivalenceHornFillersLevelVertices.Statements
import Canon.Bridge.Proofs.Export.Higher.LevelVertices

/-!
# The vertices of a discrete Segal space: proof
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Export

/-- For a simplicial space with constant levels satisfying the Segal condition, the simplicial
set of vertices of its levels fills left horns whose first edge is an equivalence.

Route: constant levels make the space discretely fibrant
(`isDiscretelyFibrant_of_discreteLevels`) and the Segal condition is the older one
(`HigherCat.Bridge.canon_isSegalSpace`), so the vertices form a quasicategory
(`quasicategory_levelVertices`), in which an isomorphism of the homotopy category is an
equivalence edge (`Higher.isEquivalenceEdge_of_isIso_homMk`); then the older theorem
`hasEquivalenceHornFillers_levelVertices` applies (`Higher.exists_filler_levelVertices`).
Departure: the horns are filled for these general fibrant spaces,instead of reading the vertices as the nerve of a category. -/
theorem hasEquivalenceHornFillers_levelVertices_proved (X : SimplicialObject SSet.{u})
    (hd : ∀ n, ∃ α : Type u, Nonempty (X _⦋n⦌ ≅ (SimplicialObject.const (Type u)).obj α))
    (hS : HigherCat.IsSegalSpace X) :
    HasLeftEquivalenceHornFillers
      (X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) :=
  fun _ f h => Higher.exists_filler_levelVertices hd hS f h

end Export

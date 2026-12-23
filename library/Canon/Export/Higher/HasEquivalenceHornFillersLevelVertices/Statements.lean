import Canon.Export.Higher.EquivalenceHornFillers
import Canon.HigherCat.SegalSpace

/-!
# The vertices of a discrete Segal space
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Export

/-- For a simplicial space with constant levels satisfying the Segal condition, the simplicial
set of vertices of its levels fills left horns whose first edge is an equivalence.

Catalogue: qt-thm-w-export-simplicialspace-isdiscretelyfibrant-hasequivalencehornfillers-levelver -/
theorem hasEquivalenceHornFillers_levelVertices (X : SimplicialObject SSet.{u})
    (hd : ∀ n, ∃ α : Type u, Nonempty (X _⦋n⦌ ≅ (SimplicialObject.const (Type u)).obj α))
    (hS : HigherCat.IsSegalSpace X) :
    HasLeftEquivalenceHornFillers (X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) :=
  sorry

end Export

import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cover

/-!
# Pasting in the first direction of a bisimplicial space

A bisimplicial space has glued triangles when, at every level of the second direction, a triangle
of the first direction is the same as two edges with a common middle end, up to homotopy.

## Main definitions

* `HigherCat.HasGluedTriangles`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- The Segal condition of the first direction at every level of the second, for two edges. -/
def HasGluedTriangles : Prop :=
  ∀ b : SimplexCategoryᵒᵖ, IsHomotopyPullback ((Y.δ (2 : Fin 3)).app b) ((Y.δ (0 : Fin 3)).app b)
    ((Y.δ (0 : Fin 2)).app b) ((Y.δ (1 : Fin 2)).app b)

end HigherCat

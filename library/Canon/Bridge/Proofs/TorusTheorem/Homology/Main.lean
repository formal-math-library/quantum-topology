/-
The torus theorem for toral pieces.
-/
import Canon.Bridge.Proofs.TorusTheorem.Assembly
import Canon.Bridge.Proofs.TorusTheorem.Homology.ToralPlaneSystem

/-!
# The torus theorem for toral pieces

The planes over the boundary of a toral piece form a plane system, so a geometrically atoroidal
piece that is not Seifert fibred is atoroidal.

## Main results

* `TorusTheorem.isAtoroidal_of_isGeomAtoroidal`: the torus theorem for toral pieces.
-/

open Canon
open scoped Manifold
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal)

namespace TorusTheorem

/-- **The torus theorem** for toral pieces: a geometrically atoroidal piece that is not Seifert
fibred is atoroidal. -/
theorem isAtoroidal_of_isGeomAtoroidal {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (hg : IsGeomAtoroidal X) (hS : IsEmpty (Manifold3.SeifertFibration X)) :
    Manifold3.IsAtoroidal X :=
  have := hX.connectedSpace
  isAtoroidal_of_isPlaneSystem hX hg hS (Classical.arbitrary X)
    (isPlaneSystem hX (Classical.arbitrary X))

end TorusTheorem

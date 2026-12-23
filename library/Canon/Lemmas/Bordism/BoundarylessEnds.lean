/-
A bordism between empty manifolds has no boundary.
-/
import Canon.Bordism.Ends

/-!
# Bordisms with empty ends

The boundary of a bordism is the image of its two ends, so a bordism between empty manifolds is a
manifold without boundary, a closed manifold.
-/

open scoped Manifold ContDiff

namespace BordismB

/-- A bordism whose two ends have no points is a manifold without boundary. -/
instance boundarylessManifold_carrier_of_isEmpty {m : ℕ} {M N : ClosedOrientedManifold m}
    [IsEmpty M.carrier] [IsEmpty N.carrier] (W : BordismB M N) :
    BoundarylessManifold (𝓡∂ (m + 1)) W.carrier :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
    rw [W.boundary_eq, Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _),
      Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _), Set.union_empty])

end BordismB

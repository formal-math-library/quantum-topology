/-
A closed surface of the unoriented bordism category that has no orientation.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Manifold.KleinBottle

/-!
# A closed manifold without orientations

* `Checks.UnorientableSurface.kleinBottle`: the Klein bottle, charted over the plane.
* `Checks.UnorientableSurface.isEmpty_orientation_kleinBottle`: it has no orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Checks.UnorientableSurface

open Unoriented Unoriented.BordismB Unoriented.BordismB.ClosedManifold

/-- The Klein bottle over the half-plane is a manifold without boundary. -/
theorem boundarylessManifold_kleinBottle : BoundarylessManifold (𝓡∂ 2) Manifold.KleinBottle :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty Manifold.KleinBottle.boundary_eq_empty

attribute [local instance] boundarylessManifold_kleinBottle

/-- The Klein bottle as a closed surface, charted over the plane. -/
def kleinBottle : ClosedManifold 2 where
  carrier := Manifold.OverEuclidean 2 Manifold.KleinBottle

/-- The Klein bottle has no orientation. -/
theorem isEmpty_orientation_kleinBottle :
    IsEmpty (Manifold.Orientation (𝓡 2) kleinBottle.carrier) :=
  ⟨fun o => Manifold.KleinBottle.not_isOrientable
    ((Manifold.OverEuclidean.isOrientable_iff 2 Manifold.KleinBottle).1 ⟨o⟩)⟩

end Checks.UnorientableSurface

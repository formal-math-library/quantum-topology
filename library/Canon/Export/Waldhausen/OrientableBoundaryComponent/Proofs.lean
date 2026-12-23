/-
Boundary components of orientable 3-manifolds are orientable: proof.
-/
import Canon.Export.Waldhausen.OrientableBoundaryComponent.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.BoundarySurface

/-!
# Proof that boundary components of orientable 3-manifolds are orientable
-/

namespace Export

open TopManifold

/-- A component of the boundary of an orientable 3-manifold is an orientable surface without
boundary.

Route: the collar and the induced orientation of the boundary that the citation uses. That the
boundary is a surface comes from invariance of domain (`Canon.DehnLemma.hasPlaneCharts_manifoldBoundary`);
the collar is attached from outside, so that no compactness is needed, and stays orientable
(`Export.isOrientableManifold_openCollarExtension`); the descent from the product with the line is
`Canon.isOrientableManifold_two_of_prod_real`. The departure is that the collar is outside the
manifold in place of inside it. -/
theorem isOrientableManifold_boundaryComponent_proved {M : Type} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) (hor : Nonempty (Orientation 3 M)) (x : boundary 3 M) :
    IsTopologicalManifold 2 (connectedComponent x) ∧
      boundary 2 (connectedComponent x) = ∅ ∧
      Nonempty (Orientation 2 (connectedComponent x)) :=
  isOrientableSurface_boundaryComponent hM hor x

end Export

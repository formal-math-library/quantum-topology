/-
The complex projective plane as a closed bordism.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Manifold.EuclideanModel

/-!
# The closed model of the projective plane

The plane is charted over the half space, so that it is a closed bordism of dimension four with a
diffeomorphism to the standard manifold.

## Main definitions

* `BordismB.projectivePlaneModel o`: the plane with the orientation `o`.
* `BordismB.projectivePlaneModelDiffeo o`: its identification with `Kirby.ProjectivePlane`.

## Main results

* `BordismB.preserves_projectivePlaneModelDiffeo`.
-/

open Set Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The complex projective plane with the orientation `o`, as a closed bordism. -/
def projectivePlaneModel (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) :
    BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3) :=
  haveI : IsManifold (𝓡∂ (3 + 1)) ∞ (Manifold.OverHalfSpace 4 Kirby.ProjectivePlane) :=
    Manifold.OverHalfSpace.instIsManifold 4 Kirby.ProjectivePlane
  haveI : BoundarylessManifold (𝓡∂ (3 + 1)) (Manifold.OverHalfSpace 4 Kirby.ProjectivePlane) :=
    Manifold.OverHalfSpace.instBoundarylessManifold 4 Kirby.ProjectivePlane
  ofClosed (m := 3) (Manifold.OverHalfSpace 4 Kirby.ProjectivePlane)
    (Manifold.OverHalfSpace.orientation 4 o)

/-- The identification of the model of the projective plane with the plane. -/
def projectivePlaneModelDiffeo (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) :
    (projectivePlaneModel o).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ Kirby.ProjectivePlane :=
  (Manifold.OverHalfSpace.diffeomorph 4 Kirby.ProjectivePlane ∞).symm

/-- The identification preserves orientation. -/
theorem preserves_projectivePlaneModelDiffeo
    (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) :
    (projectivePlaneModel o).orientation.Preserves o (projectivePlaneModelDiffeo o) :=
  have h : (Manifold.OverHalfSpace.orientation 4 o).Preserves o
      (Manifold.OverHalfSpace.diffeomorph 4 Kirby.ProjectivePlane ∞).symm :=
    Manifold.ModelChange.preserves_equiv_symm _ _ o
  h

end BordismB

/-
The circle as an unoriented bordism from the empty manifold to itself.
-/
import Canon.Bordism.Unoriented.Witnesses.NonOrientable

/-!
# The circle as a closed bordism

The circle, a compact curve without end points, is an unoriented bordism of dimension one from
the empty manifold to itself: with the interval and the two half-circles it is one of the
bordisms of dimension one out of which all the others are made.  It is connected, which tells
one circle from two.

## Main definitions

* `Unoriented.BordismB.circleBordism`: the circle, a bordism of dimension one from the empty
  manifold to the empty manifold.

## Main results

* `Unoriented.BordismB.connectedSpace_circleBordism`: the circle bordism is connected.
* `Unoriented.BordismB.nonempty_circleBordism`: it has a point.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Unoriented

namespace BordismB

/-- The circle, as a bordism of dimension one from the empty manifold to itself. -/
def circleBordism : BordismB (ClosedManifold.empty 0) (ClosedManifold.empty 0) :=
  haveI : IsManifold (𝓡∂ (0 + 1)) ∞ Manifold.CircleOverHalfSpace :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Manifold.OverHalfSpace 1 Circle))
  ofClosed (m := 0) Manifold.CircleOverHalfSpace
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 1))

/-- The points of the circle bordism are the points of the circle. -/
theorem circleBordism_carrier : circleBordism.carrier = Manifold.CircleOverHalfSpace :=
  rfl

/-- The circle bordism is connected. -/
theorem connectedSpace_circleBordism : ConnectedSpace circleBordism.carrier :=
  inferInstanceAs (ConnectedSpace Circle)

/-- The circle bordism has a point. -/
theorem nonempty_circleBordism : Nonempty circleBordism.carrier :=
  inferInstanceAs (Nonempty Circle)

end BordismB

end Unoriented

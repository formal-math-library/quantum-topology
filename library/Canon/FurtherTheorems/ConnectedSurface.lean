/-
Connected oriented surfaces, compact or not.
-/
import Canon.Manifold.Orientation

/-!
# Connected oriented surfaces

A connected oriented surface is a connected smooth manifold of dimension two, compact or not and
with or without boundary, together with an orientation.  Here the surface is a smooth manifold `S`
modelled on a model with corners `I`; that it is a connected surface are laws, and the orientation
is a `Manifold.Orientation`.

## Main definition

* `FurtherTheorems.ConnectedSurface I S`: the structure of a connected oriented surface on the smooth
  manifold `S` modelled on `I`.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The structure of a **connected oriented surface** on a smooth manifold `S` modelled on `I`: the
model vector space has dimension two, the space `S` is Hausdorff, has a countable basis and is
connected, and it carries an orientation.  The surface may be compact, as the sphere, or not, as
the plane, and it may have a boundary.  The orientation is the only datum.

See more: habiro-claspers p.37
Convention: a surface need not be compact, while all manifolds of the source are; the model with corners is any whose vector space has dimension two, so that the boundary may be empty and may have corners; a connected space is not empty. -/
structure ConnectedSurface (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation I S
  /-- The surface has dimension two. -/
  finrank_eq_two : Module.finrank ℝ E = 2
  /-- The surface is a Hausdorff space. -/
  t2Space : T2Space S
  /-- The topology of the surface has a countable basis. -/
  secondCountableTopology : SecondCountableTopology S
  /-- The surface is connected. -/
  connectedSpace : ConnectedSpace S

end FurtherTheorems

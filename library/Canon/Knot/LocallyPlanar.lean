/-
Subsets of a space that lie, near each of their points, in a plane of a chart.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Locally planar subsets

The tameness that is asked of the ribbon of a knotted trivalent graph: near each of its points
the subset is, in a chart of space, a part of a plane.  A surface with boundary is locally flat
exactly when it is locally planar in this sense; wild surfaces and wild boundary curves are
excluded, since an embedded surface with boundary in the plane is tame.

## Main definitions

* `Knot.IsLocallyPlanar A`: every point of `A` has a chart into space in which `A` lies in the
  plane `z = 0`.
-/

namespace Knot

/-- The subset `A` is locally planar: around every point of `A` there is a chart, a
homeomorphism of an open subset of the space onto an open subset of `(ℝ × ℝ) × ℝ`, which carries
the points of `A` in its source into the plane `z = 0`. -/
def IsLocallyPlanar {Y : Type*} [TopologicalSpace Y] (A : Set Y) : Prop :=
  ∀ x ∈ A, ∃ φ : OpenPartialHomeomorph Y ((ℝ × ℝ) × ℝ),
    x ∈ φ.source ∧ ∀ y ∈ φ.source ∩ A, (φ y).2 = 0

end Knot

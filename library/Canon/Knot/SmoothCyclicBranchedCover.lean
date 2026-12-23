/-
Smooth cyclic branched covers of the 3-sphere along a knot.
-/
import Canon.Topology.Knot.BranchedCover
import Canon.Topology.BranchedCover.BranchingIndex
import Canon.Manifold.Orientation.Sphere
import Canon.Knot.Basic

/-!
# Smooth cyclic branched covers along a knot

The `n`-fold cyclic cover `M_n` of the 3-sphere branched along a smooth knot is a smooth oriented
closed 3-manifold: its smooth structure is the one in which the projection is `(z, t) ↦ (z ^ n, t)`
near the knot, and its orientation is lifted from the sphere.

## Main definitions

* `Knot.IsSmoothCyclicBranchedCover n K o p`: the smooth map `p` from the oriented 3-manifold
  `(M, o)` to the 3-sphere is the `n`-fold cyclic cover branched along `K`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- The oriented smooth 3-manifold `(M, o)` with the map `p` is the **`n`-fold cyclic cover of
the 3-sphere branched along the knot `K`**: `p` is an `n`-fold cyclic branched covering over the
image of `K`, it is smooth, every point over the knot has a pair of smooth charts in which `p`
is `(z, t) ↦ (z ^ n, t)`.  Like every manifold of §4.1 the cover is oriented, its linking form
and 0-surgery needing this: `o` is the orientation lifted from the sphere, the one that `p`
carries to that of the sphere away from the knot.

See more: livingston-survey-knot-concordance p.9
Convention: `n ≥ 1` is arbitrary, the source taking a prime power; `M` carries the lifted orientation `o` as part of the cover, determined by `p` (at most one `o` qualifies), with the sphere oriented as the boundary of the unit ball, outward normal first. -/
def IsSmoothCyclicBranchedCover (n : ℕ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  IsCyclicBranchedCoveringOverKnot K.carrier n p ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ p ∧
    (∀ x, p x ∈ K.carrier → HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) p K.carrier x n) ∧
    ∀ x, p x ∉ K.carrier → o.PreservesAt (Manifold.sphereOrientation 3) p x

end Knot

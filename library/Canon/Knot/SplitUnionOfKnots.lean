/-
Split unions of finitely many knots in the 3-sphere.
-/
import Canon.Knot.Sphere

/-!
# Split unions of knots

The split union of knots `k 0, …, k (n - 1)` of the 3-sphere is the link made of copies of them
that lie in pairwise disjoint balls.

## Main definition

* `Knot.Link.IsSplitUnionOfKnots k L`: the link `L` of the 3-sphere is a split union of the
  knots `k i`, the `i`-th component corresponding to `k i`.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

/-- The link `L` of the 3-sphere is a split union `k 0 ⊔ ⋯ ⊔ k (n - 1)` of the knots `k i`: it
is isotopic to a link whose `i`-th component is isotopic to `k i` and whose components lie in
pairwise disjoint closed balls, the balls being round balls of `ℝ³`, the sphere minus a point.

See more: batson-seed-link-splitting-spectral p.2
Convention: the balls avoid the pole of the sphere and are round in `ℝ³`, through `Knot.Link.toSphere`; isotopy is `Knot.Link.IsotopicB`, so the numbering and the orientations of the components are kept; with no knots the split union is the empty link. -/
def IsSplitUnionOfKnots {n : ℕ}
    (k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (p : Fin n → EuclideanSpace ℝ (Fin 3))
    (r : Fin n → ℝ), L.IsotopicB L'.toSphere ∧
      Pairwise (fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))) ∧
      ∀ i, (L'.component i).toSphere.IsotopicB (k i) ∧ ∀ t, L' i t ∈ closedBall (p i) (r i)

end Link

end Knot

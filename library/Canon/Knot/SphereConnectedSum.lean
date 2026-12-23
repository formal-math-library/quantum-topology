/-
Connected sum of knots in the 3-sphere.
-/
import Canon.Knot.ConnectedSum
import Canon.Knot.Sphere

/-!
# Connected sum of knots in the 3-sphere

The connected sum of knots is defined in `ℝ³` (`Knot.IsConnectedSum`).  Euclidean space sits in
the 3-sphere as the complement of a point, and every knot of the 3-sphere can be moved off that
point, so the connected sum of knots of the 3-sphere is formed in `ℝ³`.

## Main definitions

* `Knot.IsSphereConnectedSum K₁ K₂ K`: the knot `K` of the 3-sphere is a connected sum of the
  knots `K₁` and `K₂` of the 3-sphere.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The knot `K` of the 3-sphere is a *connected sum* of the knots `K₁` and `K₂` of the 3-sphere.
The sum is formed in `ℝ³`, seen in the 3-sphere through `Knot.Link.toSphere`: there are knots
`k₁`, `k₂`, `k` of `ℝ³` whose images in the 3-sphere are isotopic to `K₁`, `K₂`, `K`, and such
that `k` is a connected sum of `k₁` and `k₂` in the sense of `Knot.IsConnectedSum`.

The knots are parametrized knots, which stands for oriented knots, and the relation only depends
on their isotopy classes in the 3-sphere.  As for knots of `ℝ³`, that two knots have a connected
sum, and that it is unique up to isotopy, are statements about the relation and not parts of the
definition.

See more: clay-rolfsen-ordered-groups p.42
Convention: the sum is formed in `ℝ³`, the complement of the pole `(0, 0, 0, 1)` in the 3-sphere, on knots whose images under the inverse stereographic projection are isotopic to the given knots. -/
def IsSphereConnectedSum
    (K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    K₁.IsotopicB k₁.toSphere ∧ K₂.IsotopicB k₂.toSphere ∧ K.IsotopicB k.toSphere ∧
      IsConnectedSum k₁ k₂ k

end Knot

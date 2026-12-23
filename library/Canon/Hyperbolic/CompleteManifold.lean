/-
Complete hyperbolic manifolds and local isometries into them.
-/
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Hyperbolic.ManifoldCompletion

/-!
# Complete hyperbolic manifolds and local isometries

A hyperbolic manifold is complete when it is a complete space for the distance given by the
lengths of its paths. A map from hyperbolic space to a hyperbolic manifold is a local isometry
when, read in charts, it is near each point the restriction of an isometry of hyperbolic space.

## Main definitions

* `Hyperbolic.ManifoldStructure.IsComplete S`: the manifold is complete.
* `Hyperbolic.ManifoldStructure.IsLocalIsometry S p`: the map `p` is a local isometry.
-/

open Set Topology

namespace Hyperbolic.ManifoldStructure

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The hyperbolic manifold `M` with structure `S` is complete: every Cauchy sequence for the
distance `S.pathEDist`, the infimum of the lengths of the paths that join two points, converges
for this distance.

See more: purcell-hyperbolic-knot-theory p.72 ; purcell-hyperbolic-knot-theory p.71
Convention: points that no path joins are at distance `∞`, so a disconnected manifold is complete when each of its components is. -/
def IsComplete (S : ManifoldStructure d M) : Prop :=
  CompleteSpace S.Metrized

/-- The map `p` from hyperbolic space, the upper half-space of dimension `n + 1`, to the
hyperbolic manifold `M` with structure `S` is a local isometry: near each point `a` it takes its
values in the domain of a chart `φ` and `φ ∘ p` is the restriction of an isometry of hyperbolic
space, a point being read by its coordinates.

The covering projection of a complete manifold is such a map. The developing map of the source
goes the other way, from the universal cover to hyperbolic space; a continuous map `p` to the
universal cover is a local isometry exactly when its composition with the developing map is near
each point an isometry of hyperbolic space.

See more: purcell-hyperbolic-knot-theory p.72
Convention: the domain is hyperbolic space, as for the covering projection of a complete manifold; maps to hyperbolic space, as the developing map of the source, are not covered. -/
def IsLocalIsometry {n : ℕ} (S : ManifoldStructure (n + 1) M)
    (p : _root_.UpperHalfSpace n → M) : Prop :=
  ∀ a : _root_.UpperHalfSpace n, ∃ φ ∈ S.atlas, ∃ g : Space (n + 1) ≃ᵢ Space (n + 1),
    ∀ᶠ b in 𝓝 a,
      p b ∈ φ.source ∧ φ (p b) = g (show Space (n + 1) from ⟨b.coe, b.last_pos⟩)

end Hyperbolic.ManifoldStructure

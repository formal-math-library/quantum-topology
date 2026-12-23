/-
Flow spaces of word-hyperbolic groups.
-/
import Canon.FurtherNotions.AnosovFlow.GromovBoundary
import Canon.Published.Geometry.QuasiIsometricEmbedding
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Flow spaces

The fundamental group of a closed hyperbolic surface acts on the unit tangent bundle of the
universal covering and commutes with the geodesic flow, whose orbits are the pairs of distinct
points at infinity.  The flow space of a word-hyperbolic group takes the place of this bundle.

## Main definitions

* `FurtherNotions.FlowSpace S`: the flow spaces of a group with the word metric of `S`.
-/

open FockGoncharov Published.Geometry Topology

namespace FurtherNotions

universe u v

/-- A **flow space** of the group `G` with the word metric of its finite generating set `S`: a
proper hyperbolic metric space with a proper and cocompact action of `G` by isometries and with a
flow that commutes with it, whose space of orbits is the space of ordered pairs of distinct points
of the Gromov boundary.  Each orbit is a quasi-geodesic line, and the two points are its ends.  An
isometric involution that commutes with `G` reverses the flow.

See more: Guichard–Wienhard, Anosov representations: domains of discontinuity and applications (2012), Section 2
See more: Guichard, Wienhard, Anosov representations: domains of discontinuity and applications,
arXiv:1108.0733, Theorem 2.9 (after Gromov, 1987); Mineyev, Flows and joins of metric spaces,
arXiv:math/0503274; Kapovich, Benakli, Boundaries of hyperbolic groups, arXiv:math/0202286
See more: Mineyev, Flows and joins of metric spaces (2005), Theorem 60
Convention: the first point of a pair is the end for positive times. -/
structure FlowSpace {G : Type u} [Group G] (S : Set G) where
  finite : S.Finite
  closure_eq_top : Subgroup.closure S = ⊤
  /-- The points of the flow space. -/
  Point : Type v
  [metricSpace : MetricSpace Point]
  [properSpace : ProperSpace Point]
  /-- The metric is hyperbolic: it satisfies Gromov's four-point condition. -/
  exists_fourPoint : ∃ δ, ∀ w x y z : Point,
    dist w y + dist x z ≤ max (dist w x + dist y z) (dist w z + dist x y) + δ
  [mulAction : MulAction G Point]
  [isIsometricSMul : IsIsometricSMul G Point]
  [properlyDiscontinuousSMul : ProperlyDiscontinuousSMul G Point]
  [compactSpace : CompactSpace (MulAction.orbitRel.Quotient G Point)]
  /-- The orbits of `G` are quasi-isometric to `G` with the word metric. -/
  exists_dist_smul_le : ∀ u : Point, ∃ L C : ℝ, ∀ g : G,
    dist u (g • u) ≤ L * wordLength S g + C ∧ wordLength S g ≤ L * dist u (g • u) + C
  /-- The flow. -/
  flow : Flow ℝ Point
  flow_smul : ∀ t (g : G) u, flow t (g • u) = g • flow t u
  /-- The involution that reverses the flow. -/
  reverse : Point ≃ᵢ Point
  reverse_reverse : ∀ u, reverse (reverse u) = u
  reverse_smul : ∀ (g : G) u, reverse (g • u) = g • reverse u
  reverse_flow : ∀ t u, reverse (flow t u) = flow (-t) (reverse u)
  /-- The two ends of the orbit of a point, first that for positive times. -/
  ends : Point → {x : GromovBoundary S × GromovBoundary S // x.1 ≠ x.2}
  isQuotientMap_ends : IsQuotientMap ends
  ends_eq_ends_iff : ∀ u v, ends u = ends v ↔ ∃ t, flow t u = v
  ends_smul : ∀ (g : G) u, (ends (g • u)).1 = g • (ends u).1
  isQuasiIsometricEmbedding_flow : ∀ u, IsQuasiIsometricEmbedding fun t => flow t u
  /-- For positive times the orbit of `u` stays at a bounded distance from the translates of `u` by
  the members of a ray to its first end. -/
  exists_dist_le_of_nonneg : ∀ u (r : GeodesicRay S), Quot.mk _ r = (ends u).1.1 →
    ∃ D, ∀ t, 0 ≤ t → ∃ n, dist (flow t u) (r.1 n • u) ≤ D
  /-- For negative times it stays at a bounded distance from those along a ray to its second end. -/
  exists_dist_le_of_nonpos : ∀ u (r : GeodesicRay S), Quot.mk _ r = (ends u).1.2 →
    ∃ D, ∀ t, t ≤ 0 → ∃ n, dist (flow t u) (r.1 n • u) ≤ D

namespace FlowSpace

variable {G : Type u} [Group G] {S : Set G} (Φ : FlowSpace.{u, v} S)

instance : MetricSpace Φ.Point := Φ.metricSpace
instance : ProperSpace Φ.Point := Φ.properSpace
instance : MulAction G Φ.Point := Φ.mulAction
instance : IsIsometricSMul G Φ.Point := Φ.isIsometricSMul
instance : ProperlyDiscontinuousSMul G Φ.Point := Φ.properlyDiscontinuousSMul
instance : CompactSpace (MulAction.orbitRel.Quotient G Φ.Point) := Φ.compactSpace

end FlowSpace

end FurtherNotions

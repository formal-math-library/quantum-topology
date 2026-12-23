/-
Flow spaces of hyperbolic groups.
-/
import Canon.FurtherNotions.GroupBoundary
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Flow spaces of hyperbolic groups

The flow space of a hyperbolic group plays the part of the unit tangent bundle of the universal
cover of a closed manifold of negative curvature with its geodesic flow.  The group acts on it, and
it has one flow line for each two distinct points of the boundary.

## Main definitions

* `ComparisonTheorems.Anosov.RunsTo H u x`: a set of points runs to a point of the boundary.
* `ComparisonTheorems.Anosov.FlowSpace S U`: the structure of a flow space on a metric space with an
  action.
-/

namespace ComparisonTheorems.Anosov

variable {G : Type*} [Group G] {S : Set G}

/-- A part `H` of a metric space on which the group acts **runs to** the point `x` of the boundary:
it stays at bounded distance from the translates `r i • u` of a point `u` by the elements of some
geodesic ray `r` with the end `x`, and they from it. -/
def RunsTo {U : Type*} [MetricSpace U] [MulAction G U] (H : Set U) (u : U) (x : GroupBoundary S) :
    Prop :=
  ∃ r : GeodesicRay S, r.endpoint = x ∧ Metric.hausdorffEDist H (Set.range fun i => r.1 i • u) ≠ ⊤

/-- A **flow space** of a hyperbolic group with the finite generating set `S`: a proper metric space
`U` on which the group acts by isometries, properly discontinuously and with a compact set that
meets every orbit, and a flow on `U` that commutes with the group, such that the space of flow lines
is the space of the pairs of distinct points of the boundary: each flow line runs from the first
point of its pair to the second.

See more: Mineyev, Flows and joins of metric spaces, arXiv:math/0503274, Theorem 60 (after Gromov,
1987); Kapovich, Benakli, Boundaries of hyperbolic groups, arXiv:math/0202286
See more: Mineyev, Flows and joins of metric spaces (2005), Theorem 60
Convention: the sources also ask that the orbit maps of the group be quasi-isometries and the flow lines quasi-isometric embeddings, and for a flip that reverses the flow; none of this is asked here. -/
structure FlowSpace (S : Set G) (U : Type*) [MetricSpace U] [MulAction G U] where
  /-- The flow. -/
  flow : Flow ℝ U
  /-- The two ends of the flow line through a point: from where it comes and to where it runs. -/
  ends : U → {p : GroupBoundary S × GroupBoundary S // p.1 ≠ p.2}
  properSpace : ProperSpace U
  isIsometricSMul : IsIsometricSMul G U
  properlyDiscontinuousSMul : ProperlyDiscontinuousSMul G U
  exists_isCompact : ∃ K : Set U, IsCompact K ∧ ∀ u, ∃ g : G, g • u ∈ K
  flow_smul : ∀ t (g : G) u, flow t (g • u) = g • flow t u
  runsTo_fst : ∀ u, RunsTo ((flow · u) '' Set.Iic 0) u (ends u).1.1
  runsTo_snd : ∀ u, RunsTo ((flow · u) '' Set.Ici 0) u (ends u).1.2
  ends_eq_iff : ∀ u v, ends u = ends v ↔ ∃ t, flow t u = v
  isQuotientMap_ends : Topology.IsQuotientMap ends

end ComparisonTheorems.Anosov

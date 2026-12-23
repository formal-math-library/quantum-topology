/-
Quasiconvex subgroups.
-/
import Canon.Combinatorics.SimpleGraph.MetricGraph
import Canon.Geometry.Metric.SlimTriangles
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Quasiconvex subgroups

## Main definition

* `Subgroup.IsQuasiconvex H S`: the subgroup `H` is quasiconvex with respect to the set `S` of
  generators.
-/

open Set SimpleGraph SimpleGraph.MetricGraph

namespace Subgroup

/-- The subgroup `H` is **quasiconvex with respect to the generating set** `S`: there is `κ` such
that in the Cayley graph for `S`, with edges of length one, every geodesic with both ends in `H`
stays within distance `κ` of the vertices that belong to `H`.

See more: afw-3-manifold-groups p.55
Convention: Cay_S is Mathlib's Cayley graph `SimpleGraph.mulCayley S` (g ≠ h are joined when g * s = h or h * s = g for some s in S), edges of length 1; S is an argument, not required finite; if it does not generate, outside the source's domain, geodesics only join elements of one component. -/
def IsQuasiconvex {G : Type*} [Group G] (H : Subgroup G) (S : Set G) : Prop :=
  ∃ κ : ℝ, ∀ a ∈ H, ∀ b ∈ H, ∀ (γ : ℝ → MetricGraph (SimpleGraph.mulCayley S)) (L : ℝ),
    EMetric.IsGeodesic γ L (ofVertex a) (ofVertex b) →
      ∀ t ∈ Icc 0 L, ∃ h ∈ H,
        edist (γ t) (ofVertex h : MetricGraph (SimpleGraph.mulCayley S)) ≤ ENNReal.ofReal κ

end Subgroup

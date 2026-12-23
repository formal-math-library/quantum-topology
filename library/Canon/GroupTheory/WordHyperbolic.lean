/-
Word-hyperbolic groups.
-/
import Canon.Combinatorics.SimpleGraph.MetricGraph
import Canon.Geometry.Metric.SlimTriangles
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Word-hyperbolic groups

The Cayley graph `SimpleGraph.mulCayley S` of a group for a set `S` of elements has an edge
between two different elements when they differ by right multiplication by an element of `S` or
its inverse. Its realisation `SimpleGraph.MetricGraph` with edges of length one carries the word
metric on the vertices. A group is word-hyperbolic when, for a finite generating set, this space
is hyperbolic in the sense of slim triangles.

## Main definition

* `Group.IsWordHyperbolic G`: the group `G` is word-hyperbolic.
-/

namespace Group

/-- The group `G` is **word-hyperbolic** in the sense of Gromov: it has a finite generating set
`S` such that the Cayley graph of `G` for `S`, with edges of length one, is a geodesic space whose
triangles are `δ`-slim for some `δ`.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Druţu–Kapovich, Geometric Group Theory, Definition 11.120
See more: afw-3-manifold-groups p.56
Convention: p.56 asks for a proper cocompact action by isometries on a hyperbolic space and refers to Bridson–Haefliger; we take their Cayley-graph form, equivalent to it by the Švarc–Milnor lemma and the quasi-isometry invariance of hyperbolicity, neither of which is asserted here. -/
def IsWordHyperbolic (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
    ∃ δ : ℝ, EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph (SimpleGraph.mulCayley S)) δ

end Group

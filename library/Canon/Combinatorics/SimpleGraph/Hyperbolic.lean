/-
Hyperbolicity of graphs by centred triangles, and loxodromic automorphisms of graphs.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Centred triangles and loxodromic automorphisms

Distances in a graph are lengths of shortest edge-paths (`SimpleGraph.dist`), and a geodesic
edge-path is a walk whose length is the distance of its ends.

## Main definitions

* `SimpleGraph.IsCentredHyperbolic G k`: the graph `G` is connected and each of its geodesic
  triangles is `k`-centred at some vertex.
* `SimpleGraph.IsLoxodromic e`: all orbit maps of the automorphism `e` are quasi-isometric
  embeddings of the integers.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The graph `G` is `k`-hyperbolic in the sense of centred triangles: it is connected (so it has
a vertex), and for all vertices `x`, `y`, `z` and all geodesic edge-paths `p` from `x` to `y`,
`q` from `y` to `z` and `r` from `z` to `x` there is a vertex `c` that has distance at most `k`
from some vertex of each of the three paths.

See more: hpw-slim-unicorns-uniform p.1
Convention: the centre and the points of the sides it is compared with are vertices; the three sides are arbitrary geodesics, and the corners need not be distinct. -/
def IsCentredHyperbolic (k : ℝ) : Prop :=
  G.Connected ∧ ∀ (x y z : V) (p : G.Walk x y) (q : G.Walk y z) (r : G.Walk z x),
    p.length = G.dist x y → q.length = G.dist y z → r.length = G.dist z x →
      ∃ c : V, (∃ v ∈ p.support, (G.dist c v : ℝ) ≤ k) ∧
        (∃ v ∈ q.support, (G.dist c v : ℝ) ≤ k) ∧ ∃ v ∈ r.support, (G.dist c v : ℝ) ≤ k

variable {G}

/-- An automorphism `e` of a connected graph is *loxodromic* when for each vertex `v` the orbit
map `n ↦ eⁿ v` is a quasi-isometric embedding of `ℤ` into the graph: there are `L ≥ 1` and
`C ≥ 0` with `|i - j| / L - C ≤ d(eⁱ v, eʲ v) ≤ L |i - j| + C` for all integers `i`, `j`.

See more: standard textbooks
Convention: loxodromic (also called hyperbolic) is taken as having quasi-isometrically embedded orbits, for every vertex; a graph that is not connected has no loxodromic automorphisms. -/
def IsLoxodromic (e : G ≃g G) : Prop :=
  G.Connected ∧ ∀ v : V, ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧ ∀ i j : ℤ,
    |(i : ℝ) - j| / L - C ≤ G.dist ((e ^ i) v) ((e ^ j) v) ∧
      (G.dist ((e ^ i) v) ((e ^ j) v) : ℝ) ≤ L * |(i : ℝ) - j| + C

end SimpleGraph

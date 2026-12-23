/-
The `A`-degree and the `S`-degree of a connected graph clasper and the degree of a strict graph
clasper, after Habiro, Claspers and finite type invariants of links, §8.2, §8.3 and §8.4.1.
-/
import Canon.Clasper.AEquivalence

/-!
# Degrees of graph claspers

A graph clasper is a surface cut into leaves, disk-leaves, nodes and edges.  For a connected
graph clasper with `d` disk-leaves, `n` nodes and `l` leaves, the `A`-degree is `d + n` and the
`S`-degree is `(d + n - l) / 2`.  A strict graph clasper has no leaves and a disk-leaf in each
of its components; its degree is `(d + n) / 2` when it is connected, and the least of the
degrees of its components in general.

## Main definitions

* `Clasper.GraphClasper.bidegree`: the `A`-degree and the `S`-degree of a connected graph
  clasper, as a pair.
* `Clasper.GraphClasper.strictDegree`: the degree of a strict graph clasper.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

namespace GraphClasper

variable {o : Manifold.Orientation I M} {γ : Set M}

/-- The **`A`-degree and the `S`-degree** of a connected graph clasper `G`, as a pair.  Let `d`,
`n` and `l` be the numbers of disk-leaves, of nodes and of leaves of `G`; the leaves are the
annuli, and the disk-leaves are not counted among them.  The first entry is the `A`-degree, the
natural number `d + n`.  The second entry is the `S`-degree, the rational number
`(d + n - l) / 2`: half of the `A`-degree minus half of the number of leaves.  When `G` has no
disk-leaf the pair is `(n, (n - l) / 2)`.

See more: habiro-claspers p.73
See more: habiro-claspers p.70
Convention: the manifold is oriented, as 3-manifolds are throughout the source, and the clasper may be for any set in place of a link; the two numbers are given as one pair, and only for a graph clasper whose surface is connected. -/
def bidegree (G : GraphClasper o γ) (_hG : IsConnected G.carrier) : ℕ × ℚ :=
  (G.numDiskLeaves + G.numNodes,
    ((G.numDiskLeaves : ℚ) + (G.numNodes : ℚ) - (G.numLeaves : ℚ)) / 2)

/-- The **degree** of a strict graph clasper `G`: half of the least number of disk-leaves and
nodes in a component of `G`.  For a connected strict graph clasper with `d` disk-leaves and `n`
nodes this is `(d + n) / 2`, and for a strict graph clasper with several components it is the
least of the degrees of the components.  The least number of disk-leaves and nodes in a
component is the `A`-degree `Clasper.GraphClasper.aDegree`.

See more: habiro-claspers p.67
Convention: the manifold is oriented, as 3-manifolds are throughout the source; the clasper may be for any set in place of a link; the value is rational, attached to every graph clasper, and is the degree when the clasper is strict; the clasper without constituents, which has no component, gets 0. -/
noncomputable def strictDegree (G : GraphClasper o γ) : ℚ :=
  (G.aDegree : ℚ) / 2

end GraphClasper

end Clasper

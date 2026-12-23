/-
`A_k`-moves on links as surgeries on admissible graph claspers of `A`-degree `k`, after Habiro,
Claspers and finite type invariants of links, §8.3.
-/
import Canon.Clasper.AEquivalence

/-!
# `A_k`-moves as surgeries

An `A_k`-move on a link in an oriented 3-manifold is surgery on an admissible graph clasper for
the link whose `A`-degree is `k`.  A graph clasper is admissible when each of its components
contains a disk-leaf, and its `A`-degree is the least number of disk-leaves and nodes of a
component.

## Main definitions

* `Clasper.GraphClasper.IsAMoveClasper k`: the graph claspers of the `A_k`-moves.
* `Clasper.Link.IsAMoveResult o k γ γ'`: the link `γ'` results from the link `γ` by an
  `A_k`-move.

The relation `Clasper.Link.IsAMove` is an `A_k`-move followed by an equivalence of links.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

/-- The graph clasper `G` is a clasper of an `A_k`-move: it is admissible, each of its
components containing a disk-leaf, and its `A`-degree is `k`. -/
def GraphClasper.IsAMoveClasper {o : Manifold.Orientation I M} {γ : Set M} (k : ℕ)
    (G : GraphClasper o γ) : Prop :=
  G.IsAdmissible ∧ G.aDegree = k

namespace Link

/-- `γ.IsAMoveResult o k γ'` says that the link `γ'` results from the link `γ` in the oriented
manifold `(M, o)` by an **`A_k`-move**: surgery on an admissible graph clasper for `γ` whose
`A`-degree is `k`.  A graph clasper is admissible when every component of it contains a
disk-leaf; the `A`-degree of a connected graph clasper is the number of its disk-leaves and
nodes, and that of a graph clasper in general is the least `A`-degree of its components.

See more: habiro-claspers p.72
Convention: a relation between the link and the results of the surgery, of which the source speaks as one link up to equivalence; the manifold is oriented, as 3-manifolds are throughout the source; for `k = 0`, outside the source's range `k ≥ 1`, the only clasper is empty and the result is the link itself. -/
def IsAMoveResult (o : Manifold.Orientation I M) (k : ℕ) (γ γ' : Link I M P c) : Prop :=
  ∃ G : GraphClasper o γ.carrier, G.IsAMoveClasper k ∧ γ.IsSurgery G γ'

end Link

end Clasper

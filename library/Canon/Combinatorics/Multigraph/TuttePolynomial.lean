import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Spanning trees, activities and the spanning tree expansion of the Tutte polynomial

For a multigraph `G` (Mathlib's `Graph α β`, with loops and parallel edges) this file defines

* reachability, connectedness, the number of components and the cyclomatic number;
* bridges, acyclic graphs, trees and the spanning trees of `G`;
* for a spanning tree `T` of `G` and a total order on the edges: the cut defined by an edge of
  `T`, the cycle defined by an edge outside `T`, the internally and the externally active edges,
  and the internal and the external activity of `T`;
* the Tutte polynomial of a connected graph with finitely many edges as the sum of
  `x ^ i * y ^ j` over its spanning trees, `i` and `j` being the two activities of the tree. It
  is an element of `MvPolynomial (Fin 2) ℤ`, in which `X 0` is `x` and `X 1` is `y`.

A set `S` of edges of `G` stands for the spanning subgraph `G.restrict S`, which has all the
vertices of `G` and the edges in `S`.
-/

variable {α β : Type*}

namespace Graph

/-- The vertex `x` of `G` reaches `y`: a chain of zero or more adjacencies of `G` leads from `x`
to `y`.

See more: ellis-monaghan-merino-tutte p.2
See more: ellis-monaghan-merino-tutte p.3
See more: ellis-monaghan-merino-tutte p.2
Convention: a point that is not a vertex of `G` reaches nothing, not even itself. -/
def Reachable (G : Graph α β) (x y : α) : Prop :=
  x ∈ V(G) ∧ Relation.ReflTransGen G.Adj x y

/-- `G` is connected: it has a vertex, and every vertex reaches every vertex. The graph without
vertices is not connected. -/
def Connected (G : Graph α β) : Prop :=
  V(G).Nonempty ∧ ∀ ⦃x⦄, x ∈ V(G) → ∀ ⦃y⦄, y ∈ V(G) → G.Reachable x y

/-- The number of connected components of a finite graph `G`: the number of sets of the form
"all that the vertex `x` reaches", for `x` a vertex of `G`.

See more: ellis-monaghan-merino-tutte p.2
See more: ellis-monaghan-merino-tutte p.3
See more: ellis-monaghan-merino-tutte p.2
Convention: the graph without vertices has 0 components. -/
noncomputable def numComponents [Finite α] [Finite β] (G : Graph α β) : ℕ :=
  {C : Set α | ∃ x ∈ V(G), C = {y | G.Reachable x y}}.ncard

/-- The cyclomatic number `|E| - |V| + k` of a finite graph `G` with `k` connected components,
as an integer.

See more: ellis-monaghan-merino-tutte p.2
See more: ellis-monaghan-merino-tutte p.3
See more: ellis-monaghan-merino-tutte p.3 -/
noncomputable def cyclomaticNumber [Finite α] [Finite β] (G : Graph α β) : ℤ :=
  (E(G).ncard : ℤ) - V(G).ncard + G.numComponents

/-- The edge `e` is a bridge of `G`: it joins two vertices of which one does not reach the other
once `e` is deleted. A loop is not a bridge. -/
def IsBridge (G : Graph α β) (e : β) : Prop :=
  ∃ x y, G.IsLink e x y ∧ ¬ (G.deleteEdges {e}).Reachable x y

/-- `G` is acyclic: each of its edges is a bridge. This says that `G` has no cycle, a cycle
being a closed walk of at least one edge that repeats neither an edge nor a vertex. -/
def IsAcyclic (G : Graph α β) : Prop :=
  ∀ ⦃e⦄, e ∈ E(G) → G.IsBridge e

/-- `G` is a tree: it is connected and acyclic. -/
def IsTree (G : Graph α β) : Prop :=
  G.Connected ∧ G.IsAcyclic

/-- `T` is a spanning tree of `G`: a subgraph of `G` with all the vertices of `G` that is a
tree. Loops and parallel edges of `G` are allowed.

See more: ellis-monaghan-merino-tutte p.2
See more: ellis-monaghan-merino-tutte p.3
See more: ellis-monaghan-merino-tutte p.2
Convention: a tree has a vertex, so the graph without vertices has no spanning tree. -/
def IsSpanningTree (T G : Graph α β) : Prop :=
  T ≤s G ∧ T.IsTree

/-- The cut that the edge `e` of the spanning tree `T` of `G` defines: the edges `f` of `G` for
which `T` with `e` taken out and `f` put in is again a spanning tree of `G`. -/
def fundCut (G T : Graph α β) (e : β) : Set β :=
  {f | f ∈ E(G) ∧ (G.restrict (insert f (E(T) \ {e}))).IsSpanningTree G}

/-- The cycle that the edge `e` of `G` outside the spanning tree `T` defines: the edges of `T`
with `e` added that are not bridges of it. These are the edges of the one cycle of `T` with `e`
added. -/
def fundCycle (G T : Graph α β) (e : β) : Set β :=
  {f | f ∈ E(G.restrict (insert e E(T))) ∧ ¬ (G.restrict (insert e E(T))).IsBridge f}

/-- The edge `e` is internally active for the spanning tree `T` of `G`: it is an edge of `T` and
comes before every other edge of the cut that it defines. -/
def IsInternallyActive [LinearOrder β] (G T : Graph α β) (e : β) : Prop :=
  e ∈ E(T) ∧ ∀ f ∈ G.fundCut T e, f ≠ e → e < f

/-- The edge `e` is externally active for the spanning tree `T` of `G`: it is an edge of `G`
outside `T` and comes before every other edge of the cycle that it defines. -/
def IsExternallyActive [LinearOrder β] (G T : Graph α β) (e : β) : Prop :=
  e ∈ E(G) ∧ e ∉ E(T) ∧ ∀ f ∈ G.fundCycle T e, f ≠ e → e < f

/-- The internal activity of the spanning tree `T` of `G`, for a total order on the edges: the
number of edges that are internally active for `T`.

See more: ellis-monaghan-merino-tutte p.7
See more: ellis-monaghan-merino-tutte p.6
See more: ellis-monaghan-merino-tutte p.7 -/
noncomputable def internalActivity [LinearOrder β] [Finite β] (G T : Graph α β)
    (_hT : T.IsSpanningTree G) : ℕ :=
  {e | G.IsInternallyActive T e}.ncard

/-- The external activity of the spanning tree `T` of `G`, for a total order on the edges: the
number of edges that are externally active for `T`.

See more: ellis-monaghan-merino-tutte p.7
See more: ellis-monaghan-merino-tutte p.6
See more: ellis-monaghan-merino-tutte p.7 -/
noncomputable def externalActivity [LinearOrder β] [Finite β] (G T : Graph α β)
    (_hT : T.IsSpanningTree G) : ℕ :=
  {e | G.IsExternallyActive T e}.ncard

open scoped Classical in
/-- The Tutte polynomial of a connected graph `G` with finitely many, totally ordered edges: the
sum of `x ^ i * y ^ j` over the spanning trees of `G`, where `i` is the internal and `j` the
external activity of the tree. The sum runs over the sets `S` of edges of `G` whose spanning
subgraph `G.restrict S` is a spanning tree, each spanning tree being given by one such set.

See more: ellis-monaghan-merino-tutte p.6
See more: ellis-monaghan-merino-tutte p.7
See more: ellis-monaghan-merino-tutte p.7
Convention: the variable `x` is `X 0` and `y` is `X 1`. -/
noncomputable def tuttePolynomial [Fintype β] [LinearOrder β] (G : Graph α β)
    (_hG : G.Connected) : MvPolynomial (Fin 2) ℤ :=
  ∑ S : {S : Finset β // (S : Set β) ⊆ E(G) ∧ (G.restrict S).IsSpanningTree G},
    MvPolynomial.X 0 ^ G.internalActivity (G.restrict S) S.2.2 *
      MvPolynomial.X 1 ^ G.externalActivity (G.restrict S) S.2.2

end Graph

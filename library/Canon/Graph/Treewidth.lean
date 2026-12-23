/-
The treewidth of a multigraph.
-/
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Treewidth

A tree decomposition of a graph covers the graph by bags of vertices that are arranged along a
tree, and its width measures the largest bag.  The treewidth of the graph is the smallest width
of a tree decomposition.  Graphs are Mathlib's multigraphs `Graph α β`: loops and parallel edges
are allowed, and they do not change the treewidth.

## Main definitions

* `Graph.TreeDecomposition`: a tree decomposition of a multigraph, with a given type of nodes.
* `Graph.TreeDecomposition.width`: one less than the largest number of vertices in a bag.
* `Graph.treewidth`: the smallest width of a tree decomposition.
-/

namespace Graph

open scoped Graph

variable {α β : Type*}

/-- A tree decomposition of a multigraph `G` with the nodes `ι`: a tree on `ι` and, for each node,
a finite set of vertices of `G`, the bag of the node.  Every vertex lies in some bag, the two ends
of every edge lie in a common bag, and for every vertex the nodes whose bags contain it form a
connected subtree.

See more: burton-homfly-pt-fpt p.3
Convention: the bags are finite sets of vertices; the tree is a connected graph without cycles on the type of nodes, which need not be finite; connected subtree means that the nodes whose bags contain the vertex induce a connected subgraph of the tree. -/
structure TreeDecomposition (G : Graph α β) (ι : Type*) where
  /-- The tree of the decomposition. -/
  tree : SimpleGraph ι
  /-- The graph on the nodes is a tree: connected and without cycles. -/
  isTree : tree.IsTree
  /-- The bag of a node. -/
  bag : ι → Finset α
  /-- Bags consist of vertices of the graph. -/
  bag_subset : ∀ i, (bag i : Set α) ⊆ V(G)
  /-- Every vertex lies in some bag. -/
  exists_mem_bag : ∀ v ∈ V(G), ∃ i, v ∈ bag i
  /-- The two ends of every edge lie in a common bag. -/
  exists_bag_of_isLink : ∀ ⦃e x y⦄, G.IsLink e x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
  /-- The nodes whose bags contain a given vertex induce a connected subgraph of the tree. -/
  preconnected : ∀ v, (tree.induce {i | v ∈ bag i}).Preconnected

/-- The width of a tree decomposition with finitely many nodes: one less than the largest number
of vertices in a bag. -/
def TreeDecomposition.width {G : Graph α β} {ι : Type*} [Fintype ι] (T : G.TreeDecomposition ι) :
    ℤ :=
  (Finset.univ.sup fun i => (T.bag i).card : ℕ) - 1

/-- The treewidth of a multigraph: the smallest width of a tree decomposition of the graph.  A
tree decomposition consists of a finite tree and a bag of vertices for each node of the tree,
such that every vertex lies in some bag, the two ends of every edge lie in a common bag, and the
bags that contain a given vertex form a connected subtree; its width is one less than the largest
number of vertices in a bag.  Loops and parallel edges are allowed.

See more: burton-homfly-pt-fpt p.3
Convention: an integer; the nodes of the tree are numbered 0, ..., n - 1; the graph without vertices has treewidth -1, its bags being empty; a graph with infinitely many vertices has no such decomposition and gets the default 0. -/
noncomputable def treewidth (G : Graph α β) : ℤ :=
  sInf {w | ∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = w}

end Graph

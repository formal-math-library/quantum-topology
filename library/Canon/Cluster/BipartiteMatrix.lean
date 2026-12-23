import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Exchange matrices of the bipartite quivers with a frozen copy of the vertices

Let `A` be a square integer matrix on `Fin n` whose negative entries are the edges of a graph, and
let `I₀` be one part of a bipartition of the graph.  The labels are `Fin (n + n)`: the vertex `i`
is `Fin.castAdd n i`, its frozen copy `i'` is `Fin.natAdd n i`.  As in the sources, the entry
`(u, k)` of a matrix is `1` for an arrow from `k` to `u` and `-1` for an arrow from `u` to `k`.

## Main definitions

* `Cluster.hernandezLeclercMatrix`: the matrix of the quiver of Hernandez and Leclerc.
* `Cluster.sourceMutatedMatrix`: the matrix of the quiver mutated at one part `J`, with arrows
  `i → j`, `i' → i`, `j → i'` for edges from `i ∈ J` to `j ∉ J`.
-/

namespace Cluster

/-- The exchangeable labels: the first `n` of the labels `Fin (n + n)`, the last `n` being frozen.

See more: hernandez-leclerc-cluster-algebras-quantum p.13
Convention: labels start at `0`. -/
def mutableLabels (n : ℕ) : Finset (Fin (n + n)) :=
  Finset.univ.filter fun u => (u : ℕ) < n

/-- The vertex named by an exchangeable label. -/
def mutableVertex {n : ℕ} (k : mutableLabels n) : Fin n :=
  ⟨(k : Fin (n + n)), (Finset.mem_filter.1 k.2).2⟩

/-- The `2n × n` exchange matrix `B̃` of the quiver `Γ` of Hernandez and Leclerc: the graph
oriented with the vertices of `I₀` as sources and the others as sinks, and between `i` and its
frozen copy `i'` an arrow into `i` for `i ∈ I₀` and out of `i` otherwise.  So
`b_{ij} = -1` for an edge from `i ∈ I₀` to `j`, `1` for an edge from `i ∉ I₀` to `j`, and
`b_{i'i}` is `-1` or `1` as `i` is in `I₀` or not.

See more: hernandez-leclerc-cluster-algebras-quantum p.13
See more: nakajima-quiver-varieties-cluster p.37
Convention: as printed, an entry `1` is an arrow from the column to the row. The diagram is given by a square matrix with the edges at negative entries, as in a Cartan matrix; stated for every square matrix and set of vertices, the source's case being a Dynkin diagram and a bipartition. -/
def hernandezLeclercMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n)) :
    Matrix (Fin (n + n)) (mutableLabels n) ℤ :=
  Matrix.of fun u k => Fin.addCases
    (fun i => if A i (mutableVertex k) < 0 then (if i ∈ I₀ then -1 else 1) else 0)
    (fun i => if i = mutableVertex k then (if i ∈ I₀ then -1 else 1) else 0) u

/-- The `2n × n` exchange matrix of the bipartite quiver mutated at one part `J`: arrows
`i → j` for an edge from `i ∈ J` to `j ∉ J`, `i' → i` for every vertex `i`, and `j → i'` for every
such edge, the first and the last kind each as many as the edge's multiplicity `-a_ij`.  When `J`
and `Jᶜ` are a bipartition it is what mutating at all the vertices of `J` the bipartite quiver
with sources `Jᶜ` gives, that quiver taken with `-a_ij` arrows for an edge; without multiple edges
this quiver is that of `hernandezLeclercMatrix`, with multiple edges it is not, as that matrix has
one arrow for each negative entry.  For `J = I₁` this is Nakajima's quiver of the variables `z`,
and for `J = I₀` the same quiver with the names of the two parts exchanged.

See more: nakajima-quiver-varieties-cluster p.38
See more: hernandez-leclerc-cluster-algebras-quantum p.13
Convention: entries as for `hernandezLeclercMatrix`. The argument is the part of the vertices mutated, the source's being `I₁`, so its quiver for `(I₀, I₁)` is the matrix at `I₁`. Any square matrix and any set of vertices: a negative entry `a` is `-a` edges, so a simple edge for a simply laced diagram. -/
def sourceMutatedMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (J : Finset (Fin n)) :
    Matrix (Fin (n + n)) (mutableLabels n) ℤ :=
  Matrix.of fun u k => Fin.addCases
    (fun i => if A i (mutableVertex k) < 0 then
      (if i ∈ J then A i (mutableVertex k) else -A i (mutableVertex k)) else 0)
    (fun i => if i = mutableVertex k then -1
      else if i ∈ J ∧ A i (mutableVertex k) < 0 then -A i (mutableVertex k) else 0) u

end Cluster

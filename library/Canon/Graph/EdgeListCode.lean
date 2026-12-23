import Mathlib.Data.Nat.Bits
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Order.Fin.Basic

/-!
# The edge-list code of a finite multigraph

An algorithm on multigraphs reads its input as a binary word. A finite multigraph on the
vertices `1, …, n` is given by the number `n` and the list of its edges, each an unordered pair
of vertices: a term of `Σ n : ℕ, List (Sym2 (Fin n))`, in which the element `i` of `Fin n` stands
for the vertex labelled `i + 1`. Loops and repeated edges are allowed. This file fixes the word
that writes such a multigraph.

* `Graph.selfDelimitingNat k`: the numeral of `k` that shows where it ends.
* `Graph.edgeListCode G`: the word of the multigraph `G`.
-/

namespace Graph

/-- The self-delimiting numeral of a natural number `k`: the binary digits of `k`, most
significant digit first and without leading zeros (the single digit `0` for `k = 0`), each of
them written twice, and then the two digits `0`, `1` as an end mark. -/
def selfDelimitingNat (k : ℕ) : List Bool :=
  (if k = 0 then [false] else k.bits.reverse).flatMap (fun b => [b, b]) ++ [false, true]

/-- The edge-list code of the multigraph with the vertices `1, …, n` and the list `es` of edges,
each an unordered pair of vertices, where loops and repeated edges may occur. It is the binary
word made of the self-delimiting numerals of `n`, of the number `m` of edges and then, for each
edge in the order of the list, of the label of its smaller end followed by the label of its
larger end.

See more: standard textbooks
Convention: the element `i` of `Fin n` is the vertex with label `i + 1`; the digit 1 is `true`. -/
def edgeListCode (G : Σ n : ℕ, List (Sym2 (Fin n))) : List Bool :=
  selfDelimitingNat G.1 ++ selfDelimitingNat G.2.length ++
    G.2.flatMap fun e => selfDelimitingNat ((e.inf : ℕ) + 1) ++ selfDelimitingNat ((e.sup : ℕ) + 1)

end Graph

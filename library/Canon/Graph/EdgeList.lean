import Mathlib.Combinatorics.Graph.Basic

/-!
# The multigraph with prescribed ends of edges

A finite multigraph on the vertices `Fin n` is specified by saying, for each of its edges, which
two vertices are its ends (the same vertex twice for a loop). `Graph.Code.toGraph` turns such a
specification, a list of pairs of vertices, into a multigraph in the sense of Mathlib's `Graph`:
a set of vertices and a set of edges with an incidence relation. How such a multigraph is written
as a word, to be the input of a machine, is a different matter: see `Graph.edgeListCode`.
-/

namespace Graph

/-- The multigraph on the vertex set `Fin n` in which the ends of the edges are prescribed by
`es`. The vertices are all `n` elements of `Fin n`, the edges are the positions of the list, and
the ends of the edge at position `i` are the two entries of the `i`-th pair, their order being
forgotten. So a pair with equal entries gives a loop, a pair that occurs several times gives
parallel edges, and a vertex that occurs in no pair is isolated.

See more: standard textbooks
Convention: the element `i` of `Fin n` is the vertex with label `i + 1`, and a pair may be listed in either order; the binary word that writes a multigraph is a separate notion, `Graph.edgeListCode`, with the smaller end first. -/
def Code.toGraph {n : ℕ} (es : List (Fin n × Fin n)) : Graph (Fin n) (Fin es.length) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink i x y := s(x, y) = s(es[i].1, es[i].2)
  isLink_symm := fun i _ => ⟨fun x y h => Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink := fun i x y v w h h' => by
    rcases Sym2.eq_iff.1 (h.trans h'.symm) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  edge_mem_iff_exists_isLink := fun i => ⟨fun _ => ⟨es[i].1, es[i].2, rfl⟩, fun _ => trivial⟩
  left_mem_of_isLink := fun _ _ _ _ => trivial

end Graph

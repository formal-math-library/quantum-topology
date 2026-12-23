/-
The Bollobás–Riordan polynomial of a ribbon graph.
-/
import Canon.Combinatorics.RibbonGraph
import Canon.Graph.Rank
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Spanning subgraphs of a ribbon graph and the Bollobás–Riordan polynomial

A ribbon graph is thickened to a compact oriented surface: a disc for each vertex and a band for
each edge, the bands glued along the boundary of a disc in the cyclic order at its vertex.  A set
`F` of edges gives a spanning subgraph, with all the vertices, whose surface has a number of
boundary circles.  Together with the rank and the nullity of `F` in the underlying graph this
number gives the Bollobás–Riordan polynomial.

## Main definitions

* `Combinatorics.RibbonGraph.Edge`, `Combinatorics.RibbonGraph.underlyingGraph`: the edges and
  the multigraph underlying a ribbon graph.
* `Combinatorics.RibbonGraph.numBoundary`: the boundary circles of a spanning subgraph.
* `Combinatorics.RibbonGraph.genus`: the genus of a ribbon graph.
* `Combinatorics.RibbonGraph.bollobasRiordan`: the Bollobás–Riordan polynomial.
-/

namespace Combinatorics.RibbonGraph

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H)

/-- Being equal or the two ends of one edge is an equivalence relation on the half-edges. -/
theorem edgeRel_equivalence : Equivalence fun h h' : H => h' = h ∨ h' = G.flip h := by
  refine ⟨fun h => Or.inl rfl, ?_, ?_⟩
  · rintro h h' (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (G.flip_flip h).symm
  · rintro h h' h'' (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (G.flip_flip h)

/-- Two half-edges are the ends of one edge. -/
def edgeSetoid : Setoid H := ⟨fun h h' => h' = h ∨ h' = G.flip h, G.edgeRel_equivalence⟩

/-- The edges of a ribbon graph: the pairs `{h, flip h}` of half-edges, that is the orbits of the
involution `flip`, so that their number is half that of the half-edges.

See more: dfkls-jones-polynomial-graphs p.3
See more: dfkls-jones-polynomial-graphs p.8 -/
def Edge : Type _ := Quotient G.edgeSetoid

/-- The edge of which a half-edge is an end. -/
def edgeOf (h : H) : G.Edge := Quotient.mk G.edgeSetoid h

instance instFiniteEdge : Finite G.Edge := inferInstanceAs (Finite (Quotient G.edgeSetoid))

/-- The two ends of an edge have that edge. -/
theorem edgeOf_flip (h : H) : G.edgeOf (G.flip h) = G.edgeOf h :=
  Quotient.sound (Or.inr (G.flip_flip h).symm)

/-- The multigraph underlying a ribbon graph: the vertices and edges, without the cyclic orders.
An edge with the ends `h` and `flip h` links the vertices at which these ends lie; an edge whose
ends lie at one vertex is a loop, and parallel edges are allowed.

See more: dfkls-jones-polynomial-graphs p.3
Convention: every element of `V` is a vertex, also one at which no half-edge lies. -/
def underlyingGraph : Graph V G.Edge where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := ∃ h, G.edgeOf h = e ∧ G.vert h = u ∧ G.vert (G.flip h) = v
  isLink_symm := by
    intro e _
    refine ⟨fun u v ⟨h, he, hu, hv⟩ => ⟨G.flip h, ?_, hv, ?_⟩⟩
    · rw [edgeOf_flip, he]
    · rw [G.flip_flip, hu]
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v x y ⟨h, rfl, rfl, rfl⟩ ⟨h', he, rfl, rfl⟩
    rcases (Quotient.exact he : h = h' ∨ h = G.flip h') with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink := by
    intro e
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ e⟩
    obtain ⟨h, rfl⟩ := Quotient.exists_rep e
    exact ⟨_, _, h, rfl, rfl, rfl⟩
  left_mem_of_isLink := by
    intro e u v _
    exact Set.mem_univ u

open Classical in
/-- The exchange of the two ends of every edge in `F`; the ends of the other edges stay. -/
noncomputable def flipOn (F : Set G.Edge) : Equiv.Perm H :=
  Function.Involutive.toPerm (fun h => if G.edgeOf h ∈ F then G.flip h else h) fun h => by
    by_cases hF : G.edgeOf h ∈ F <;> simp [hF, G.edgeOf_flip, G.flip_flip]

/-- The number `bc(F)` of boundary circles of the surface of the spanning subgraph with the edge
set `F`: a disc for each vertex of `G` and a band for each edge in `F`.

Between two successive half-edges at a vertex lies a piece of the boundary of the disc of that
vertex.  Following the boundary, one comes to the next half-edge `h`; if the edge of `h` is in `F`
one crosses along the band to its other end, otherwise one stays, and goes on to the half-edge
that follows.  So the circles through such pieces are the cycles of `h ↦ next (flip_F h)`; every
other circle bounds the disc of a vertex at which no half-edge lies.

See more: dfkls-jones-polynomial-graphs p.3
See more: dfkls-jones-polynomial-graphs p.8
Convention: the faces are counted by the cycles of the successor after the flip; the order of these two permutations does not change the count; a vertex without half-edges gives one circle. -/
noncomputable def numBoundary (F : Set G.Edge) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (G.next * G.flipOn F))) +
    (Set.range G.vert)ᶜ.ncard

/-- The number `k(F)` of connected components of the spanning subgraph with the edge set `F`:
the number of vertices less the rank of `F`. -/
noncomputable def numComponentsOn (F : Set G.Edge) : ℕ :=
  Nat.card V - G.underlyingGraph.rank F

/-- The genus of a ribbon graph: the genus of the closed oriented surface made by capping each
boundary circle of its surface with a disc, summed over the components, so
`2 g = 2 k - V + E - bc`.

See more: dfkls-jones-polynomial-graphs p.3
See more: dfkls-jones-polynomial-graphs p.8
Convention: for a disconnected ribbon graph the genera of the components are added; the surface is the one with a disc for every vertex, isolated ones included. -/
noncomputable def genus : ℕ :=
  (2 * G.numComponentsOn Set.univ + Nat.card G.Edge - (Nat.card V + G.numBoundary Set.univ)) / 2

open Classical in
/-- The Bollobás–Riordan polynomial of a ribbon graph,
`C(G; x, y, z) = ∑ (x - 1) ^ (r(G) - r(F)) * y ^ n(F) * z ^ g(F)`,
a sum over the sets `F` of edges, that is over the spanning subgraphs; here `r` is the rank, `n`
the nullity and `g` the genus, `2 g(F) = k(F) - bc(F) + n(F)` for `k` the number of components and
`bc` the number of boundary circles.

See more: dfkls-jones-polynomial-graphs p.8
Convention: `x`, `y`, `z` are `X 0`, `X 1`, `X 2`; the exponent of `z` is the genus, as in the source, so the polynomial written with the exponent `k - bc + n`, which is twice the genus, is this one at `z ↦ z ^ 2`. -/
noncomputable def bollobasRiordan : MvPolynomial (Fin 3) ℤ :=
  haveI := Fintype.ofFinite G.Edge
  ∑ F : Finset G.Edge,
    (MvPolynomial.X 0 - 1) ^ (G.underlyingGraph.rank Set.univ - G.underlyingGraph.rank ↑F) *
      MvPolynomial.X 1 ^ G.underlyingGraph.nullity ↑F *
      MvPolynomial.X 2 ^
        ((G.numComponentsOn ↑F + G.underlyingGraph.nullity ↑F - G.numBoundary ↑F) / 2)

end Combinatorics.RibbonGraph

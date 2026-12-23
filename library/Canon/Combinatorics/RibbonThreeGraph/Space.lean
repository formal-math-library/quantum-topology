/-
The space of 3-graphs: the span of the 3-graphs modulo the antisymmetry and IHX relations.
-/
import Canon.Combinatorics.RibbonThreeGraph
import Canon.Combinatorics.RibbonThreeGraph.Moves
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The space of 3-graphs

The space `Γ` of 3-graphs of the theory of Vassiliev knot invariants is spanned by the 3-graphs,
isomorphic 3-graphs being equal, modulo two families of relations: the antisymmetry relations,
by which a 3-graph changes sign when the cyclic order at one vertex is reversed, and the IHX
relations `I = H - X` between three 3-graphs that differ around one edge.

## Main definitions

* `RibbonThreeGraph.spaceRelators`: the relations.
* `RibbonThreeGraph.Space R`: the space of 3-graphs over a commutative ring `R`.
* `RibbonThreeGraph.Space.mk`: the class of a 3-graph in the space.
-/

open FockGoncharov

namespace RibbonThreeGraph

/-- The relations of the space of 3-graphs, as elements of the free module on the 3-graphs with
edges indexed by the sets `Fin n`:

* `G - G'` for two isomorphic 3-graphs `G` and `G'`;
* `G + G'`, the antisymmetry relation, where `G'` is `G` with the cyclic order reversed at the
  vertex of a half-edge `d`;
* `G - H + X`, the IHX relation, where `d` is a half-edge of an edge of `G` whose two ends lie
  at different vertices, and `H` and `X` are the graphs `ihxH` and `ihxX` at this edge. -/
def spaceRelators (R : Type*) [CommRing R] : Set ((Σ n : ℕ, RibbonThreeGraph (Fin n)) →₀ R) :=
  {r | (∃ (n n' : ℕ) (G : RibbonThreeGraph (Fin n)) (G' : RibbonThreeGraph (Fin n')),
        G.IsIso G' ∧ r = Finsupp.single ⟨n, G⟩ 1 - Finsupp.single ⟨n', G'⟩ 1) ∨
      (∃ (n : ℕ) (G G' : RibbonThreeGraph (Fin n)) (d : Fin n × Bool),
        G'.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt d ∧
          r = Finsupp.single ⟨n, G⟩ 1 + Finsupp.single ⟨n, G'⟩ 1) ∨
      ∃ (n : ℕ) (G H X : RibbonThreeGraph (Fin n)) (d : Fin n × Bool),
        ¬G.rot.SameCycle d (otherEnd d) ∧
          H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxH d ∧
          X.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxX d ∧
          r = Finsupp.single ⟨n, G⟩ 1 - Finsupp.single ⟨n, H⟩ 1 + Finsupp.single ⟨n, X⟩ 1}

/-- The space `Γ` of 3-graphs over the commutative ring `R`: the `R`-module spanned by the
3-graphs modulo the antisymmetry relations and the IHX relations, isomorphic 3-graphs being
equal. By the antisymmetry relation a 3-graph changes sign when the cyclic order of the three
half-edges at one vertex is reversed. The IHX relation `I = H - X` holds between three 3-graphs
that are the same outside an edge with ends at two different vertices: around this edge, with
the four neighbouring half-edges `a, b` at one end and `c, e` at the other, `I` has the vertices
`(u, a, b)` and `(v, c, e)`, `H` has `(u, b, c)` and `(v, e, a)`, and `X` has `(u, a, c)` and
`(v, e, b)`, where `u, v` are the two half-edges of the edge.

The space is the direct sum over the degrees `n` of the spaces `Γ_n` spanned by the 3-graphs of
degree `n`, since the relations are between 3-graphs of one degree.

See more: cdm-vassiliev-book p.208
See more: cdm-vassiliev-book p.130
See more: cdm-vassiliev-book p.131
Convention: this is the whole graded space, the direct sum of the spaces of 3-graphs of degree n over all n, over any commutative ring in place of the rationals; it is spanned by the 3-graphs with edges indexed by the sets Fin n, to which every 3-graph is isomorphic. -/
abbrev Space (R : Type*) [CommRing R] : Type _ :=
  ((Σ n : ℕ, RibbonThreeGraph (Fin n)) →₀ R) ⧸ Submodule.span R (spaceRelators R)

/-- The class of a 3-graph in the space of 3-graphs. -/
noncomputable def Space.mk (R : Type*) [CommRing R] {n : ℕ} (G : RibbonThreeGraph (Fin n)) : Space R :=
  Submodule.Quotient.mk (Finsupp.single ⟨n, G⟩ 1)

end RibbonThreeGraph

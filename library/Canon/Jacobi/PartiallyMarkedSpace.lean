import Canon.Jacobi.TangleSpace

/-!
# Partially marked diagrams

A partially marked diagram is a Chinese character some of whose arcs are marked `=` or `×`, the
other arcs carrying no mark. The space `B^{pm}` is spanned by these diagrams. On unmarked arcs
the relations AS and IHX of the space `B` of Chinese characters are imposed, on marked arcs the
relations AS and IH of the space `B^m` of marked diagrams, and nothing at a vertex or an `I` at
which marked and unmarked arcs meet.

## Main definitions

* `Jacobi.PartiallyMarkedDiagram`: the Chinese characters with a mark on some of the arcs.
* `Jacobi.PartiallyMarkedSpace k`: the space `B^{pm}` over `k`.
* `Jacobi.PartiallyMarkedSpace.of k M`: the class of the partially marked diagram `M`.
-/

noncomputable section

namespace Jacobi

open Finsupp

/-- A partially marked diagram: a Chinese character some of whose arcs, possibly none and
possibly all, are marked `=` or `×`. It is given by the Chinese character, with its univalent
vertices listed in some order, and by the marks, read at the half-edges: `none` on an unmarked
arc, `some true` for `×` and `some false` for `=`. The two halves of an arc carry the same
mark. -/
abbrev PartiallyMarkedDiagram : Type 1 :=
  Σ D : TangleDiagram Unit,
    {c : HalfEdge D.V D.L → Option Bool // ∀ x, c (D.graph.pair x) = c x}

namespace PartiallyMarkedDiagram

/-- The Chinese character of a partially marked diagram. -/
abbrev diagram (M : PartiallyMarkedDiagram) : TangleDiagram Unit :=
  M.1

/-- The mark of the arc through a half-edge: `none` when the arc is unmarked, `some true` for
`×`, `some false` for `=`. -/
abbrev mark (M : PartiallyMarkedDiagram) : HalfEdge M.diagram.V M.diagram.L → Option Bool :=
  M.2.1

/-- The two halves of an arc carry the same mark. -/
theorem mark_pair (M : PartiallyMarkedDiagram) (x : HalfEdge M.diagram.V M.diagram.L) :
    M.mark (M.diagram.graph.pair x) = M.mark x :=
  M.2.2 x

/-- The partially marked diagram in which the half-edges in slots `i` and `j` of the trivalent
vertex `v` have exchanged their partners, each arc keeping its mark or staying unmarked: for
`i ≠ j` the cyclic order at `v` is reversed. -/
def swapSlots (M : PartiallyMarkedDiagram) (v : M.diagram.V) (i j : Fin 3) :
    PartiallyMarkedDiagram :=
  ⟨M.diagram.swapSlots v i j,
    fun x => M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x), fun x => by
      change M.mark (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
          (M.diagram.graph.pair ((Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))).symm x)))) = _
      rw [Equiv.swap_apply_self, M.mark_pair, Equiv.symm_swap]⟩

/-- For an arc that joins slot `0` of `v` to slot `0` of `w`: the partially marked diagram in
which slot `2` of `v` and slot `j` of `w` (`j = 1` or `2`) have exchanged their partners, each
arc keeping its mark or staying unmarked. -/
def ihxSwap (M : PartiallyMarkedDiagram) (v w : M.diagram.V) (j : Fin 3)
    (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    PartiallyMarkedDiagram :=
  ⟨M.diagram.ihxSwap v w j hD hj,
    fun x => M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) x), fun x => by
      change M.mark (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))
        (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))
          (M.diagram.graph.pair ((Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))).symm x)))) = _
      rw [Equiv.swap_apply_self, M.mark_pair, Equiv.symm_swap]⟩

/-- The partially marked diagram with one further `×` on each marked half-edge at the trivalent
vertex `v`: a marked arc changes its mark when exactly one of its ends is at `v`, a marked arc
with both ends at `v` receives two `×` and keeps its mark, and an unmarked arc stays unmarked. -/
def addCrosses (M : PartiallyMarkedDiagram) (v : M.diagram.V) : PartiallyMarkedDiagram :=
  ⟨M.diagram,
    fun x => (M.mark x).map fun b => xor b
      (xor (decide (Diagram.vertexOf x = Sum.inl v))
        (decide (Diagram.vertexOf (M.diagram.graph.pair x) = Sum.inl v))), fun x => by
      beta_reduce
      rw [M.mark_pair, M.diagram.graph.pair_pair, Bool.xor_comm (decide _)]⟩

/-- For an arc that joins slot `0` of `v` to slot `0` of `w`, the `I`-picture: the partially
marked diagram in which the four outer half-edges `(v, 1)`, `(v, 2)`, `(w, 1)`, `(w, 2)` have
passed their partners on, each to the next and the last to the first, every arc keeping its mark
or staying unmarked. This is the `H`-picture: the outer arcs that left `(v, 2)` and `(w, 1)` now
meet at `w`, those that left `(w, 2)` and `(v, 1)` meet at `v`, and the cyclic orders at the two
vertices are those of the plane. -/
def turn (M : PartiallyMarkedDiagram) (v w : M.diagram.V)
    (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) : PartiallyMarkedDiagram :=
  PartiallyMarkedDiagram.swapSlots
    (PartiallyMarkedDiagram.swapSlots (M.ihxSwap v w 2 hD (by decide)) v 1 2) w 1 2

/-- Two partially marked diagrams are identified when bijections of their trivalent vertices and
of their univalent vertices carry the arcs of the first to the arcs of the second, marked arcs
to arcs with the same mark and unmarked arcs to unmarked arcs. The three slots of every
trivalent vertex are kept in place; the order in which the univalent vertices are listed plays
no role. -/
def Iso (M N : PartiallyMarkedDiagram) : Prop :=
  ∃ (f : M.diagram.V ≃ N.diagram.V) (g : M.diagram.L ≃ N.diagram.L),
    N.diagram.graph =
      M.diagram.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) ∧
    ∀ x, N.mark (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g x) = M.mark x

end PartiallyMarkedDiagram

namespace PartiallyMarkedSpace

variable (k : Type*) [CommRing k]

/-- The relations imposed on formal combinations of partially marked diagrams.

* Identified diagrams are equal, and so are the diagrams that differ by a turn of the three
  slots of a trivalent vertex: only the cyclic order at a vertex matters.
* AS of `B`, at a trivalent vertex whose three half-edges are unmarked: reversing the cyclic
  order changes the sign.
* IHX of `B`, for an unmarked arc joining slot `0` of `v` to slot `0` of another vertex `w`, the
  four outer half-edges at `v` and `w` being unmarked: the diagram equals the sum of the two
  diagrams in which slot `2` of `v` has exchanged partners with slot `1`, respectively slot `2`,
  of `w`.
* AS of `B^m`, at a trivalent vertex whose three half-edges are marked: the diagram equals the
  diagram in which the cyclic order at the vertex is reversed and one further `×` is put on each
  of its three half-edges.
* IH of `B^m`, for an arc marked `=` joining slot `0` of `v` to slot `0` of another vertex `w`,
  the four outer half-edges at `v` and `w` being marked: the diagram, an `I`, equals the `H` on
  the same outer arcs. -/
def relators : Set (PartiallyMarkedDiagram →₀ k) :=
  {x | ∃ M N : PartiallyMarkedDiagram, M.Iso N ∧ x = single N 1 - single M 1} ∪
  {x | ∃ (M : PartiallyMarkedDiagram) (v : M.diagram.V),
      x = single ((M.swapSlots v 0 1).swapSlots v 1 2) 1 - single M 1} ∪
  {x | ∃ (M : PartiallyMarkedDiagram) (v : M.diagram.V) (i j : Fin 3), i ≠ j ∧
      (∀ a, M.mark (Sum.inl (v, a)) = none) ∧
      x = single (M.swapSlots v i j) 1 + single M 1} ∪
  {x | ∃ (M : PartiallyMarkedDiagram) (v w : M.diagram.V)
      (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w ∧
      (∀ a, M.mark (Sum.inl (v, a)) = none ∧ M.mark (Sum.inl (w, a)) = none) ∧
      x = single M 1 - single (M.ihxSwap v w 1 hD (by decide)) 1
        - single (M.ihxSwap v w 2 hD (by decide)) 1} ∪
  {x | ∃ (M : PartiallyMarkedDiagram) (v : M.diagram.V) (i j : Fin 3), i ≠ j ∧
      (∀ a, M.mark (Sum.inl (v, a)) ≠ none) ∧
      x = single ((M.swapSlots v i j).addCrosses v) 1 - single M 1} ∪
  {x | ∃ (M : PartiallyMarkedDiagram) (v w : M.diagram.V)
      (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w ∧
      M.mark (Sum.inl (v, 0)) = some false ∧
      (∀ a, M.mark (Sum.inl (v, a)) ≠ none ∧ M.mark (Sum.inl (w, a)) ≠ none) ∧
      x = single (M.turn v w hD) 1 - single M 1}

end PartiallyMarkedSpace

/-- The space `B^{pm}` of partially marked diagrams over `k`: formal linear combinations of
partially marked diagrams, that is of Chinese characters some of whose arcs, possibly none and
possibly all, are marked `=` or `×`, modulo the subspace spanned by the following local
relations, in which the rest of the diagram, marks included, is the same in all terms. Where
every arc of the relation is unmarked: the relations AS and IHX of the space `B` of Chinese
characters. At a trivalent vertex all of whose half-edges are marked: the relation AS of the
space `B^m` of marked diagrams, which reverses the cyclic order at the vertex and puts one
further `×` on each of its three half-edges. Where every arc of the relation is marked: the
relation IH of `B^m`, between an `I` whose middle arc is marked `=` and the `H` on the same four
outer arcs. No relation is imposed at a vertex at which marked and unmarked half-edges meet, for
instance a vertex with an unmarked loop and a marked third arc.

See more: bar-natan-vassiliev-invariants p.49
See more: bar-natan-vassiliev-invariants p.49
Convention: AS and IHX (`I = H + X`) of `B` as in `Jacobi.OpenSpace`; AS and IH of `B^m` have coefficient `+1`, as in `Jacobi.MarkedSpace`; the cyclic order at `v` is that of its slots `(v,0)`, `(v,1)`, `(v,2)`, turns of the slots are identified, IHX and IH are stated at slots `0`; any commutative ring `k`. -/
def PartiallyMarkedSpace (k : Type*) [CommRing k] : Type _ :=
  (PartiallyMarkedDiagram →₀ k) ⧸ Submodule.span k (PartiallyMarkedSpace.relators k)
deriving AddCommGroup, Module k

namespace PartiallyMarkedSpace

variable (k : Type*) [CommRing k]

/-- The class of a partially marked diagram in `B^{pm}`. -/
def of (M : PartiallyMarkedDiagram) : PartiallyMarkedSpace k :=
  Submodule.mkQ _ (single M 1)

end PartiallyMarkedSpace

end Jacobi

end

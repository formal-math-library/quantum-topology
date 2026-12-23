import Canon.Jacobi.TangleSpace

/-!
# Marked diagrams modulo AS and IH

A marked diagram is a Chinese character, a uni-trivalent graph with a cyclic order at each
trivalent vertex and a univalent vertex in each component, whose arcs are marked `=` or `×`. The
space `B^m` is spanned by the marked diagrams, modulo two local relations: the marked
antisymmetry relation, which reverses a vertex and adds a `×` on each of its three arcs, and the
relation that turns an `I` with middle arc `=` into an `H`. Both relations have coefficient `+1`.

## Main definitions

* `Jacobi.MarkedDiagram`: the Chinese characters with a mark on each arc.
* `Jacobi.MarkedSpace k`: the space `B^m` over `k`.
* `Jacobi.MarkedSpace.of k M`: the class of the marked diagram `M`.
-/

noncomputable section

namespace Jacobi

open Finsupp

/-- A marked diagram: a Chinese character whose arcs are marked `=` or `×`. It is given by the
Chinese character, with its univalent vertices listed in some order, and by the marks, read at
the half-edges, `true` for `×` and `false` for `=`: the two halves of an arc carry the same mark,
that of the arc. -/
abbrev MarkedDiagram : Type 1 :=
  Σ D : TangleDiagram Unit, {c : HalfEdge D.V D.L → Bool // ∀ x, c (D.graph.pair x) = c x}

namespace MarkedDiagram

/-- The Chinese character of a marked diagram, its univalent vertices listed in some order. -/
abbrev diagram (M : MarkedDiagram) : TangleDiagram Unit :=
  M.1

/-- The mark of the arc through a half-edge: `true` for `×`, `false` for `=`. -/
abbrev cross (M : MarkedDiagram) : HalfEdge M.diagram.V M.diagram.L → Bool :=
  M.2.1

/-- The two halves of an arc carry the same mark. -/
theorem cross_pair (M : MarkedDiagram) (x : HalfEdge M.diagram.V M.diagram.L) :
    M.cross (M.diagram.graph.pair x) = M.cross x :=
  M.2.2 x

/-- The marked diagram in which the half-edges in slots `i` and `j` of the trivalent vertex `v`
have exchanged their partners, each arc keeping its mark: for `i ≠ j` the cyclic order at `v` is
reversed. -/
def swapSlots (M : MarkedDiagram) (v : M.diagram.V) (i j : Fin 3) : MarkedDiagram :=
  ⟨M.diagram.swapSlots v i j,
    fun x => M.cross (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x), fun x => by
      change M.cross (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
          (M.diagram.graph.pair ((Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))).symm x)))) = _
      rw [Equiv.swap_apply_self, M.cross_pair, Equiv.symm_swap]⟩

/-- The marked diagram with one further `×` on each of the three half-edges at the trivalent
vertex `v`: an arc changes its mark when exactly one of its ends is at `v`, and an arc with both
ends at `v` receives two `×` and keeps its mark. -/
def addCrosses (M : MarkedDiagram) (v : M.diagram.V) : MarkedDiagram :=
  ⟨M.diagram,
    fun x => xor (M.cross x)
      (xor (decide (Diagram.vertexOf x = Sum.inl v))
        (decide (Diagram.vertexOf (M.diagram.graph.pair x) = Sum.inl v))), fun x => by
      beta_reduce
      rw [M.cross_pair, M.diagram.graph.pair_pair, Bool.xor_comm (decide _)]⟩

/-- For an arc that joins slot `0` of `v` to slot `0` of `w`, the `I`-picture: the marked diagram
in which the four outer half-edges `(v, 1)`, `(v, 2)`, `(w, 1)`, `(w, 2)` have passed their
partners on, each to the next and the last to the first, every arc keeping its mark. This is the
`H`-picture: the outer arcs that left `(v, 2)` and `(w, 1)` now meet at `w`, those that left
`(w, 2)` and `(v, 1)` meet at `v`, and the cyclic orders at the two vertices are those of the
plane. -/
def turn (M : MarkedDiagram) (v w : M.diagram.V)
    (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) : MarkedDiagram :=
  MarkedDiagram.swapSlots (MarkedDiagram.swapSlots
    ⟨M.diagram.ihxSwap v w 2 hD (by decide),
      fun x => M.cross (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) x), fun x => by
        change M.cross (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))
          (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))
            (M.diagram.graph.pair ((Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))).symm x)))) = _
        rw [Equiv.swap_apply_self, M.cross_pair, Equiv.symm_swap]⟩ v 1 2) w 1 2

/-- Two marked diagrams are identified when bijections of their trivalent vertices and of their
univalent vertices carry the arcs of the first to the arcs of the second, with the same marks.
The three slots of every trivalent vertex are kept in place; the order in which the univalent
vertices are listed plays no role. -/
def Iso (M N : MarkedDiagram) : Prop :=
  ∃ (f : M.diagram.V ≃ N.diagram.V) (g : M.diagram.L ≃ N.diagram.L),
    N.diagram.graph =
      M.diagram.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) ∧
    ∀ x, N.cross (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g x) = M.cross x

end MarkedDiagram

namespace MarkedSpace

variable (k : Type*) [CommRing k]

/-- The relations imposed on formal combinations of marked diagrams, each with coefficient `+1`.

* Identified diagrams are equal.
* AS: a diagram equals the diagram in which the cyclic order at a trivalent vertex is reversed
  and one further `×` is put on each of the three half-edges at that vertex.
* IH, for an arc marked `=` that joins slot `0` of `v` to slot `0` of another vertex `w`: the
  diagram, an `I`, equals the `H` in which the four outer half-edges are joined in pairs the
  other way, with the cyclic orders of the plane. -/
def relators : Set (MarkedDiagram →₀ k) :=
  {x | ∃ M N : MarkedDiagram, M.Iso N ∧ x = single N 1 - single M 1} ∪
  {x | ∃ (M : MarkedDiagram) (v : M.diagram.V) (i j : Fin 3), i ≠ j ∧
      x = single ((M.swapSlots v i j).addCrosses v) 1 - single M 1} ∪
  {x | ∃ (M : MarkedDiagram) (v w : M.diagram.V)
      (hD : M.diagram.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w ∧
      M.cross (Sum.inl (v, 0)) = false ∧ x = single (M.turn v w hD) 1 - single M 1}

end MarkedSpace

/-- The space `B^m` of marked diagrams over `k`: formal linear combinations of marked diagrams,
that is of Chinese characters whose arcs are marked `=` or `×`, modulo the subspace spanned by
all instances of the two local relations AS and IH, both with coefficient `+1`. AS equates a
diagram with the one in which the cyclic order at a trivalent vertex is reversed and one further
`×` is put on each of the three arcs at that vertex, where two `×` on an arc cancel. IH equates
an `I` whose middle arc is marked `=` with the `H` on the same four outer arcs, which keep their
marks, the middle arc of the `H` being marked `=` and the cyclic orders being those of the plane
in both pictures. Diagrams that differ by a renaming of vertices are equal in it.

See more: bar-natan-vassiliev-invariants p.35
See more: bar-natan-vassiliev-invariants p.35
Convention: univalent vertices are listed in some order, all listings identified; a mark is a Boolean, `true` for `×` (parity of the symbols); cyclic order at `v`: `(v,0)`, `(v,1)`, `(v,2)`; in AS a loop at the vertex keeps its mark; IH is stated at slots `0`, enough by AS twice; `k` any commutative ring. -/
def MarkedSpace (k : Type*) [CommRing k] : Type _ :=
  (MarkedDiagram →₀ k) ⧸ Submodule.span k (MarkedSpace.relators k)
deriving AddCommGroup, Module k

namespace MarkedSpace

variable (k : Type*) [CommRing k]

/-- The class of a marked diagram in `B^m`. -/
def of (M : MarkedDiagram) : MarkedSpace k :=
  Submodule.mkQ _ (single M 1)

end MarkedSpace

end Jacobi

end

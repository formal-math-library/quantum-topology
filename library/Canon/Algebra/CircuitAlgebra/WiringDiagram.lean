/-
Directed wiring diagrams, the indexing objects of directed circuit algebras.
-/
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Defs

/-!
# Directed wiring diagrams

A directed wiring diagram is a compact oriented 1-manifold whose end points are matched with the
labelled boundary points of finitely many inputs and of one output. Up to homeomorphism it is a
bijection from the points where arcs start to the points where they end, with a number of circles.

## Main definition

* `DirectedCircuitAlgebra.WiringDiagram ins out`: the directed wiring diagrams with inputs of
  types `ins i` and output of type `out`.
-/

namespace DirectedCircuitAlgebra

/-- A directed wiring diagram with inputs of boundary types `ins i` and output of boundary type
`out`, a type `(p, q)` counting `p` incoming and `q` outgoing points. An arc starts at an incoming
point of the output or at an outgoing point of an input, and ends at an outgoing point of the
output or at an incoming point of an input. Thus `arc` is a bijection between these two sets of
points, `Sum.inl` standing for the output and `Sum.inr ⟨i, _⟩` for the input `i`, and `circles` is
the number of the oriented circles.

See more: standard textbooks
Convention: the boundary points of a type `(p, q)` are numbered by `Fin p` and `Fin q`; in the source's numbering the point `j` of `Fin p` is the label `j + 1` and that of `Fin q` the label `p + j + 1`. -/
structure WiringDiagram {ι : Type} [Fintype ι] (ins : ι → ℕ × ℕ) (out : ℕ × ℕ) : Type where
  /-- The arcs, from their starting points to their end points. -/
  arc : Fin out.1 ⊕ (Σ i, Fin (ins i).2) ≃ Fin out.2 ⊕ (Σ i, Fin (ins i).1)
  /-- The number of closed circles. -/
  circles : ℕ

end DirectedCircuitAlgebra

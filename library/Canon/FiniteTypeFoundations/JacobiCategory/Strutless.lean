/-
The space of Jacobi diagrams without struts.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Parts

/-!
# Jacobi diagrams without struts

A coloured diagram gives a series with one term. A strut is a component that is a single edge
between two legs; the series of diagrams without struts form the space `A^Y(C)`. It is graded by
the number of trivalent vertices: each leg sits on a vertex, so there are at most `3 i` of them
in degree `i`.

## Main definitions

* `JacobiSeries.ofDiagram k G col`: a coloured diagram as a series.
* `JacobiSeries.strutless k C`: the space `A^Y(C)`.
* `JacobiSeries.strutlessPart k C i`: its part of internal degree `i`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable (k : Type u) [CommRing k] {C : Type}

namespace JacobiSeries

/-- A coloured Jacobi diagram as an element of `A(C)`: the series whose only term is the diagram,
in its degree, half the number of all its vertices.

See more: chm-functorial-lmo-invariant p.15 -/
def ofDiagram {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C) :
    JacobiSeries k C :=
  GradedCompletion.ofHomogeneous (DiagramSpace.degreePart k C)
    ((Fintype.card V + Fintype.card L) / 2)
    ⟨DiagramSpace.of k G col, DiagramSpace.of_mem_degreePart G col
      (Nat.two_mul_div_two_of_even (DiagramSpace.even_card_vertices G)).symm⟩

variable (C)

/-- The space `A^Y(C)` of diagrams without struts: the series each of whose terms is a combination
of diagrams in which no edge joins two legs.

See more: chm-functorial-lmo-invariant p.15
Convention: the degree completion of the span of these diagrams; any commutative ring of coefficients. -/
def strutless : Submodule k (JacobiSeries k C) :=
  substantial k Set.univ

/-- The part `A^Y_i(C)` of internal degree `i` of the space of diagrams without struts: the series
made of diagrams with `i` trivalent vertices and no strut.

See more: chm-functorial-lmo-invariant p.15 ; chm-functorial-lmo-invariant p.41
Convention: a piece of the source's `A^Y(C)`, which is `strutless`, for its grading by the internal degree; a subspace of the series, as the image of `yPart` is; any commutative ring of coefficients. -/
def strutlessPart (i : ℕ) : Submodule k (JacobiSeries k C) :=
  LinearMap.range (yPart k C ∘ₗ iDegreePart k C i)

end JacobiSeries

end FiniteTypeFoundations

end

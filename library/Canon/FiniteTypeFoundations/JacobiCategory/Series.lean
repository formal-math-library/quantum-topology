import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.RingTheory.GradedCompletion

/-!
# Series of coloured diagrams

The completion for the degree of the algebra of diagrams with coloured legs is the algebra
`A(C)` of series of Cheptea, Habiro and Massuyeau.

## Main definitions

* `JacobiSeries k C`: the degree completion.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

/-- The algebra `A(C)` of series of Jacobi diagrams with legs coloured by `C`: the completion of
`DiagramSpace k C` for the degree, half the total number of vertices. An element is a formal sum
with one term in each degree, each term a finite combination of diagrams of that degree; the
product is the disjoint union, extended to the series, and the unit is the empty diagram.

See more: chm-functorial-lmo-invariant p.15
Convention: a series is recorded as the power series `∑ a_d T ^ d` over the uncompleted algebra, as in `GradedCompletion`; any commutative ring of coefficients and any type of colours. -/
abbrev JacobiSeries (k : Type u) [CommRing k] (C : Type) :
    Subalgebra k (PowerSeries (DiagramSpace k C)) :=
  GradedCompletion (DiagramSpace.degreePart k C)

end FiniteTypeFoundations

end

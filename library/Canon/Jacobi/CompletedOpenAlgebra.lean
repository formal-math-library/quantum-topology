import Canon.Jacobi.Algebra
import Canon.RingTheory.GradedCompletion

/-!
# The completed algebra of open Jacobi diagrams under disjoint union

The space `B` of open Jacobi diagrams is graded by the degree, half the number of vertices, and
is completed by it: an element of the completion is a formal series `a₀ + a₁ + a₂ + ⋯` with
`a_d` a combination of diagrams of degree `d`. The disjoint union of diagrams, extended
bilinearly and to the series, makes the completion a commutative algebra, written `B⊔`, whose
unit is the empty diagram.

## Main definitions

* `Jacobi.completedOpenAlgebra k`: the algebra `B⊔`.
-/

noncomputable section

namespace Jacobi

open TangleSpace

/-- **The algebra `B⊔` of open Jacobi diagrams with the disjoint-union product.** Its elements
are those of the space `B` of open Jacobi diagrams completed by the degree: the formal series
`a₀ + a₁ + a₂ + ⋯` whose term `a_d` is a combination of classes of open diagrams of degree `d`,
half the number of vertices, modulo AS and IHX. The product of two diagrams is their disjoint
union; it is extended bilinearly to the combinations and, term by term, to the series, so the
term of degree `d` of a product is the sum of the disjoint unions `a_i ⊔ b_j` with `i + j = d`.
The unit is the class of the empty diagram.

See more: ohtsuki-problems-invariants p.65
See more: ohtsuki-problems-invariants p.65

Convention: a series `a₀ + a₁ + ⋯` is recorded as the power series `∑ a_d T ^ d` in one variable over the algebra of open diagrams under disjoint union, and `B⊔` is the subalgebra of the series whose coefficient of `T ^ d` has degree `d`, with the product of power series; every component of a diagram has a leg, as in the source; the ground ring is any commutative ring in which 2 is invertible, the source's being the field of rational numbers. -/
def completedOpenAlgebra (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Subalgebra k (PowerSeries (OpenSpace k)) :=
  GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))

end Jacobi

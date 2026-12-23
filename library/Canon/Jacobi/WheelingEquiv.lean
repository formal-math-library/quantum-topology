import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.Wheeling.CompletedBijective

/-!
# The wheeling map as an automorphism of the completed space of open Jacobi diagrams

The space `B` of open Jacobi diagrams is graded by the degree, and a formal series of open
diagrams is an element of its degree completion. The wheeling map `∂_Ω`, the diagrammatic
differential operator of the wheels element, keeps the degree, so it acts on a series term by
term, and it is a linear bijection of the completion: the operator of the inverse of the wheels
element undoes it. This file records it as a linear automorphism of the completion of `B`.

## Main definitions

* `Jacobi.wheelingEquiv k`: the wheeling map `∂_Ω` as a linear automorphism of the degree
  completion of the space of open Jacobi diagrams over a field `k` of characteristic zero.
-/

noncomputable section

namespace Jacobi

/-- The wheeling map `∂_Ω : B → B` of the degree completion `B` of the space of open Jacobi
diagrams over a field `k` of characteristic zero, as a linear automorphism of `B`. On every term
of a series of open diagrams it is `Jacobi.wheelingMap` at the one colour of open diagrams: the
operator of the wheels element `Ω`, which is the exponential of the operator
`∑ b_{2n} ∂_{w_{2n}}` of the wheels with the modified Bernoulli numbers as coefficients, powers
being composites of operators. It keeps the degree, and its inverse is the operator of the
inverse `Ω⁻¹` of the wheels element.

See more: cdm-vassiliev-book p.327

Convention: a series of open diagrams is the family of its terms of each degree, an element of `GradedCompletion` of the parts of given degree; the operator keeps the degree, so it is applied to every term, and on a term of degree `d` only the terms of the wheels element of degree at most `2 d + 1` act. -/
def wheelingEquiv (k : Type*) [Field k] [CharZero k] :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)) ≃ₗ[k]
      GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  LinearEquiv.ofBijective
    (GradedCompletion.mapL (wheelingMap k () (Or.inl rfl))
      (fun _ _ hx => wheelingMap_mem_degreePart k () (Or.inl rfl) hx))
    (mapL_wheelingMap_bijective k)

end Jacobi

end

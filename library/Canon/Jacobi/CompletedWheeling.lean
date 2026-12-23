/-
The Wheeling map between the completed algebras of open and of closed Jacobi diagrams.
-/
import Canon.Jacobi.Wheeling
import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues

/-!
# The Wheeling map `Υ = χ ∘ ∂_Ω`

The algebra `B` of open Jacobi diagrams, with the disjoint union, and the algebra `A` of Jacobi
diagrams on an oriented circle, with the connected sum, are graded by the degree, and a formal
series of diagrams is an element of the degree completion.  The wheels element `Ω` acts on open
diagrams as a diagrammatic differential operator `∂_Ω`, and the symmetrization map `χ` places the
legs of an open diagram on the circle in all orders and takes the average.  Both keep the
degree, so they act on series term by term, and the Wheeling map is the operator followed by the
symmetrization.

## Main definitions

* `Jacobi.completedWheeling k`: the Wheeling map `Υ = χ ∘ ∂_Ω` from the completion of `B` to the
  completion of `A`.
-/

noncomputable section

namespace Jacobi

/-- The **Wheeling map** `Υ = χ ∘ ∂_Ω`, from the degree completion of the algebra `B` of open
Jacobi diagrams to the degree completion of the algebra `A` of Jacobi diagrams on an oriented
circle, over a field `k` of characteristic zero.  To every term of a series of open diagrams it
applies first the operator `∂_Ω` of the wheels element, `Jacobi.wheelingMap`, which glues the
legs of the terms of `Ω` to legs of a diagram in all possible ways, and then the symmetrization
map `χ`, `Jacobi.completedSymmetrization`, which averages over the orders in which the legs of a
diagram can be put on the circle. This is the map for the diagrams in which every connected
component has a leg; the Wheeling map of all open diagrams, in which a gluing may leave a
component without legs, is `Jacobi.FullOpenSpace.wheeling`.

See more: cdm-vassiliev-book p.327
See more: bar-natan-le-thurston-wheels p.5
Convention: the legs are put on an oriented circle, which the source identifies with the interval; every connected component of a diagram has a leg, as in the book of Chmutov, Duzhin and Mostovoy, so a gluing that leaves a component without legs is not counted; a series is mapped term by term. -/
def completedWheeling (k : Type*) [Field k] [CharZero k] :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) :=
  completedSymmetrization k ∘ₗ
    GradedCompletion.mapL (wheelingMap k () (Or.inl rfl))
      (fun _ _ hx => wheelingMap_mem_degreePart k () (Or.inl rfl) hx)

end Jacobi

end

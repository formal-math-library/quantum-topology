import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

/-!
# Von Neumann algebras as weakly closed `*`-algebras of operators

A von Neumann algebra on a complex Hilbert space `H` is a unital `*`-subalgebra of the bounded
operators on `H` that is closed in the weak operator topology.

## Main definition

* `StarSubalgebra.IsVonNeumannAlgebra M`: the predicate, for a `*`-subalgebra `M` of the bounded
  operators `H →L[ℂ] H`.

The bounded operators are the continuous linear maps `H →L[ℂ] H`, their adjoint is `star`, and a
`StarSubalgebra ℂ (H →L[ℂ] H)` is a set of operators that contains the identity and is stable
under sums, products, multiples by complex numbers and adjoints. The weak operator topology is
the one Mathlib puts on the type `H →WOT[ℂ] H`, a copy of the bounded operators, so the closedness
is asked there, after the identification `ContinuousLinearMapWOT.ofCLM`.

Mathlib's structure `VonNeumannAlgebra H` asks instead that the `*`-subalgebra be equal to its
double commutant. The tests show, by von Neumann's double commutant theorem, that the two agree.
-/

namespace StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A `*`-subalgebra `M` of the bounded operators on the complex Hilbert space `H` (a set of
operators that contains the identity and is stable under sums, products, complex multiples and
adjoints) is a *von Neumann algebra on `H`* when it is closed in the weak operator topology.

See more: muger-subfactors-categories-i p.51 -/
def IsVonNeumannAlgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)))

end StarSubalgebra

/-
The semisimple part of a Lie element acting on a finite-dimensional comodule.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Jordan.LieAlgebra
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.ComoduleAction

/-!
# Generalised eigenvectors of a Lie element in a comodule

The semisimple part of an element of the Lie algebra multiplies a generalised eigenvector of that
element by its eigenvalue.

## Main results

* `FDComod.lieAction_semisimplePart_apply`: this action.
-/

noncomputable section

open HopfAlgebra

universe u v

namespace FDComod

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The semisimple part of a Lie element acts on its generalised eigenvectors by the eigenvalue. -/
theorem lieAction_semisimplePart_apply (M : FDComod k H) (ξ : PointDerivation k H) {a : k}
    {v : M} (hv : v ∈ Module.End.maxGenEigenspace (lieAction M ξ) a) :
    lieAction M ξ.semisimplePart v = a • v := by
  rw [lieAction, RightComodule.lieAction_semisimplePart]
  exact Module.End.semisimplePart_apply _ _ hv

end FDComod

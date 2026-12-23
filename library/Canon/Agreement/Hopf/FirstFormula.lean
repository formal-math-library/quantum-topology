import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Invariants of a representation and the cyclic shift of a tensor power

* `RefAgreement.Hopf.invariants ρ`: the submodule of vectors on which a bialgebra acts through
  its counit.
* `RefAgreement.Hopf.cyclicShift R V m`: the operator of `V^{⊗m}` that moves the first tensor
  factor to the last place.

These are the two objects of the first formula for higher Frobenius–Schur indicators.
-/

open Coalgebra
open scoped TensorProduct

namespace RefAgreement.Hopf

section Invariants

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V]

/-- The space `V^H` of invariants of a representation `ρ` of a bialgebra: the vectors `x` with
`ρ h x = ε h • x` for every `h`. For a group algebra these are the vectors fixed by the group.

See more: ksz-higher-frobenius-schur-indicators p.12
Convention: any representation of any bialgebra over a commutative semiring; the source uses the notation for modules over a semisimple Hopf algebra over a field. -/
def invariants (ρ : A →ₐ[R] Module.End R V) : Submodule R V where
  carrier := {x | ∀ h : A, ρ h x = counit (R := R) h • x}
  add_mem' hx hy h := by rw [map_add, hx h, hy h, smul_add]
  zero_mem' h := by rw [map_zero, smul_zero]
  smul_mem' c x hx h := by rw [map_smul, hx h, smul_comm]

end Invariants

/-- The cyclic shift `α` of the tensor power: the linear map
`v₁ ⊗ v₂ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁`, which moves the first tensor factor to the last place.

See more: ksz-higher-frobenius-schur-indicators p.12
Convention: any module over a commutative semiring and every `m`; for `m = 0` it is the identity of the line `V^{⊗0}`. -/
noncomputable def cyclicShift (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]
    (m : ℕ) : (⨂[R]^m V) →ₗ[R] (⨂[R]^m V) :=
  (PiTensorProduct.reindex R (fun _ : Fin m => V) (finRotate m).symm).toLinearMap

end RefAgreement.Hopf

/-
Tensor powers of a representation of a bialgebra.
-/
import Canon.Hopf.Representation
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Tensor powers of a representation of a bialgebra

For a representation `ρ` of a bialgebra `A` on `V`, `Hopf.tensorPowerRep ρ n` is the action of `A`
on the tensor power `V^{⊗n}` through the iterated coproduct.
-/

open scoped TensorProduct

namespace Hopf

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V]

/-- The `n`-th tensor power of a representation `ρ` of a bialgebra: `a` acts on `V^{⊗n}` as the
image of the iterated coproduct of `a` under `ρ^{⊗n}`. It is defined by recursion: `V^{⊗0}` is the
ground ring with the action of the counit, and `V^{⊗(n+1)}` is `V^{⊗n} ⊗ V` with the tensor
product of the action on `V^{⊗n}` and `ρ`.

See more: standard textbooks
Convention: the iterated coproduct is `Δ^{(0)} = ε`, `Δ^{(n+1)} = (Δ^{(n)} ⊗ id) ∘ Δ`, which by coassociativity is any other bracketing; tensor factors are numbered from 0, from the left. -/
noncomputable def tensorPowerRep (ρ : A →ₐ[R] Module.End R V) :
    (n : ℕ) → A →ₐ[R] Module.End R (⨂[R]^n V)
  | 0 =>
    (LinearEquiv.conjAlgEquiv R (PiTensorProduct.isEmptyEquiv (Fin 0)).symm).toAlgHom.comp
      (trivialRep R A)
  | n + 1 =>
    (LinearEquiv.conjAlgEquiv R
        ((TensorProduct.congr (LinearEquiv.refl R _)
            (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm).trans
          TensorPower.mulEquiv)).toAlgHom.comp
      (tensorRep (tensorPowerRep ρ n) ρ)

end Hopf

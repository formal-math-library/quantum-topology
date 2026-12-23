/-
The iterated comultiplication of a coalgebra into its tensor powers, as a cited notion.
-/
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Iterated comultiplication

* `RefAgreement.iterComul R C n`: the map of a coalgebra `C` into its `n`-th tensor power: the
  counit for `n = 0`, and one comultiplication more at each step.
-/

open scoped TensorProduct

namespace RefAgreement

variable (R : Type*) [CommSemiring R] (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The *iterated comultiplication* `Δ_n : C → C^{⊗n}` of a coalgebra: `Δ_0` is the counit, read
in `C^{⊗0} = R`, and `Δ_{n+1}` is `(Δ_n ⊗ id) ∘ Δ`, with the last factor put in the last place.

See more: etingof-gelaki-exponent-finite-dimensional p.2
Convention: `n` counts the factors, so `Δ_1` is the identity; `Δ_0` is the counit, a default outside the source's range; any coalgebra over a commutative semiring is allowed. -/
noncomputable def iterComul : ∀ n : ℕ, C →ₗ[R] ⨂[R]^n C
  | 0 => (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 => C) (Fin 0)).symm.toLinearMap
      ∘ₗ Coalgebra.counit
  | n + 1 => (TensorPower.mulEquiv (R := R) (M := C) (n := n) (m := 1)).toLinearMap ∘ₗ
      TensorProduct.map (iterComul n)
        (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
      ∘ₗ Coalgebra.comul

end RefAgreement

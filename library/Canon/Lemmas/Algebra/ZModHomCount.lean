/-
The number of homomorphisms from a finitely generated abelian group to `ℤ/p`.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Homomorphisms from a finitely generated abelian group to `ℤ/p`

For a prime `p`, the homomorphisms from an abelian group `A` to `ℤ/p` are the linear forms on
the vector space `ℤ/p ⊗ A` over the field `ℤ/p`.  If `A` is finitely generated, this space has
finite dimension `d`, and there are `p ^ d` homomorphisms.

## Main statements

* `ZMod.natCard_addMonoidHom_eq_pow_finrank_tensorProduct`: the number of homomorphisms from a
  finitely generated abelian group `A` to `ℤ/p` is `p ^ dim (ℤ/p ⊗ A)`.
-/

open TensorProduct

/-- **Homomorphisms to `ℤ/p` and the tensor product with `ℤ/p`.**  For a prime `p` and a
finitely generated abelian group `A`, the number of homomorphisms from `A` to `ℤ/p` is `p` to
the power the dimension of `ℤ/p ⊗ A` over the field `ℤ/p`. -/
theorem ZMod.natCard_addMonoidHom_eq_pow_finrank_tensorProduct (p : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    Nat.card (A →+ ZMod p) = p ^ Module.finrank (ZMod p) (TensorProduct ℤ (ZMod p) A) := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 inferInstance
  let e₁ : (A →+ ZMod p) ≃ (A →ₗ[ℤ] ZMod p) := (addMonoidHomLequivInt ℤ).toEquiv
  let e₂ : (A →ₗ[ℤ] ZMod p) ≃ (ZMod p ⊗[ℤ] A →ₗ[ZMod p] ZMod p) :=
    (LinearMap.liftBaseChangeEquiv (R := ℤ) (M := A) (N := ZMod p) (ZMod p)).toEquiv
  rw [Nat.card_congr (e₁.trans e₂)]
  change Nat.card (Module.Dual (ZMod p) (ZMod p ⊗[ℤ] A)) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Subspace.dual_finrank_eq]

import Mathlib.Algebra.Algebra.Bilinear

/-!
# Commutative algebras, through the flip of the tensor square

An algebra `A` over a field is commutative when its multiplication map `μ : A ⊗ A → A` is unchanged
by the flip `τ : A ⊗ A → A ⊗ A`, `a ⊗ b ↦ b ⊗ a`. The tests show that this is commutativity of the
product of `A`, element by element.
-/

open scoped TensorProduct

namespace Algebra

/-- An algebra `A` over a field `F`, with multiplication map `μ : A ⊗ A → A` (`LinearMap.mul'`), is
commutative when `μ ∘ τ = μ`, where `τ : A ⊗ A → A ⊗ A` is the flip `a ⊗ b ↦ b ⊗ a`
(`TensorProduct.comm`). No assumption is made on the characteristic of `F`.

See more: kock-frobenius-algebras-2d-tqft-notes p.20
See more: cdm-vassiliev-book p.472 -/
def IsCommutative (F A : Type*) [Field F] [Ring A] [Algebra F A] : Prop :=
  LinearMap.mul' F A ∘ₗ (TensorProduct.comm F A A).toLinearMap = LinearMap.mul' F A

end Algebra

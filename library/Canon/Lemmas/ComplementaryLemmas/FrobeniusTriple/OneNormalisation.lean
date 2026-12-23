import Canon.Lemmas.Frobenius.Copairing
import Mathlib.RingTheory.OrzechProperty

/-!
# Each of the two snake relations implies the other

Let `b` be a bilinear form on a module `M` and `e = ∑ xᵢ ⊗ yᵢ` a tensor of `M ⊗ M`. If
`∑ b(a, xᵢ) • yᵢ = a` for all `a`, then `M` is finitely generated, and the forms `b(a, ·)` and
`b(·, a)` give maps whose composites are surjective endomorphisms of `M`. These are injective, and
so `∑ b(yᵢ, a) • xᵢ = a` as well. For a central element of an algebra `A ⊗ A`, one of the two
normalisations of a Frobenius algebra is enough.

## Main results

* `ComplementaryLemmas.FrobeniusTriple.snakeRelations_of_left`,
  `ComplementaryLemmas.FrobeniusTriple.snakeRelations_of_right`: one snake relation is enough.
* `ComplementaryLemmas.FrobeniusTriple.isFrobeniusTriple_of_left`,
  `ComplementaryLemmas.FrobeniusTriple.isFrobeniusTriple_of_right`: one normalisation is enough.
-/

open Frobenius
open scoped TensorProduct

namespace ComplementaryLemmas.FrobeniusTriple

section Module

variable {k M : Type*} [CommRing k] [AddCommMonoid M] [Module k M] {b : M →ₗ[k] M →ₗ[k] k}
  {e : M ⊗[k] M}

/-- For a functional `f` and `u = ∑ pₗ ⊗ qₗ`, the form `b` applied to `z` and `∑ f(qₗ) • pₗ` is `f`
applied to the left contraction of `u` at `z`. -/
theorem form_rid_lTensor (b : M →ₗ[k] M →ₗ[k] k) (f : M →ₗ[k] k) (u : M ⊗[k] M) (z : M) :
    b z (TensorProduct.rid k M (f.lTensor M u)) = f (leftContraction b u z) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_comm]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, leftContraction_add, LinearMap.add_apply]

/-- The left contraction of `u = ∑ pₗ ⊗ qₗ` is the endomorphism attached by `dualTensorHom` to
`∑ b(·, pₗ) ⊗ qₗ`. -/
theorem dualTensorHom_rTensor_flip (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) :
    dualTensorHom k M M (b.flip.rTensor M u) = leftContraction b u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [leftContraction_zero]
  | tmul p q => ext a; simp
  | add u₁ u₂ h₁ h₂ => simp [leftContraction_add, h₁, h₂]

/-- **One snake relation is enough**: if `∑ b(a, xᵢ) • yᵢ = a` for all `a`, then
`∑ b(yᵢ, a) • xᵢ = a` for all `a`. -/
theorem snakeRelations_of_left (he : leftContraction b e = LinearMap.id) : SnakeRelations b e := by
  have : Module.Finite k M := Module.Finite.of_one_mem_range_dualTensorHom
    ⟨_, (dualTensorHom_rTensor_flip b e).trans he⟩
  have hs : Function.Surjective b.flip := fun f =>
    ⟨TensorProduct.rid k M (f.lTensor M e), LinearMap.ext fun z => by
      rw [LinearMap.flip_apply, form_rid_lTensor, he, LinearMap.id_apply]⟩
  let θ : M →ₗ[k] M := (TensorProduct.lid k M).toLinearMap ∘ₗ LinearMap.applyₗ e ∘ₗ
    LinearMap.rTensorHom M ∘ₗ b.flip
  have hθ : Function.Surjective θ := fun a => by
    obtain ⟨y, hy⟩ := hs (b a)
    refine ⟨y, ?_⟩
    change TensorProduct.lid k M ((b.flip y).rTensor M e) = a
    rw [hy, ← leftContraction_apply, he, LinearMap.id_apply]
  have hi : Function.Injective b.flip := Function.Injective.of_comp (f := fun g =>
    TensorProduct.lid k M (LinearMap.rTensor M g e))
      (OrzechProperty.injective_of_surjective_endomorphism θ hθ)
  refine (snakeRelations_iff b e).2 ⟨LinearMap.ext fun a => hi (LinearMap.ext fun z => ?_), he⟩
  rw [LinearMap.flip_apply, rightContraction_apply, form_rid_lTensor, he]
  rfl

/-- The left contraction of the flip of `u` against the flip of `b` is the right contraction. -/
theorem leftContraction_flip_comm (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) :
    leftContraction b.flip (TensorProduct.comm k M M u) = rightContraction b u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [leftContraction_zero, rightContraction_zero]
  | tmul p q => ext a; simp
  | add u₁ u₂ h₁ h₂ => simp [leftContraction_add, rightContraction_add, h₁, h₂]

/-- **One snake relation is enough**: if `∑ b(yᵢ, a) • xᵢ = a` for all `a`, then
`∑ b(a, xᵢ) • yᵢ = a` for all `a`. -/
theorem snakeRelations_of_right (he : rightContraction b e = LinearMap.id) :
    SnakeRelations b e := by
  have h := ((snakeRelations_iff _ _).1
    (snakeRelations_of_left ((leftContraction_flip_comm b e).trans he))).1
  rw [← leftContraction_flip_comm, LinearMap.flip_flip, TensorProduct.comm_comm] at h
  exact (snakeRelations_iff b e).2 ⟨he, h⟩

end Module

section Algebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {ε : A →ₗ[k] k} {e : A ⊗[k] A}

/-- **One normalisation is enough**: a central element `e = ∑ xᵢ ⊗ yᵢ` with `∑ ε(xᵢ) • yᵢ = 1`
makes `(A, ε, e)` a Frobenius algebra. -/
theorem isFrobeniusTriple_of_left (hc : IsCentralElement e)
    (h : TensorProduct.lid k A (ε.rTensor A e) = 1) : IsFrobeniusTriple ε e := by
  refine isFrobeniusTriple_of_snakeRelations (snakeRelations_of_left (LinearMap.ext fun a => ?_))
  have := leftContraction_tmul_one_mul ε a e 1
  rw [hc a, leftContraction_mul_one_tmul, leftContraction_one, h, one_mul] at this
  exact this.symm

/-- **One normalisation is enough**: a central element `e = ∑ xᵢ ⊗ yᵢ` with `∑ ε(yᵢ) • xᵢ = 1`
makes `(A, ε, e)` a Frobenius algebra. -/
theorem isFrobeniusTriple_of_right (hc : IsCentralElement e)
    (h : TensorProduct.rid k A (ε.lTensor A e) = 1) : IsFrobeniusTriple ε e := by
  refine isFrobeniusTriple_of_snakeRelations (snakeRelations_of_right (LinearMap.ext fun a => ?_))
  have := rightContraction_mul_one_tmul ε a e 1
  rw [← hc a, rightContraction_tmul_one_mul, rightContraction_one, h, mul_one] at this
  exact this.symm

end Algebra

end ComplementaryLemmas.FrobeniusTriple

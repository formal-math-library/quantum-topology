/-
Exact pairings of modules: finite generation and the dual module.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Exact pairings in the category of modules

Let `A` and `B` be modules over a commutative ring `k` with an exact pairing in the monoidal
category of `k`-modules: a coevaluation `k → A ⊗ B` and an evaluation `B ⊗ A → k` satisfying the
two snake identities.  Then `A` is finitely generated, and the evaluation identifies `B` with
the dual module of `A`.

## Main results

* `ModuleCat.finite_of_exactPairing`: a module with a right dual is finitely generated.
* `ModuleCat.exactPairingDualEquiv`: the linear equivalence `B ≃ₗ[k] Module.Dual k A` which
  sends `b` to `a ↦ ev (b ⊗ a)`.
* `ModuleCat.finrank_eq_of_exactPairing`: over a field, both modules of an exact pairing have
  the same dimension.
* `ModuleCat.evaluation_braiding_coevaluation_apply`: over a field, the coevaluation followed by
  the exchange of the two factors and the evaluation is multiplication by the dimension.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace ModuleCat

variable {k : Type u} [CommRing k] (A B : ModuleCat.{u} k) [ExactPairing A B]

/-- The first snake identity of an exact pairing of modules, as an identity of linear maps. -/
theorem lTensor_evaluation_comp_rTensor_coevaluation :
    (ε_ A B).hom.lTensor A ∘ₗ (TensorProduct.assoc k A B A).toLinearMap ∘ₗ
        (η_ A B).hom.rTensor A =
      (TensorProduct.rid k A).symm.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap :=
  congrArg ModuleCat.Hom.hom (ExactPairing.evaluation_coevaluation' (X := A) (Y := B))

/-- The second snake identity of an exact pairing of modules, as an identity of linear maps. -/
theorem rTensor_evaluation_comp_lTensor_coevaluation :
    (ε_ A B).hom.rTensor B ∘ₗ (TensorProduct.assoc k B A B).symm.toLinearMap ∘ₗ
        (η_ A B).hom.lTensor B =
      (TensorProduct.lid k B).symm.toLinearMap ∘ₗ (TensorProduct.rid k B).toLinearMap :=
  congrArg ModuleCat.Hom.hom (ExactPairing.coevaluation_evaluation' (X := A) (Y := B))

/-- The first snake identity on elements: contracting the coevaluation with `a` on the right
gives `a` back. -/
theorem rid_lTensor_evaluation_assoc_coevaluation (a : A) :
    TensorProduct.rid k A ((ε_ A B).hom.lTensor A
      (TensorProduct.assoc k A B A ((η_ A B).hom (1 : k) ⊗ₜ[k] a))) = a := by
  have h := congrArg (TensorProduct.rid k A) (LinearMap.congr_fun
    (lTensor_evaluation_comp_rTensor_coevaluation A B) ((1 : k) ⊗ₜ[k] a))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, one_smul, LinearEquiv.apply_symm_apply] using h

/-- The second snake identity on elements: contracting the coevaluation with `b` on the left
gives `b` back. -/
theorem lid_rTensor_evaluation_assoc_coevaluation (b : B) :
    TensorProduct.lid k B ((ε_ A B).hom.rTensor B
      ((TensorProduct.assoc k B A B).symm (b ⊗ₜ[k] (η_ A B).hom (1 : k)))) = b := by
  have h := congrArg (TensorProduct.lid k B) (LinearMap.congr_fun
    (rTensor_evaluation_comp_lTensor_coevaluation A B) (b ⊗ₜ[k] (1 : k)))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, one_smul, LinearEquiv.apply_symm_apply] using h

/-- If the coevaluation sends `1` to `∑ aᵢ ⊗ bᵢ`, then `a = ∑ ev (bᵢ ⊗ a) • aᵢ` for every
element `a` of `A`. -/
theorem sum_evaluation_smul_eq (S : Finset (A × B))
    (hS : (η_ A B).hom (1 : k) = ∑ i ∈ S, i.1 ⊗ₜ[k] i.2) (a : A) :
    ∑ i ∈ S, (ε_ A B).hom (i.2 ⊗ₜ[k] a) • i.1 = a := by
  have h := rid_lTensor_evaluation_assoc_coevaluation A B a
  rw [hS] at h
  simpa only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul] using h

include B in
/-- A module with a right dual in the monoidal category of modules is finitely generated. -/
theorem finite_of_exactPairing : Module.Finite k A := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset ((η_ A B).hom (1 : k))
  refine ⟨⟨S.image Prod.fst, eq_top_iff.2 fun a _ => ?_⟩⟩
  rw [← sum_evaluation_smul_eq A B S hS a]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)

/-- The right dual of a module `A` in the monoidal category of modules is the dual module of
`A`: the element `b` corresponds to the linear form `a ↦ ev (b ⊗ a)`.  The inverse contracts a
linear form with the first factor of the coevaluation. -/
def exactPairingDualEquiv : B ≃ₗ[k] Module.Dual k A where
  toLinearMap := TensorProduct.curry (ε_ A B).hom
  invFun φ := TensorProduct.lid k B (LinearMap.rTensor B φ ((η_ A B).hom (1 : k)))
  left_inv b := by
    have key : ∀ x : A ⊗[k] B, LinearMap.rTensor B (TensorProduct.curry (ε_ A B).hom b) x =
        (ε_ A B).hom.rTensor B ((TensorProduct.assoc k B A B).symm (b ⊗ₜ[k] x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b' => simp
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    change TensorProduct.lid k B (LinearMap.rTensor B (TensorProduct.curry (ε_ A B).hom b)
      ((η_ A B).hom (1 : k))) = b
    rw [key]
    exact lid_rTensor_evaluation_assoc_coevaluation A B b
  right_inv φ := by
    have key : ∀ (a : A) (x : A ⊗[k] B),
        (ε_ A B).hom (TensorProduct.lid k B (LinearMap.rTensor B φ x) ⊗ₜ[k] a) =
          φ (TensorProduct.rid k A ((ε_ A B).hom.lTensor A
            (TensorProduct.assoc k A B A (x ⊗ₜ[k] a)))) := by
      intro a x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a' b' =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.assoc_tmul,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← TensorProduct.smul_tmul', map_smul,
          smul_eq_mul, mul_comm]
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    refine LinearMap.ext fun a => ?_
    change (ε_ A B).hom (TensorProduct.lid k B (LinearMap.rTensor B φ ((η_ A B).hom (1 : k)))
      ⊗ₜ[k] a) = φ a
    rw [key, rid_lTensor_evaluation_assoc_coevaluation]

@[simp]
theorem exactPairingDualEquiv_apply (b : B) (a : A) :
    exactPairingDualEquiv A B b a = (ε_ A B).hom (b ⊗ₜ[k] a) :=
  rfl

/-- Over a field, the two vector spaces of an exact pairing have the same dimension. -/
theorem finrank_eq_of_exactPairing {k : Type u} [Field k] (A B : ModuleCat.{u} k)
    [ExactPairing A B] : Module.finrank k B = Module.finrank k A := by
  have := finite_of_exactPairing A B
  rw [(exactPairingDualEquiv A B).finrank_eq, Subspace.dual_finrank_eq]

/-- Over a field, contracting the coevaluation of an exact pairing of vector spaces with its
evaluation, after exchanging the two factors, gives the dimension: the trace of the identity. -/
theorem evaluation_braiding_coevaluation_apply {k : Type u} [Field k] (A B : ModuleCat.{u} k)
    [ExactPairing A B] :
    (ε_ A B).hom ((β_ A B).hom.hom ((η_ A B).hom (1 : k))) = (Module.finrank k A : k) := by
  classical
  have := finite_of_exactPairing A B
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset ((η_ A B).hom (1 : k))
  have hid : (LinearMap.id : A →ₗ[k] A) =
      dualTensorHom k A A (∑ i ∈ S, exactPairingDualEquiv A B i.2 ⊗ₜ[k] i.1) := by
    refine LinearMap.ext fun a => ?_
    rw [map_sum, LinearMap.sum_apply]
    simp only [dualTensorHom_apply, exactPairingDualEquiv_apply, LinearMap.id_apply]
    exact (sum_evaluation_smul_eq A B S hS a).symm
  have htr : LinearMap.trace k A LinearMap.id = ∑ i ∈ S, (ε_ A B).hom (i.2 ⊗ₜ[k] i.1) := by
    rw [hid, LinearMap.trace_eq_contract_apply, map_sum]
    simp only [contractLeft_apply, exactPairingDualEquiv_apply]
  rw [hS, map_sum, map_sum, ← LinearMap.trace_id k A, htr]
  exact Finset.sum_congr rfl fun i _ => rfl

end ModuleCat

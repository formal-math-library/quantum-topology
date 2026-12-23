/-
The unit is a retract of the tensor product of a representation and its dual.
-/
import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.IsTensor
import Canon.Lemmas.TensorCat.SimpleDual
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Trace

/-!
# The unit as a retract of the tensor product with the dual

For a finite-dimensional comodule `V` over a commutative Hopf algebra, that is a representation of
an affine group, the trace of the identity of `V` is its dimension.  So the trivial representation
is a direct summand of the tensor product of `V` with its dual if the dimension is not zero in the
field.

## Main results

* `FDComod.coevaluation_flip_evaluation`: the trace of the identity.
* `FDComod.nonempty_retract_unit`: the trivial representation is a summand.
* `FDComod.simple_of_exactPairing`: the dual of an irreducible representation is irreducible.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [HopfAlgebra k A] (V V' : FDComod k A)
  [ExactPairing V V']

/-- The coevaluation, the exchange of the factors and the evaluation compose to the dimension. -/
theorem coevaluation_flip_evaluation :
    η_ V V' ≫ flip V V' ≫ ε_ V V' = (Module.finrank k V : k) • 𝟙 (𝟙_ (FDComod k A)) := by
  let t : V ⊗[k] V' := Hom.toLinearMap (η_ V V') (1 : k)
  let e : V' ⊗[k] V →ₗ[k] k := Hom.toLinearMap (ε_ V V')
  -- the endomorphism of `V` of a tensor
  let L : V ⊗[k] V' →ₗ[k] V →ₗ[k] V :=
    lift (LinearMap.mk₂ k (fun v w => (e ∘ₗ TensorProduct.mk k V' V w).smulRight v)
      (fun v v' w => by ext x; simp) (fun c v w => by ext x; simp [smul_comm c])
      (fun v w w' => by ext x; simp [add_smul]) (fun c v w => by ext x; simp [mul_smul]))
  have hL (s : V ⊗[k] V') : LinearMap.trace k V (L s) = e (TensorProduct.comm k V V' s) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [L, LinearMap.trace_smulRight]
    | add a b ha hb => simp [ha, hb]
  have hx (s : V ⊗[k] V') (x : V) : L s x =
      TensorProduct.rid k V (e.lTensor V (TensorProduct.assoc k V V' V (s ⊗ₜ x))) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [L]
    | add a b ha hb => simp [ha, hb, TensorProduct.add_tmul]
  have h₁ : L t = LinearMap.id := by
    ext x
    have h : e.lTensor V (TensorProduct.assoc k V V' V (t ⊗ₜ x)) =
        (TensorProduct.rid k V).symm (TensorProduct.lid k V ((1 : k) ⊗ₜ x)) :=
      LinearMap.congr_fun (congrArg Hom.toLinearMap
        (ExactPairing.evaluation_coevaluation V V')) ((1 : k) ⊗ₜ[k] x)
    rw [hx, h]
    simp
  have h₂ : e (TensorProduct.comm k V V' t) = Module.finrank k V := by
    rw [← hL, h₁, LinearMap.trace_id]
  refine hom_ext (LinearMap.ext_ring ?_)
  change e (TensorProduct.comm k V V' t) = (Module.finrank k V : k) • (1 : k)
  rw [h₂, smul_eq_mul, mul_one]

/-- **The trivial representation is a summand** of the tensor product of a representation and its
dual if the dimension is not zero in the field. -/
theorem nonempty_retract_unit (hV : (Module.finrank k V : k) ≠ 0) :
    Nonempty (Retract (𝟙_ (FDComod k A)) (V ⊗ V')) :=
  ⟨⟨η_ V V', (Module.finrank k V : k)⁻¹ • flip V V' ≫ ε_ V V', by
    rw [Linear.comp_smul, coevaluation_flip_evaluation, smul_smul, inv_mul_cancel₀ hV, one_smul]⟩⟩

/-- The dual of an irreducible representation is irreducible. -/
theorem simple_of_exactPairing [Simple V] : Simple V' := by
  have h (W : FDComod k A) : ∃ W', Nonempty (ExactPairing W W') :=
    let ⟨h⟩ := nonempty_hasRightDual W
    ⟨h.rightDual, ⟨h.exact⟩⟩
  refine TensorCat.simple_of_exactPairing V V' h fun W => ?_
  obtain ⟨W', ⟨_⟩⟩ := h W
  exact ⟨W', ⟨BraidedCategory.exactPairing_swap W W'⟩⟩

end FDComod

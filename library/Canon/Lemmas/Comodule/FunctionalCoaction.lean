import Canon.Lemmas.Comodule.FunctionalAction

/-!
# The coaction on the values of a linear functional

A linear functional `φ` on a coalgebra `A` acts on a comodule `M` by `v ↦ ∑ φ(v₁) v₀`. The coaction
of `φ v` is `∑ v₀ ⊗ v₁ φ(v₂)`, and applying `φ` to the first factor of the coaction of `v` gives
`∑ v₀ ⊗ φ(v₁) v₂`.

## Main results

* `FDComod.coact_comp_act`: the coaction after the action.
* `FDComod.rTensor_act_comp_coact`: the action after the coaction.
-/

open scoped TensorProduct

namespace FDComod

universe u v

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The coaction of `act φ M m` is obtained from the coaction of `m` by applying
`a ↦ ∑ a₁ φ(a₂)` to the second factor. -/
theorem coact_comp_act (φ : A →ₗ[k] k) (M : FDComod k A) :
    M.coact ∘ₗ act φ M =
      ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A ∘ₗ Coalgebra.comul).lTensor M ∘ₗ
        M.coact := by
  have h1 : M.coact ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ φ.lTensor M =
      ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor M ∘ₗ
        (TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A := by
    apply TensorProduct.ext'
    intro m a
    have key : ∀ t : M ⊗[k] A, ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor M
        (TensorProduct.assoc k M A A (t ⊗ₜ[k] a)) = φ a • t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m' a' =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.tmul_smul]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
    rw [key]
  calc M.coact ∘ₗ act φ M
      = (M.coact ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ φ.lTensor M) ∘ₗ M.coact := rfl
    _ = ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor M ∘ₗ
          ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
        rw [h1]
        rfl
    _ = _ := by
        rw [M.coassoc, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
        rfl

/-- Acting by `φ` on the first factor of the coaction of `m` is applying `a ↦ ∑ φ(a₁) a₂` to
its second factor. -/
theorem rTensor_act_comp_coact (φ : A →ₗ[k] k) (M : FDComod k A) :
    (act φ M).rTensor A ∘ₗ M.coact =
      ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ Coalgebra.comul).lTensor M ∘ₗ
        M.coact := by
  have h2 : (act φ M).rTensor A =
      ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A).lTensor M ∘ₗ
        (TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A := by
    apply TensorProduct.ext'
    intro m a
    have key : ∀ t : M ⊗[k] A, ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A).lTensor M
        (TensorProduct.assoc k M A A (t ⊗ₜ[k] a)) =
        TensorProduct.rid k M (φ.lTensor M t) ⊗ₜ[k] a := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m' a' =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          TensorProduct.rid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
    rw [key, act_apply]
  calc (act φ M).rTensor A ∘ₗ M.coact
      = ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A).lTensor M ∘ₗ
          ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
        rw [h2]
        rfl
    _ = _ := by
        rw [M.coassoc, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
        rfl

end FDComod

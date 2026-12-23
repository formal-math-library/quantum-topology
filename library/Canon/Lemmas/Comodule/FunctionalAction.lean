/-
The action of linear functionals on the coalgebra on its comodules.
-/
import Canon.Comodule.Basic

/-!
# Linear functionals acting on comodules

A linear functional `φ` on a coalgebra `A` acts on every right comodule `M` by
`m ↦ (id ⊗ φ) (coact m)`. This action is natural in `M` (`FDComod.act_comm`), the counit acts
as the identity (`act_counit`), composition corresponds to the convolution of functionals
(`act_comp_act`), and a functional with `(id ⊗ φ) ∘ comul = (φ ⊗ id) ∘ comul` acts by
comodule maps (`act_mem_homSubmodule`).
-/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The action of a linear functional `φ` on `A` on a comodule `M`: the coaction followed by
`φ` on the second factor. -/
def act (φ : A →ₗ[k] k) (M : FDComod k A) : M →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ φ.lTensor M ∘ₗ M.coact

theorem act_apply (φ : A →ₗ[k] k) (M : FDComod k A) (m : M) :
    act φ M m = TensorProduct.rid k M (φ.lTensor M (M.coact m)) := rfl

theorem act_counit (M : FDComod k A) : act Coalgebra.counit M = LinearMap.id := by
  ext m
  rw [act_apply, counit_apply, TensorProduct.rid_tmul, one_smul, LinearMap.id_apply]

theorem act_add (φ ψ : A →ₗ[k] k) (M : FDComod k A) : act (φ + ψ) M = act φ M + act ψ M := by
  rw [act, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  rfl

theorem act_zero (M : FDComod k A) : act (0 : A →ₗ[k] k) M = 0 := by
  rw [act, LinearMap.lTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero]

theorem act_sum {ι : Type*} (s : Finset ι) (φ : ι → A →ₗ[k] k) (M : FDComod k A) :
    act (∑ i ∈ s, φ i) M = ∑ i ∈ s, act (φ i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, act_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add, ih]

/-- The action of a functional commutes with comodule maps. -/
theorem act_comm (φ : A →ₗ[k] k) {M N : FDComod k A} (f : M ⟶ N) :
    Hom.toLinearMap f ∘ₗ act φ M = act φ N ∘ₗ Hom.toLinearMap f := by
  have h1 : Hom.toLinearMap f ∘ₗ (TensorProduct.rid k M).toLinearMap =
      (TensorProduct.rid k N).toLinearMap ∘ₗ (Hom.toLinearMap f).rTensor k := by
    apply TensorProduct.ext'
    intro m c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      LinearMap.rTensor_tmul, map_smul]
  calc Hom.toLinearMap f ∘ₗ act φ M
      = (Hom.toLinearMap f ∘ₗ (TensorProduct.rid k M).toLinearMap) ∘ₗ φ.lTensor M ∘ₗ M.coact :=
        rfl
    _ = (TensorProduct.rid k N).toLinearMap ∘ₗ
          ((Hom.toLinearMap f).rTensor k ∘ₗ φ.lTensor M) ∘ₗ M.coact := by
        rw [h1]
        rfl
    _ = (TensorProduct.rid k N).toLinearMap ∘ₗ φ.lTensor N ∘ₗ
          ((Hom.toLinearMap f).rTensor A ∘ₗ M.coact) := by
        rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
        rfl
    _ = act φ N ∘ₗ Hom.toLinearMap f := by
        rw [← Hom.comm f]
        rfl

/-- Acting by `ψ` and then by `φ` is acting by the convolution `a ↦ ∑ φ a₁ * ψ a₂`. -/
theorem act_comp_act (φ ψ : A →ₗ[k] k) (M : FDComod k A) :
    act φ M ∘ₗ act ψ M =
      act (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) M := by
  have h1 : act φ M ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ ψ.lTensor M =
      (TensorProduct.rid k M).toLinearMap ∘ₗ (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor M ∘ₗ
        (TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A := by
    apply TensorProduct.ext'
    intro m a
    have key : ∀ t : M ⊗[k] A, TensorProduct.rid k M
        ((LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor M
          (TensorProduct.assoc k M A A (t ⊗ₜ[k] a))) =
        ψ a • TensorProduct.rid k M (φ.lTensor M t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m' a' =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul, smul_smul]
        rw [mul_comm]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
    rw [key, act_apply]
  calc act φ M ∘ₗ act ψ M
      = (act φ M ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ ψ.lTensor M) ∘ₗ M.coact := rfl
    _ = (TensorProduct.rid k M).toLinearMap ∘ₗ
          (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor M ∘ₗ
            ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
        rw [h1]
        rfl
    _ = act (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) M := by
        have h2 : LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul =
            (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ) ∘ₗ Coalgebra.comul (R := k) (A := A) :=
          rfl
        rw [M.coassoc, act, h2]
        conv_rhs => rw [LinearMap.lTensor_comp]
        rfl

/-- A functional `φ` with `∑ a₁ * φ a₂ = ∑ φ a₁ * a₂` for all `a` acts on every comodule by a
comodule map. -/
theorem act_mem_homSubmodule (φ : A →ₗ[k] k)
    (hφ : (TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A ∘ₗ Coalgebra.comul =
      (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ Coalgebra.comul)
    (M : FDComod k A) : act φ M ∈ homSubmodule M M := by
  rw [mem_homSubmodule]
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
  calc M.coact ∘ₗ act φ M
      = (M.coact ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ φ.lTensor M) ∘ₗ M.coact := rfl
    _ = ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor M ∘ₗ
          ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
        rw [h1]
        rfl
    _ = ((TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A).lTensor M ∘ₗ
          ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
        rw [M.coassoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
          ← LinearMap.lTensor_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, hφ]
    _ = (act φ M).rTensor A ∘ₗ M.coact := by
        rw [h2]
        rfl

end FDComod

/-
Representations trivial on a normal factor are determined by the other factor.
-/
import Canon.Comodule.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Representations trivial on a factor

Let `φ₁ : A → C₁` and `φ₂ : A → C₂` be maps of bialgebras with `(φ₁ ⊗ φ₂) ∘ comul` injective:
multiplication from the product of two subgroups is dominant. A representation trivial on the
second subgroup is then determined by its restriction to the first.

## Main results

* `FDComod.map_comp_comul_coact`: the coaction read on the product.
* `FDComod.mem_homSubmodule_of_restrict`: a map equivariant for the first subgroup is equivariant.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra

universe u v

namespace FDComod

variable {k : Type u} [Field k] {A C₁ C₂ : Type v} [CommRing A] [Bialgebra k A] [CommRing C₁]
  [Bialgebra k C₁] [CommRing C₂] [Bialgebra k C₂] (φ₁ : A →ₐc[k] C₁) (φ₂ : A →ₐc[k] C₂)

/-- On a representation trivial on the second subgroup, the coaction read on the product of the
two subgroups comes from the first. -/
theorem map_comp_comul_coact (M : FDComod k A)
    (hM : ∀ m, φ₂.toCoalgHom.toLinearMap.lTensor M (M.coact m) = m ⊗ₜ[k] 1) (m : M) :
    (TensorProduct.map φ₁.toCoalgHom.toLinearMap φ₂.toCoalgHom.toLinearMap ∘ₗ
        comul (R := k) (A := A)).lTensor M (M.coact m) =
      ((TensorProduct.mk k C₁ C₂).flip 1).lTensor M
        (φ₁.toCoalgHom.toLinearMap.lTensor M (M.coact m)) := by
  rw [LinearMap.lTensor_comp_apply, ← coassoc_apply]
  have key : ∀ z : M ⊗[k] A,
      (TensorProduct.map φ₁.toCoalgHom.toLinearMap φ₂.toCoalgHom.toLinearMap).lTensor M
          (TensorProduct.assoc k M A A (M.coact.rTensor A z)) =
        TensorProduct.assoc k M C₁ C₂
          ((φ₁.toCoalgHom.toLinearMap.lTensor M ∘ₗ M.coact).rTensor C₂
            (φ₂.toCoalgHom.toLinearMap.lTensor M z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply]
      induction M.coact x using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
      | tmul y b => simp
  rw [key, hM, LinearMap.rTensor_tmul, LinearMap.comp_apply]
  induction φ₁.toCoalgHom.toLinearMap.lTensor M (M.coact m) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | tmul x y => simp

variable {φ₁ φ₂}

/-- A linear map of representations trivial on the second subgroup that commutes with the first
subgroup commutes with the whole group. -/
theorem mem_homSubmodule_of_restrict
    (hinj : Function.Injective (TensorProduct.map φ₁.toCoalgHom.toLinearMap
      φ₂.toCoalgHom.toLinearMap ∘ₗ comul (R := k) (A := A)))
    {M N : FDComod k A}
    (hM : ∀ m, φ₂.toCoalgHom.toLinearMap.lTensor M (M.coact m) = m ⊗ₜ[k] 1)
    (hN : ∀ n, φ₂.toCoalgHom.toLinearMap.lTensor N (N.coact n) = n ⊗ₜ[k] 1)
    {f : M →ₗ[k] N}
    (hf : ∀ m, φ₁.toCoalgHom.toLinearMap.lTensor N (N.coact (f m)) =
      f.rTensor C₁ (φ₁.toCoalgHom.toLinearMap.lTensor M (M.coact m))) :
    f ∈ homSubmodule M N := by
  refine LinearMap.ext fun m ↦ Module.Flat.lTensor_preserves_injective_linearMap (M := N) _ hinj ?_
  simp only [LinearMap.comp_apply]
  rw [map_comp_comul_coact φ₁ φ₂ N hN, hf]
  have hswap : ∀ z : M ⊗[k] A,
      (TensorProduct.map φ₁.toCoalgHom.toLinearMap φ₂.toCoalgHom.toLinearMap ∘ₗ
          comul (R := k) (A := A)).lTensor N (f.rTensor A z) =
        f.rTensor (C₁ ⊗[k] C₂) ((TensorProduct.map φ₁.toCoalgHom.toLinearMap
          φ₂.toCoalgHom.toLinearMap ∘ₗ comul (R := k) (A := A)).lTensor M z) := fun z ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  rw [hswap, map_comp_comul_coact φ₁ φ₂ M hM]
  generalize φ₁.toCoalgHom.toLinearMap.lTensor M (M.coact m) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

end FDComod

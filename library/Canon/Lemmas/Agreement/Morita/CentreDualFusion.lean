/-
The Drinfeld centre and the dual category of a fusion category are fusion categories.
-/
import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.GroupTheoretical.ModuleEndFusion

/-!
# Fusion of the centre and of the dual category

* `RefAgreement.isAbelian_of_isLocallyFinite`: the five properties that make a preadditive
  category abelian, read off from local finiteness.
* `RefAgreement.isFusion_moduleEnd`: the dual category of an indecomposable finite semisimple
  module category over a fusion category is a fusion category.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace RefAgreement

/-- A locally finite category has finite products, kernels and cokernels, and each of its
monomorphisms is a kernel and each of its epimorphisms a cokernel. -/
theorem isAbelian_of_isLocallyFinite (k : Type w) [Field k] (D : Type u) [Category.{v} D]
    [Preadditive D] [Linear k D] [IsLocallyFinite k D] :
    HasFiniteProducts D ∧ HasKernels D ∧ HasCokernels D ∧ IsNormalMonoCategory D ∧
      IsNormalEpiCategory D := by
  let _ : Abelian D := IsLocallyFinite.toAbelian k D
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M] [IsSemisimple M]

omit [MonoidalLinear k C] in
/-- The dual category of an indecomposable finite semisimple module category over a fusion
category over an algebraically closed field of characteristic zero is a fusion category. -/
theorem isFusion_moduleEnd (hM : IsIndecomposableModuleCategory C M) :
    IsFusion k (ModuleEnd k C M) :=
  haveI := FullCentre.isFusion_moduleEnd_mop k C M hM
  GroupTheoretical.isFusion_moduleEnd_of_mop

end RefAgreement

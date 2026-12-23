/-
The dual category of a fusion category with respect to an indecomposable module category.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.DualTensorCategory
import Canon.TensorCat.ModuleCategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The dual category is fusion

* `RefAgreement.dualIsFusion`: the six defining properties of a fusion category for the dual
  category `C*_M` of a fusion category `C` with respect to an indecomposable semisimple module
  category `M`.
-/

universe w v₁ u₁ v₂ u₂

namespace RefAgreement

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- **The dual of a fusion category is fusion.** Let `C` be a fusion category over an
algebraically closed field `k` of characteristic zero and `M` a finite semisimple `k`-linear
abelian category with a bilinear action of `C`, nonzero and indecomposable as a module category
(`CategoryTheory.MonoidalCategory.IsIndecomposableModuleCategory` contains both). The dual
category `C*_M` of module endofunctors, with composition as tensor product, is abelian for
objectwise addition, semisimple and rigid, has finitely many simple objects up to isomorphism and
finite-dimensional spaces of morphisms, and its unit object is simple. Its objects are all the
`k`-linear module endofunctors, every linear endofunctor of `M` being right exact: this is the
first clause.

Catalogue: qt-thm-w-ref-add-dualisfusion -/
theorem dualIsFusion (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
    [IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]
    (hM : IsIndecomposableModuleCategory C M) :
    (∀ F : M ⥤ M, F.Additive → F.Linear k → PreservesFiniteColimits F) ∧
      (∃ a : Abelian (dualTensorCat k C M),
          a.toPreadditive = (inferInstance : Preadditive (dualTensorCat k C M))) ∧
      IsSemisimple (dualTensorCat k C M) ∧
      (∀ F : dualTensorCat k C M, Nonempty (HasLeftDual F) ∧ Nonempty (HasRightDual F)) ∧
      (∃ (n : ℕ) (S : Fin n → dualTensorCat k C M), (∀ i, Simple (S i)) ∧
        ∀ F : dualTensorCat k C M, Simple F → ∃ i, Nonempty (F ≅ S i)) ∧
      (∀ F G : dualTensorCat k C M, Module.Finite k (F ⟶ G)) ∧
      Simple (𝟙_ (dualTensorCat k C M)) :=
  sorry

end RefAgreement

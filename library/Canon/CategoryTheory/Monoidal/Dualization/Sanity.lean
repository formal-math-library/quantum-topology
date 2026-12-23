import Canon.CategoryTheory.Monoidal.Dualization
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Tests for dualization in a symmetric monoidal category

* The dual of an object is a right dual of it, the double dual is the object again and the dual of
  the unit is the unit.  In a rigid category it is Mathlib's dual.
* The comparison of the dual of a tensor product with the tensor product of the duals, and that of
  the double dual with the object, are the ones given by the evaluations.
* Finite-dimensional vector spaces are dualizable, with the linear forms as dual.
-/

namespace CategoryTheory.MonoidalCategory.DualizationSanity

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Opposite

section General

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The dual of `X` is a right dual of `X`. -/
theorem dualization_exactPairing (X : (dualizableObjects C).FullSubcategory) :
    Nonempty (ExactPairing X.obj ((dualization C).obj (op X)).obj) := by
  let i := X.property.some
  exact ⟨HasRightDual.exact⟩

/-- The double dual of `X` is `X`. -/
theorem dualization_dualization (X : (dualizableObjects C).FullSubcategory) :
    Nonempty (((dualization C).obj (op ((dualization C).obj (op X)))).obj ≅ X.obj) := by
  let i := X.property.some
  let j := ((dualization C).obj (op X)).property.some
  exact ⟨rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap X.obj X.objᘁ)⟩

/-- The dual of the unit is the unit. -/
theorem dualization_unit :
    Nonempty (((dualization C).obj (op ⟨𝟙_ C, ⟨inferInstance⟩⟩)).obj ≅ 𝟙_ C) := by
  dsimp [dualization]
  exact ⟨rightDualIso inferInstance (inferInstance : ExactPairing (𝟙_ C) (𝟙_ C))⟩

/-- In a category in which every object has a right dual, the values agree with those of Mathlib's
`rightDualFunctor`. -/
theorem dualization_rightDualFunctor [RightRigidCategory C] (X : C) :
    Nonempty (((dualization C).obj (op ⟨X, ⟨inferInstance⟩⟩)).obj ≅
      ((rightDualFunctor C).obj X).unmop.unop) := by
  dsimp [dualization, rightDualFunctor]
  exact ⟨rightDualIso inferInstance (HasRightDual.exact : ExactPairing X Xᘁ)⟩

/-- The comparison `Xᘁ ⊗ Yᘁ ⟶ (X ⊗ Y)ᘁ`, followed by the evaluation of `X ⊗ Y`, is the braiding
followed by the evaluation of `X` and then that of `Y`. -/
theorem dualization_μ_evaluation (X Y : (dualizableObjects C).FullSubcategory) :
    letI := X.property.some; letI := Y.property.some; letI := (X ⊗ Y).property.some
    (μ (dualization C) (op X) (op Y)).hom ▷ (X.obj ⊗ Y.obj) ≫
        ε_ (X.obj ⊗ Y.obj) (X.obj ⊗ Y.obj)ᘁ =
      (β_ X.objᘁ Y.objᘁ).hom ▷ (X.obj ⊗ Y.obj) ≫
        (𝟙 _ ⊗≫ Y.objᘁ ◁ (ε_ X.obj X.objᘁ ▷ Y.obj) ⊗≫ ε_ Y.obj Y.objᘁ) := by
  let _ := X.property.some; let _ := Y.property.some; let _ := (X ⊗ Y).property.some
  have h := @rightAdjointMate_comp_evaluation C _ _ (X.obj ⊗ Y.obj) (X.obj ⊗ Y.obj)
    ⟨(X ⊗ Y).objᘁ⟩ ⟨Y.objᘁ ⊗ X.objᘁ⟩ (𝟙 _)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  change ((β_ X.objᘁ Y.objᘁ).hom ≫ (rightDualIso ExactPairing.tensor HasRightDual.exact).hom) ▷
    (X.obj ⊗ Y.obj) ≫ ε_ (X.obj ⊗ Y.obj) (X.obj ⊗ Y.obj)ᘁ = _
  rw [comp_whiskerRight, Category.assoc]
  exact congrArg _ h

/-- The isomorphism from the double dual to `X` carries the evaluation of `X` to that of its
dual. -/
theorem dualizationInvolutionIso_evaluation (X : (dualizableObjects C).FullSubcategory) :
    letI := X.property.some
    letI : HasRightDual X.objᘁ := ((dualization C).obj (op X)).property.some
    ((dualizationInvolutionIso C).hom.app X).hom ▷ X.objᘁ ≫ (β_ X.obj X.objᘁ).hom ≫
        ε_ X.obj X.objᘁ = ε_ X.objᘁ X.objᘁᘁ := by
  let _ := X.property.some
  let _ : HasRightDual X.objᘁ := ((dualization C).obj (op X)).property.some
  let _ : ExactPairing (X.objᘁ : C) X.obj := BraidedCategory.exactPairing_swap X.obj X.objᘁ
  have h := @rightAdjointMate_comp_evaluation C _ _ (X.objᘁ : C) (X.objᘁ : C) ⟨X.obj⟩
    inferInstance (𝟙 _)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

/-- The symmetric monoidal structure of dualization has the monoidal structure beneath it. -/
theorem dualization_braided_toMonoidal :
    (dualization_braided C).toMonoidal = dualization_monoidal C := rfl

end General

/-- The dual of a finite-dimensional vector space is the space of its linear forms. -/
theorem dualization_fgModuleCat (K : Type) [Field K] (V : FGModuleCat K) :
    Nonempty (((dualization (FGModuleCat K)).obj (op ⟨V, ⟨inferInstance⟩⟩)).obj ≅
      FGModuleCat.FGModuleCatDual K V) := by
  dsimp [dualization]
  exact ⟨rightDualIso inferInstance (FGModuleCat.exactPairing K V)⟩

/-- Among all vector spaces the finite-dimensional ones are dualizable. -/
theorem dualizableObjects_moduleCat_of_finiteDimensional (K : Type u) [Field K]
    (V : ModuleCat.{u} K) [FiniteDimensional K V] : dualizableObjects (ModuleCat.{u} K) V := by
  let W : FGModuleCat K := ⟨V, inferInstanceAs (Module.Finite K V)⟩
  let W' := FGModuleCat.FGModuleCatDual K W
  exact ⟨{ rightDual := W'.obj
           exact := { coevaluation' := (η_ W W').hom
                      evaluation' := (ε_ W W').hom
                      coevaluation_evaluation' :=
                        congrArg InducedCategory.Hom.hom (ExactPairing.coevaluation_evaluation W W')
                      evaluation_coevaluation' :=
                        congrArg InducedCategory.Hom.hom (ExactPairing.evaluation_coevaluation W W')
                    } }⟩

end CategoryTheory.MonoidalCategory.DualizationSanity

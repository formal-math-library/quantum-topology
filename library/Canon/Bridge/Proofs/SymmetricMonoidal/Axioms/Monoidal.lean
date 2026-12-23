/-
The monoidal equations of a bundled symmetric monoidal bicategory.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Transformation

/-!
# The equations (SM1) and (SM2)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

open TensorAssociator

/-- The tensor product of the data is that of the bundle. -/
theorem symMonData_tensor :
    @SymmetricMonoidalBicategoryData.tensor M.carrier _ (symMonData M) = M.monoidal.tensor := rfl

/-- The associator of the data is that of the bundle. -/
theorem symMonData_associator_hom (a b c : M.carrier) :
    (@SymmetricMonoidalBicategoryData.associator M.carrier _ (symMonData M) a b c).hom =
      M.monoidal.assocApp a b c := rfl

/-- The associator squares of the data are those of the bundle. -/
theorem symMonData_associatorNat {a a' b b' c c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    @SymmetricMonoidalBicategoryData.associatorNat M.carrier _ (symMonData M) a a' b b' c c'
        f g h = M.monoidal.assocNat f g h := rfl

/-- The pentagonator of the data is that of the bundle. -/
theorem symMonData_pentagonator (a b c d : M.carrier) :
    @SymmetricMonoidalBicategoryData.pentagonator M.carrier _ (symMonData M) a b c d =
      M.monoidal.pentagonator.app a b c d := rfl

/-- Three factors tensored with an identity on the right, as in the associahedron axiom. -/
theorem tensorIso3_right {a b c d b' : M.carrier} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} (π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (Z : M.carrier) :
    (M.monoidal.tensorIso3 π (whiskerLeftIso (𝟙 Z) (λ_ (𝟙 Z)))).hom =
      (@SymmetricMonoidalBicategoryData.comp₃TensorRight M.carrier _ (symMonData M) a b c d
          x₁ x₂ x₃ Z).hom ≫
        M.monoidal.tensor.map₂ (π.hom ×ₘ 𝟙 (𝟙 Z)) ≫
        (@SymmetricMonoidalBicategoryData.compTensorRight M.carrier _ (symMonData M) a b' d
          y₁ y₂ Z).inv := by
  let T := M.monoidal.tensor
  have key : T.map (x₁ ×ₘ 𝟙 Z) ◁ T.map₂ (𝟙 (x₂ ≫ x₃) ×ₘ (ρ_ (𝟙 Z)).hom) ≫
      (T.mapComp (x₁ ×ₘ 𝟙 Z) ((x₂ ≫ x₃) ×ₘ 𝟙 Z)).inv =
      (T.mapComp (x₁ ×ₘ 𝟙 Z) ((x₂ ≫ x₃) ×ₘ (𝟙 Z ≫ 𝟙 Z))).inv ≫
        T.map₂ ((x₁ ×ₘ 𝟙 Z) ◁ (𝟙 (x₂ ≫ x₃) ×ₘ (ρ_ (𝟙 Z)).hom :
          ((x₂ ≫ x₃) ×ₘ (𝟙 Z ≫ 𝟙 Z)) ⟶ ((x₂ ≫ x₃) ×ₘ 𝟙 Z))) := by
    rw [T.map₂_whisker_left]
    simp
  simp [TensorAssociator.tensorIso3, TensorAssociator.tensorHomIso, tensorator, unitors_equal]
  erw [reassoc_of% key]
  congr 2
  erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  congr 2
  apply Prod.ext <;> simp

/-- Three factors tensored with an identity on the left, as in the associahedron axiom. -/
theorem tensorIso3_left {a b c d b' : M.carrier} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} (π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (Z : M.carrier) :
    (M.monoidal.tensorIso3 (whiskerLeftIso (𝟙 Z) (λ_ (𝟙 Z))) π).hom =
      (@SymmetricMonoidalBicategoryData.comp₃TensorLeft M.carrier _ (symMonData M) Z a b c d
          x₁ x₂ x₃).hom ≫
        M.monoidal.tensor.map₂ (𝟙 (𝟙 Z) ×ₘ π.hom) ≫
        (@SymmetricMonoidalBicategoryData.compTensorLeft M.carrier _ (symMonData M) Z a b' d
          y₁ y₂).inv := by
  let T := M.monoidal.tensor
  have key : T.map (𝟙 Z ×ₘ x₁) ◁ T.map₂ ((ρ_ (𝟙 Z)).hom ×ₘ 𝟙 (x₂ ≫ x₃)) ≫
      (T.mapComp (𝟙 Z ×ₘ x₁) (𝟙 Z ×ₘ (x₂ ≫ x₃))).inv =
      (T.mapComp (𝟙 Z ×ₘ x₁) ((𝟙 Z ≫ 𝟙 Z) ×ₘ (x₂ ≫ x₃))).inv ≫
        T.map₂ ((𝟙 Z ×ₘ x₁) ◁ ((ρ_ (𝟙 Z)).hom ×ₘ 𝟙 (x₂ ≫ x₃) :
          ((𝟙 Z ≫ 𝟙 Z) ×ₘ (x₂ ≫ x₃)) ⟶ (𝟙 Z ×ₘ (x₂ ≫ x₃)))) := by
    rw [T.map₂_whisker_left]
    simp
  simp [TensorAssociator.tensorIso3, TensorAssociator.tensorHomIso, tensorator, unitors_equal]
  erw [reassoc_of% key]
  congr 2
  erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  congr 2
  apply Prod.ext <;> simp

/-- The equation (SM1). -/
theorem symMonData_sm1 (A B C D E : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM1 M.carrier _ (symMonData M) A B C D E := by
  have h := M.monoidal.associahedron A B C D E
  rw [tensorIso3_right M, tensorIso3_left M] at h
  simp only [SymmetricMonoidalBicategoryData.SM1, SymmetricMonoidalBicategoryData.tensorHom,
    SymmetricMonoidalBicategoryData.tensorObj, SymmetricMonoidalBicategoryData.tensorHom₂,
    SymmetricMonoidalBicategoryData.associatorNatFirst,
    SymmetricMonoidalBicategoryData.associatorNatSecond,
    SymmetricMonoidalBicategoryData.associatorNatThird,
    SymmetricMonoidalBicategoryData.comp₃TensorLeft,
    SymmetricMonoidalBicategoryData.comp₃TensorRight,
    SymmetricMonoidalBicategoryData.compTensorLeft,
    SymmetricMonoidalBicategoryData.compTensorRight,
    SymmetricMonoidalBicategoryData.tensorComp, SymmetricMonoidalBicategoryData.tensorId,
    SymmetricMonoidalBicategoryData.tensorIso, symMonData_tensor, symMonData_associator_hom,
    symMonData_associatorNat, symMonData_pentagonator, TensorAssociator.tensorHom,
    TensorAssociator.tensorObj,
    TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.trans_inv, whiskerRightIso_inv,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv] at h ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun m => 𝟙 _ ⊗≫ m ⊗≫ 𝟙 _) h.symm) ?_)
  · bicategory
  · bicategory

end Canon.Bridge

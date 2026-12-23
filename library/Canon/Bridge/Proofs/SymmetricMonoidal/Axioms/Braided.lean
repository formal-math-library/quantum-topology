/-
The braided equations of a bundled symmetric monoidal bicategory, with one object moving past
three.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Mates
import Canon.Bridge.Proofs.SymmetricMonoidal.Modification

/-!
# The equations (SM3)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

open TensorAssociator

/-- The braiding of the data is that of the bundle. -/
theorem symMonData_braiding (a b : M.carrier) :
    @SymmetricMonoidalBicategoryData.braiding M.carrier _ (symMonData M) a b =
      M.symmetric.braiding.bApp a b := rfl

/-- The braiding squares of the data are those of the bundle. -/
theorem symMonData_braidingNat {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    @SymmetricMonoidalBicategoryData.braidingNat M.carrier _ (symMonData M) a a' b b' f g =
      M.symmetric.braiding.bNat f g := rfl

/-- The hexagonator `R` of the data is that of the bundle. -/
theorem symMonData_hexagonatorForward (a b c : M.carrier) :
    @SymmetricMonoidalBicategoryData.hexagonatorForward M.carrier _ (symMonData M) a b c =
      M.symmetric.hexagonators.hexR a b c := rfl

/-- Three factors tensored with an identity on the right, as in the shuffle axioms. -/
theorem tensorRightIso3_eq {a b c d b' c' : M.carrier} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃)
    (Z : M.carrier) :
    (M.monoidal.tensorRightIso3 e Z).hom =
      (@SymmetricMonoidalBicategoryData.comp₃TensorRight M.carrier _ (symMonData M) a b c d
          x₁ x₂ x₃ Z).hom ≫
        M.monoidal.tensor.map₂ (e.hom ×ₘ 𝟙 (𝟙 Z)) ≫
        (@SymmetricMonoidalBicategoryData.comp₃TensorRight M.carrier _ (symMonData M) a b' c' d
          y₁ y₂ y₃ Z).inv := by
  have key : ∀ {p q r : M.carrier} (s : p ⟶ q) (t : q ⟶ r),
      M.monoidal.tensor.map (s ×ₘ 𝟙 Z) ◁ M.monoidal.tensor.map₂ (𝟙 t ×ₘ (ρ_ (𝟙 Z)).hom) ≫
        (M.monoidal.tensor.mapComp (s ×ₘ 𝟙 Z) (t ×ₘ 𝟙 Z)).inv =
      (M.monoidal.tensor.mapComp (s ×ₘ 𝟙 Z) (t ×ₘ (𝟙 Z ≫ 𝟙 Z))).inv ≫
        M.monoidal.tensor.map₂ ((s ×ₘ 𝟙 Z) ◁ (𝟙 t ×ₘ (ρ_ (𝟙 Z)).hom :
          (t ×ₘ (𝟙 Z ≫ 𝟙 Z)) ⟶ (t ×ₘ 𝟙 Z))) := by
    intro p q r s t
    rw [M.monoidal.tensor.map₂_whisker_left]
    simp
  have key' : ∀ {p q r : M.carrier} (s : p ⟶ q) (t : q ⟶ r),
      (M.monoidal.tensor.mapComp (s ×ₘ 𝟙 Z) (t ×ₘ 𝟙 Z)).hom ≫
        M.monoidal.tensor.map (s ×ₘ 𝟙 Z) ◁ M.monoidal.tensor.map₂ (𝟙 t ×ₘ (ρ_ (𝟙 Z)).inv) =
      M.monoidal.tensor.map₂ ((s ×ₘ 𝟙 Z) ◁ (𝟙 t ×ₘ (ρ_ (𝟙 Z)).inv :
          (t ×ₘ 𝟙 Z) ⟶ (t ×ₘ (𝟙 Z ≫ 𝟙 Z)))) ≫
        (M.monoidal.tensor.mapComp (s ×ₘ 𝟙 Z) (t ×ₘ (𝟙 Z ≫ 𝟙 Z))).hom := by
    intro p q r s t
    rw [M.monoidal.tensor.map₂_whisker_left]
    simp
  simp [TensorAssociator.tensorRightIso3, TensorAssociator.tensorHomIso, tensorator,
    unitors_equal]
  simp only [SymmetricMonoidalBicategoryData.tensorHom, symMonData_tensor,
    TensorAssociator.tensorHom]
  have k₁ := key x₁ (x₂ ≫ x₃)
  have k₂ := key' y₁ (y₂ ≫ y₃)
  erw [reassoc_of% k₁, reassoc_of% k₂]
  congr 2
  erw [← M.monoidal.tensor.map₂_comp_assoc, ← M.monoidal.tensor.map₂_comp_assoc, ← M.monoidal.tensor.map₂_comp_assoc, ← M.monoidal.tensor.map₂_comp_assoc]
  congr 2
  apply Prod.ext <;> simp

/-- Three factors tensored with an identity on the left, as in the shuffle axioms. -/
theorem tensorLeftIso3_eq {a b c d b' c' : M.carrier} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃)
    (Z : M.carrier) :
    (M.monoidal.tensorLeftIso3 Z e).hom =
      (@SymmetricMonoidalBicategoryData.comp₃TensorLeft M.carrier _ (symMonData M) Z a b c d
          x₁ x₂ x₃).hom ≫
        M.monoidal.tensor.map₂ (𝟙 (𝟙 Z) ×ₘ e.hom) ≫
        (@SymmetricMonoidalBicategoryData.comp₃TensorLeft M.carrier _ (symMonData M) Z a b' c' d
          y₁ y₂ y₃).inv := by
  have key : ∀ {p q r : M.carrier} (s : p ⟶ q) (t : q ⟶ r),
      M.monoidal.tensor.map (𝟙 Z ×ₘ s) ◁ M.monoidal.tensor.map₂ ((ρ_ (𝟙 Z)).hom ×ₘ 𝟙 t) ≫
        (M.monoidal.tensor.mapComp (𝟙 Z ×ₘ s) (𝟙 Z ×ₘ t)).inv =
      (M.monoidal.tensor.mapComp (𝟙 Z ×ₘ s) ((𝟙 Z ≫ 𝟙 Z) ×ₘ t)).inv ≫
        M.monoidal.tensor.map₂ ((𝟙 Z ×ₘ s) ◁ ((ρ_ (𝟙 Z)).hom ×ₘ 𝟙 t :
          ((𝟙 Z ≫ 𝟙 Z) ×ₘ t) ⟶ (𝟙 Z ×ₘ t))) := by
    intro p q r s t
    rw [M.monoidal.tensor.map₂_whisker_left]
    simp
  have key' : ∀ {p q r : M.carrier} (s : p ⟶ q) (t : q ⟶ r),
      (M.monoidal.tensor.mapComp (𝟙 Z ×ₘ s) (𝟙 Z ×ₘ t)).hom ≫
        M.monoidal.tensor.map (𝟙 Z ×ₘ s) ◁ M.monoidal.tensor.map₂ ((ρ_ (𝟙 Z)).inv ×ₘ 𝟙 t) =
      M.monoidal.tensor.map₂ ((𝟙 Z ×ₘ s) ◁ ((ρ_ (𝟙 Z)).inv ×ₘ 𝟙 t :
          (𝟙 Z ×ₘ t) ⟶ ((𝟙 Z ≫ 𝟙 Z) ×ₘ t))) ≫
        (M.monoidal.tensor.mapComp (𝟙 Z ×ₘ s) ((𝟙 Z ≫ 𝟙 Z) ×ₘ t)).hom := by
    intro p q r s t
    rw [M.monoidal.tensor.map₂_whisker_left]
    simp
  simp [TensorAssociator.tensorLeftIso3, TensorAssociator.tensorHomIso, tensorator,
    unitors_equal]
  simp only [SymmetricMonoidalBicategoryData.tensorHom, symMonData_tensor,
    TensorAssociator.tensorHom]
  have k₁ := key x₁ (x₂ ≫ x₃)
  have k₂ := key' y₁ (y₂ ≫ y₃)
  erw [reassoc_of% k₁, reassoc_of% k₂]
  congr 2
  erw [← M.monoidal.tensor.map₂_comp_assoc, ← M.monoidal.tensor.map₂_comp_assoc,
    ← M.monoidal.tensor.map₂_comp_assoc, ← M.monoidal.tensor.map₂_comp_assoc]
  congr 2
  apply Prod.ext <;> simp

/-- The equation (SM3.i). -/
theorem symMonData_sm3i (A B C D : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM3i M.carrier _ (symMonData M) A B C D := by
  have h := M.symmetric.shuffleOneThree A B C D
  simp only [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB,
    tensorRightIso3_eq M, tensorLeftIso3_eq M] at h
  simp only [SymmetricMonoidalBicategoryData.SM3i, SymmetricMonoidalBicategoryData.tensorHom,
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
    symMonData_associatorNat, symMonData_pentagonator, symMonData_braiding,
    symMonData_braidingNat, symMonData_hexagonatorForward, TensorAssociator.tensorHom,
    TensorAssociator.tensorObj, TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso,
    Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv] at h ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun m => 𝟙 _ ⊗≫ m ⊗≫ 𝟙 _) h) ?_)
  · bicategory
  · bicategory

/-- The inverse associator of the data is that of the bundle. -/
theorem symMonData_associator_inv (a b c : M.carrier) :
    (@SymmetricMonoidalBicategoryData.associator M.carrier _ (symMonData M) a b c).inv =
      M.monoidal.assocInvApp a b c := rfl

/-- The hexagonator `S` of the data is that of the bundle. -/
theorem symMonData_hexagonatorReverse (a b c : M.carrier) :
    @SymmetricMonoidalBicategoryData.hexagonatorReverse M.carrier _ (symMonData M) a b c =
      M.symmetric.hexagonators.hexS a b c := rfl

/-- The equation (SM3.ii). -/
theorem symMonData_sm3ii (A B C D : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM3ii M.carrier _ (symMonData M) A B C D := by
  have h := M.symmetric.shuffleThreeOne A B C D
  obtain ⟨P, hP⟩ :
      ∃ P, @SymmetricMonoidalBicategoryData.pentagonatorInv M.carrier _ (symMonData M) = P :=
    ⟨_, rfl⟩
  have e : ∀ a b c d : M.carrier,
      M.monoidal.pentagonator.conjApp a b c d = α_ _ _ _ ≪≫ P a b c d := fun a b c d =>
    Iso.ext ((conjApp_eq_pentagonatorInv M a b c d).trans (by rw [← hP]; rfl))
  have e₁ : ∀ a b c d : M.carrier, (M.monoidal.pentagonator.conjApp a b c d).hom =
      (α_ _ _ _).hom ≫ (P a b c d).hom := fun a b c d => congrArg Iso.hom (e a b c d)
  have e₂ : ∀ a b c d : M.carrier, (M.monoidal.pentagonator.conjApp a b c d).inv =
      (P a b c d).inv ≫ (α_ _ _ _).inv := fun a b c d => congrArg Iso.inv (e a b c d)
  simp only [Hexagonators.shuffleThreeOneA, Hexagonators.shuffleThreeOneB, e₁, e₂,
    tensorRightIso3_eq M, tensorLeftIso3_eq M] at h
  unfold SymmetricMonoidalBicategoryData.SM3ii
  rw [hP]
  simp only [SymmetricMonoidalBicategoryData.tensorHom,
    SymmetricMonoidalBicategoryData.tensorObj, SymmetricMonoidalBicategoryData.tensorHom₂,
    SymmetricMonoidalBicategoryData.associatorInvNatFirst,
    SymmetricMonoidalBicategoryData.associatorInvNatSecond,
    SymmetricMonoidalBicategoryData.associatorInvNatThird,
    associatorInvNat_eq M,
    SymmetricMonoidalBicategoryData.comp₃TensorLeft,
    SymmetricMonoidalBicategoryData.comp₃TensorRight,
    SymmetricMonoidalBicategoryData.compTensorLeft,
    SymmetricMonoidalBicategoryData.compTensorRight,
    SymmetricMonoidalBicategoryData.tensorComp, SymmetricMonoidalBicategoryData.tensorId,
    SymmetricMonoidalBicategoryData.tensorIso, symMonData_tensor, symMonData_associator_inv,
    symMonData_braiding, symMonData_braidingNat, symMonData_hexagonatorReverse,
    TensorAssociator.tensorHom, TensorAssociator.tensorObj, TensorAssociator.tensorHomIso,
    TensorAssociator.tensorIdIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.symm_hom, Iso.symm_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv] at h ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun m => 𝟙 _ ⊗≫ m ⊗≫ 𝟙 _) h) ?_)
  · bicategory
  · bicategory

end Canon.Bridge

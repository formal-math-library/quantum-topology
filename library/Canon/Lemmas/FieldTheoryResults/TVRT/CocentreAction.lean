/-
The Drinfeld centre acts on the category of objects with a twisted half-braiding.
-/
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreAbelian
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The centre acting on the cocentre

An object with a half-braiding tensors an object with a twisted half-braiding to an object with a
twisted half-braiding, the two braidings being composed.

* `FieldTheoryResults.TVRT.centreSMul`: the product.
* `FieldTheoryResults.TVRT.centreAction`: the action.
-/

noncomputable section

namespace FieldTheoryResults.TVRT

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCocenter (ofRigid forget halfBraiding)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The composite of a half-braiding and a twisted half-braiding. -/
def productBraiding (b : DrinfeldCenter C) (a : ofRigid C) (U : C) :
    ((DrinfeldCenter.forget C).obj b ⊗ (forget C).obj a) ⊗ U ≅
      ((Uᘁ : C)ᘁ : C) ⊗ ((DrinfeldCenter.forget C).obj b ⊗ (forget C).obj a) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (halfBraiding a U) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (DrinfeldCenter.halfBraiding b ((Uᘁ : C)ᘁ : C)) _ ≪≫ α_ _ _ _

/-- The composite braiding is natural in the variable. -/
theorem productBraiding_natural (b : DrinfeldCenter C) (a : ofRigid C) {U V : C} (f : U ⟶ V) :
    ((DrinfeldCenter.forget C).obj b ⊗ (forget C).obj a) ◁ f ≫ (productBraiding b a V).hom =
      (productBraiding b a U).hom ≫
        (fᘁ)ᘁ ▷ ((DrinfeldCenter.forget C).obj b ⊗ (forget C).obj a) := by
  simp only [productBraiding, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    halfBraiding_natural, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    DrinfeldCenter.halfBraiding_naturality, comp_whiskerRight_assoc, associator_naturality_left]

/-- The composite braiding splits at tensor products. -/
theorem productBraiding_mul (b : DrinfeldCenter C) (a : ofRigid C) (U V : C) :
    (productBraiding b a (U ⊗ V)).hom =
      (α_ _ _ _).inv ≫ (productBraiding b a U).hom ▷ V ≫ (α_ _ _ _).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ (productBraiding b a V).hom ≫ (α_ _ _ _).inv ≫
          inv (doubleDualTensorHom U V) ▷
            ((DrinfeldCenter.forget C).obj b ⊗ (forget C).obj a) := by
  simp only [productBraiding, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [halfBraiding_mul]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    DrinfeldCenter.halfBraiding_naturality, comp_whiskerRight_assoc, associator_naturality_left,
    DrinfeldCenter.halfBraiding_tensor]
  simp only [comp_whiskerRight, Category.assoc, whisker_assoc,
    whiskerRight_tensor]
  set B := (DrinfeldCenter.forget C).obj b
  set A := (forget C).obj a
  set U' := ((Uᘁ : C)ᘁ : C)
  set V' := ((Vᘁ : C)ᘁ : C)
  calc _ = 𝟙 ((B ⊗ A) ⊗ U ⊗ V) ⊗≫ B ◁ (halfBraiding a U).hom ▷ V ⊗≫
        ((B ⊗ U') ◁ (halfBraiding a V).hom ≫
          (DrinfeldCenter.halfBraiding b U').hom ▷ (V' ⊗ A)) ⊗≫
        U' ◁ (DrinfeldCenter.halfBraiding b V').hom ▷ A ⊗≫
        inv (doubleDualTensorHom U V) ▷ (B ⊗ A) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A central object times an object with a twisted half-braiding. -/
def centreSMul (b : DrinfeldCenter C) (a : ofRigid C) : ofRigid C :=
  ofMultiplicative ((DrinfeldCenter.forget C).obj b ⊗ (forget C).obj a) (productBraiding b a)
    (fun f => productBraiding_natural b a f) (productBraiding_mul b a)

/-- A morphism of the centre tensored with an object commutes with the composite braidings. -/
theorem smulLeft_comm {b b' : DrinfeldCenter C} (f : b ⟶ b') (a : ofRigid C) (U : C) :
    ((DrinfeldCenter.forget C).map f ▷ (forget C).obj a) ▷ U ≫ (productBraiding b' a U).hom =
      (productBraiding b a U).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ ((DrinfeldCenter.forget C).map f ▷ (forget C).obj a) := by
  simp only [productBraiding, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    DrinfeldCenter.halfBraiding_comm, comp_whiskerRight_assoc, associator_naturality_middle]

/-- A morphism of the centre times an object. -/
def smulLeft {b b' : DrinfeldCenter C} (f : b ⟶ b') (a : ofRigid C) :
    centreSMul b a ⟶ centreSMul b' a :=
  cocentreHomMk ((DrinfeldCenter.forget C).map f ▷ (forget C).obj a) (smulLeft_comm f a)

/-- An object of the centre tensored with a morphism commutes with the composite braidings. -/
theorem smulRight_comm (b : DrinfeldCenter C) {a a' : ofRigid C} (g : a ⟶ a') (U : C) :
    ((DrinfeldCenter.forget C).obj b ◁ (forget C).map g) ▷ U ≫ (productBraiding b a' U).hom =
      (productBraiding b a U).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ ((DrinfeldCenter.forget C).obj b ◁ (forget C).map g) := by
  simp only [productBraiding, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    cocentre_comm, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- An object of the centre times a morphism. -/
def smulRight (b : DrinfeldCenter C) {a a' : ofRigid C} (g : a ⟶ a') :
    centreSMul b a ⟶ centreSMul b a' :=
  cocentreHomMk ((DrinfeldCenter.forget C).obj b ◁ (forget C).map g) (smulRight_comm b g)

/-- The associator of the action commutes with the twisted half-braidings. -/
theorem smulAssoc_comm (b b' : DrinfeldCenter C) (a : ofRigid C) (U : C) :
    (α_ ((DrinfeldCenter.forget C).obj b) ((DrinfeldCenter.forget C).obj b')
          ((forget C).obj a)).hom ▷ U ≫ (halfBraiding (centreSMul b (centreSMul b' a)) U).hom =
      (halfBraiding (centreSMul (b ⊗ b') a) U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁
        (α_ ((DrinfeldCenter.forget C).obj b) ((DrinfeldCenter.forget C).obj b')
          ((forget C).obj a)).hom := by
  change _ ≫ (α_ _ _ _).hom ≫ _ ◁ (productBraiding b' a U).hom ≫ (α_ _ _ _).inv ≫
      (DrinfeldCenter.halfBraiding b ((Uᘁ : C)ᘁ : C)).hom ▷ _ ≫ (α_ _ _ _).hom =
    ((α_ _ _ _).hom ≫ _ ◁ (halfBraiding a U).hom ≫ (α_ _ _ _).inv ≫
      (DrinfeldCenter.halfBraiding (b ⊗ b') ((Uᘁ : C)ᘁ : C)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫ _
  rw [DrinfeldCenter.halfBraiding_tensorObj]
  simp only [productBraiding, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  monoidal

/-- The associator of the action. -/
def smulAssoc (b b' : DrinfeldCenter C) (a : ofRigid C) :
    centreSMul (b ⊗ b') a ≅ centreSMul b (centreSMul b' a) :=
  cocentreIsoMk (α_ ((DrinfeldCenter.forget C).obj b) ((DrinfeldCenter.forget C).obj b')
    ((forget C).obj a)) (smulAssoc_comm b b' a)

/-- The unitor of the action commutes with the twisted half-braidings. -/
theorem smulUnit_comm (a : ofRigid C) (U : C) :
    (λ_ ((forget C).obj a)).hom ▷ U ≫ (halfBraiding a U).hom =
      (productBraiding (𝟙_ (DrinfeldCenter C)) a U).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ (λ_ ((forget C).obj a)).hom := by
  change _ = (productBraiding (𝟙_ (DrinfeldCenter C)) a U).hom ≫ _
  simp only [productBraiding, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc, DrinfeldCenter.halfBraiding_unit]
  simp

/-- The unitor of the action. -/
def smulUnit (a : ofRigid C) : centreSMul (𝟙_ (DrinfeldCenter C)) a ≅ a :=
  cocentreIsoMk (λ_ ((forget C).obj a)) (smulUnit_comm a)

variable (C) in
/-- The centre acts on the objects with a twisted half-braiding by tensoring on the left. -/
@[reducible]
def centreAction : MonoidalLeftAction (DrinfeldCenter C) (ofRigid C) where
  actionObj := centreSMul
  actionHomLeft f a := smulLeft f a
  actionHomRight b _ _ g := smulRight b g
  actionAssocIso := smulAssoc
  actionUnitIso := smulUnit
  actionHomRight_id _ _ := cocentre_hom_ext (MonoidalCategory.whiskerLeft_id ..)
  id_actionHomLeft _ _ := cocentre_hom_ext (MonoidalCategory.id_whiskerRight ..)
  actionHom_comp {c c' c'' d d' d''} f₁ f₂ g₁ g₂ := cocentre_hom_ext (by
    change ((DrinfeldCenter.forget C).map f₁ ≫ (DrinfeldCenter.forget C).map f₂) ▷ _ ≫
        _ ◁ ((forget C).map g₁ ≫ (forget C).map g₂) =
      ((DrinfeldCenter.forget C).map f₁ ▷ _ ≫ _ ◁ (forget C).map g₁) ≫
        ((DrinfeldCenter.forget C).map f₂ ▷ _ ≫ _ ◁ (forget C).map g₂)
    simp [whisker_exchange_assoc])
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄ d₁ d₂} f g h := cocentre_hom_ext (by
    change ((((DrinfeldCenter.forget C).map f ⊗ₘ (DrinfeldCenter.forget C).map g)) ▷ _ ≫
        _ ◁ (forget C).map h) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ ((DrinfeldCenter.forget C).map f ▷ _ ≫
        _ ◁ ((DrinfeldCenter.forget C).map g ▷ _ ≫ _ ◁ (forget C).map h))
    simp [MonoidalCategory.tensorHom_def])
  actionUnitIso_hom_naturality {d d'} f := cocentre_hom_ext
    (leftUnitor_naturality ((forget C).map f)).symm
  whiskerLeft_actionHomLeft c {c' c''} f d := cocentre_hom_ext
    (whisker_assoc ((DrinfeldCenter.forget C).obj c) ((DrinfeldCenter.forget C).map f)
      ((forget C).obj d))
  whiskerRight_actionHomLeft {c c'} c'' f d := cocentre_hom_ext (by
    change ((DrinfeldCenter.forget C).map f ▷ (DrinfeldCenter.forget C).obj c'') ▷ _ =
      (α_ _ _ _).hom ≫ (DrinfeldCenter.forget C).map f ▷ _ ≫ (α_ _ _ _).inv
    simp)
  associator_actionHom c₁ c₂ c₃ d := cocentre_hom_ext (MonoidalCategory.pentagon ..)
  leftUnitor_actionHom c d := cocentre_hom_ext (MonoidalCategory.leftUnitor_whiskerRight ..)
  rightUnitor_actionHom c d := cocentre_hom_ext (MonoidalCategory.triangle ..).symm

end FieldTheoryResults.TVRT

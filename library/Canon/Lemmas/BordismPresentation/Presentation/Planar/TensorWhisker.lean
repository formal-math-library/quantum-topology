/-
Tensoring cells of a composite with an identity.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Tensoring with an identity, on the parts of a composite

Tensoring with an identity 1-cell on either side respects composition by
`TensorAssociator.tensorCompLeft` and `TensorAssociator.tensorCompRight`.  These comparisons
carry whiskerings to whiskerings and the coherence cells of a bicategory to coherence cells.

## Main results

* `BordismPresentation.Planar.tensorMap₂_whiskerLeft_right` and the seven companions, named by
  the cell which is tensored and by the side of the identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X Y Y' W Z : B}

/-- A left whiskering with an identity on its left. -/
theorem tensorMap₂_whiskerLeft_right (f : Y ⟶ Y') {g h : Y' ⟶ W} (η : g ⟶ h) :
    tensorMap₂ S.tensor (𝟙 (𝟙 X)) (f ◁ η) =
      (S.tensorCompLeft X f g).hom ≫ S.tensorHom (𝟙 X) f ◁ tensorMap₂ S.tensor (𝟙 (𝟙 X)) η ≫
        (S.tensorCompLeft X f h).inv := by
  have hw := tensorMap₂_whiskerLeft S.tensor (𝟙 X) f (𝟙 (𝟙 X)) η
  rw [whiskerLeft_id] at hw
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv]
  rw [← reassoc_of% hw]
  change _ = tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 _) ≫ _ ≫
    tensorMap₂ S.tensor (λ_ (𝟙 X)).hom (𝟙 _)
  simp only [← tensorMap₂_comp, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- A left whiskering with an identity on its right. -/
theorem tensorMap₂_whiskerLeft_left (f : Y ⟶ Y') {g h : Y' ⟶ W} (η : g ⟶ h) :
    tensorMap₂ S.tensor (f ◁ η) (𝟙 (𝟙 X)) =
      (S.tensorCompRight f g X).hom ≫ S.tensorHom f (𝟙 X) ◁ tensorMap₂ S.tensor η (𝟙 (𝟙 X)) ≫
        (S.tensorCompRight f h X).inv := by
  have hw := tensorMap₂_whiskerLeft S.tensor f (𝟙 X) η (𝟙 (𝟙 X))
  rw [whiskerLeft_id] at hw
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv]
  rw [← reassoc_of% hw]
  change _ = tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).inv ≫ _ ≫
    tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).hom
  simp only [← tensorMap₂_comp, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- A right whiskering with an identity on its left. -/
theorem tensorMap₂_whiskerRight_right {f g : Y ⟶ Y'} (η : f ⟶ g) (h : Y' ⟶ W) :
    tensorMap₂ S.tensor (𝟙 (𝟙 X)) (η ▷ h) =
      (S.tensorCompLeft X f h).hom ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) η ▷ S.tensorHom (𝟙 X) h ≫
        (S.tensorCompLeft X g h).inv := by
  have hw := tensorMap₂_whiskerRight S.tensor (𝟙 (𝟙 X)) η (𝟙 X) h
  rw [id_whiskerRight] at hw
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv]
  rw [← reassoc_of% hw]
  change _ = tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 _) ≫ _ ≫
    tensorMap₂ S.tensor (λ_ (𝟙 X)).hom (𝟙 _)
  simp only [← tensorMap₂_comp, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- A right whiskering with an identity on its right. -/
theorem tensorMap₂_whiskerRight_left {f g : Y ⟶ Y'} (η : f ⟶ g) (h : Y' ⟶ W) :
    tensorMap₂ S.tensor (η ▷ h) (𝟙 (𝟙 X)) =
      (S.tensorCompRight f h X).hom ≫ tensorMap₂ S.tensor η (𝟙 (𝟙 X)) ▷ S.tensorHom h (𝟙 X) ≫
        (S.tensorCompRight g h X).inv := by
  have hw := tensorMap₂_whiskerRight S.tensor η (𝟙 (𝟙 X)) h (𝟙 X)
  rw [id_whiskerRight] at hw
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv]
  rw [← reassoc_of% hw]
  change _ = tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).inv ≫ _ ≫
    tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).hom
  simp only [← tensorMap₂_comp, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- A left unitor with an identity on its left. -/
theorem tensorMap₂_leftUnitor_right (f : Y ⟶ Y') :
    tensorMap₂ S.tensor (𝟙 (𝟙 X)) (λ_ f).hom =
      (S.tensorCompLeft X (𝟙 Y) f).hom ≫ (S.tensorIdIso X Y).hom ▷ S.tensorHom (𝟙 X) f ≫
        (λ_ _).hom := by
  have hw := tensorMap₂_leftUnitor S.tensor (𝟙 X) f
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, PrelaxFunctor.map₂Iso_hom, TensorAssociator.tensorIdIso]
  rw [← hw]
  change _ = tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 _) ≫ _
  rw [← tensorMap₂_comp, Iso.inv_hom_id, Category.id_comp]

/-- A left unitor with an identity on its right. -/
theorem tensorMap₂_leftUnitor_left (f : Y ⟶ Y') :
    tensorMap₂ S.tensor (λ_ f).hom (𝟙 (𝟙 X)) =
      (S.tensorCompRight (𝟙 Y) f X).hom ≫ (S.tensorIdIso Y X).hom ▷ S.tensorHom f (𝟙 X) ≫
        (λ_ _).hom := by
  have hw := tensorMap₂_leftUnitor S.tensor f (𝟙 X)
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, PrelaxFunctor.map₂Iso_hom, TensorAssociator.tensorIdIso]
  rw [← hw]
  change _ = tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).inv ≫ _
  rw [← tensorMap₂_comp, Iso.inv_hom_id, Category.id_comp]

/-- An associator with an identity on its left. -/
theorem tensorMap₂_associator_right (f : Y ⟶ Y') (g : Y' ⟶ W) (h : W ⟶ Z) :
    tensorMap₂ S.tensor (𝟙 (𝟙 X)) (α_ f g h).hom =
      (S.tensorCompLeft X (f ≫ g) h).hom ≫
        (S.tensorCompLeft X f g).hom ▷ S.tensorHom (𝟙 X) h ≫ (α_ _ _ _).hom ≫
          S.tensorHom (𝟙 X) f ◁ (S.tensorCompLeft X g h).inv ≫
            (S.tensorCompLeft X f (g ≫ h)).inv := by
  have hw := tensorMap₂_associator S.tensor (𝟙 X) (𝟙 X) (𝟙 X) f g h
  have hl := tensorMap₂_whiskerRight S.tensor (λ_ (𝟙 X)).inv (𝟙 (f ≫ g)) (𝟙 X) h
  have hr := tensorMap₂_whiskerLeft S.tensor (𝟙 X) f (λ_ (𝟙 X)).hom (𝟙 (g ≫ h))
  rw [id_whiskerRight] at hl
  rw [whiskerLeft_id] at hr
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, comp_whiskerRight, whiskerLeft_comp]
  have key : tensorMap₂ S.tensor (𝟙 (𝟙 X)) (α_ f g h).hom =
      tensorMap₂ S.tensor (λ_ (𝟙 X)).inv (𝟙 _) ≫
        tensorMap₂ S.tensor ((λ_ (𝟙 X)).inv ▷ 𝟙 X) (𝟙 _) ≫
          tensorMap₂ S.tensor (α_ (𝟙 X) (𝟙 X) (𝟙 X)).hom (α_ f g h).hom ≫
            tensorMap₂ S.tensor (𝟙 X ◁ (λ_ (𝟙 X)).hom) (𝟙 _) ≫
              tensorMap₂ S.tensor (λ_ (𝟙 X)).hom (𝟙 _) := by
    simp only [← tensorMap₂_comp, Category.id_comp, Category.comp_id]
    congr 1
    bicategory
  rw [key, hw, hl, hr]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- An associator with an identity on its right. -/
theorem tensorMap₂_associator_left (f : Y ⟶ Y') (g : Y' ⟶ W) (h : W ⟶ Z) :
    tensorMap₂ S.tensor (α_ f g h).hom (𝟙 (𝟙 X)) =
      (S.tensorCompRight (f ≫ g) h X).hom ≫
        (S.tensorCompRight f g X).hom ▷ S.tensorHom h (𝟙 X) ≫ (α_ _ _ _).hom ≫
          S.tensorHom f (𝟙 X) ◁ (S.tensorCompRight g h X).inv ≫
            (S.tensorCompRight f (g ≫ h) X).inv := by
  have hw := tensorMap₂_associator S.tensor f g h (𝟙 X) (𝟙 X) (𝟙 X)
  have hl := tensorMap₂_whiskerRight S.tensor (𝟙 (f ≫ g)) (λ_ (𝟙 X)).inv h (𝟙 X)
  have hr := tensorMap₂_whiskerLeft S.tensor f (𝟙 X) (𝟙 (g ≫ h)) (λ_ (𝟙 X)).hom
  rw [id_whiskerRight] at hl
  rw [whiskerLeft_id] at hr
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorHomIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, comp_whiskerRight, whiskerLeft_comp]
  have key : tensorMap₂ S.tensor (α_ f g h).hom (𝟙 (𝟙 X)) =
      tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).inv ≫
        tensorMap₂ S.tensor (𝟙 _) ((λ_ (𝟙 X)).inv ▷ 𝟙 X) ≫
          tensorMap₂ S.tensor (α_ f g h).hom (α_ (𝟙 X) (𝟙 X) (𝟙 X)).hom ≫
            tensorMap₂ S.tensor (𝟙 _) (𝟙 X ◁ (λ_ (𝟙 X)).hom) ≫
              tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 X)).hom := by
    simp only [← tensorMap₂_comp, Category.id_comp, Category.comp_id]
    congr 1
    bicategory
  rw [key, hw, hl, hr]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

end BordismPresentation.Planar

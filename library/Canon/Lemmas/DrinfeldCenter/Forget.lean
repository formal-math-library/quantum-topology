import Canon.TensorCat.DrinfeldCenter

/-!
# The forgetful functor of the Drinfeld centre on the monoidal structure

The forgetful functor `TensorCat.DrinfeldCenter.forget C` sends the whiskerings, the tensor
product of morphisms, the associator and the unitors of the Drinfeld centre to those of `C`.
These lemmas let an equation between morphisms of the centre be checked in `C`.
-/

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Whiskering a morphism of the centre on the left is whiskering in `C`. -/
@[simp]
theorem forget_map_whiskerLeft (X : DrinfeldCenter C) {Y Z : DrinfeldCenter C} (f : Y ⟶ Z) :
    (forget C).map (X ◁ f) = (forget C).obj X ◁ (forget C).map f :=
  rfl

/-- Whiskering a morphism of the centre on the right is whiskering in `C`. -/
@[simp]
theorem forget_map_whiskerRight {X Y : DrinfeldCenter C} (f : X ⟶ Y) (Z : DrinfeldCenter C) :
    (forget C).map (f ▷ Z) = (forget C).map f ▷ (forget C).obj Z :=
  rfl

/-- The tensor product of two morphisms of the centre is their tensor product in `C`. -/
@[simp]
theorem forget_map_tensorHom {X Y X' Y' : DrinfeldCenter C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (forget C).map (f ⊗ₘ g) = (forget C).map f ⊗ₘ (forget C).map g :=
  rfl

/-- The associator of the centre is the associator of `C`. -/
@[simp]
theorem forget_map_associator_hom (X Y Z : DrinfeldCenter C) :
    (forget C).map (α_ X Y Z).hom =
      (α_ ((forget C).obj X) ((forget C).obj Y) ((forget C).obj Z)).hom :=
  rfl

/-- The inverse associator of the centre is the inverse associator of `C`. -/
@[simp]
theorem forget_map_associator_inv (X Y Z : DrinfeldCenter C) :
    (forget C).map (α_ X Y Z).inv =
      (α_ ((forget C).obj X) ((forget C).obj Y) ((forget C).obj Z)).inv :=
  Center.associator_inv_f (C := C) X Y Z

/-- The left unitor of the centre is the left unitor of `C`. -/
@[simp]
theorem forget_map_leftUnitor_hom (X : DrinfeldCenter C) :
    (forget C).map (λ_ X).hom = (λ_ ((forget C).obj X)).hom :=
  rfl

/-- The inverse left unitor of the centre is the inverse left unitor of `C`. -/
@[simp]
theorem forget_map_leftUnitor_inv (X : DrinfeldCenter C) :
    (forget C).map (λ_ X).inv = (λ_ ((forget C).obj X)).inv :=
  Center.leftUnitor_inv_f (C := C) X

/-- The right unitor of the centre is the right unitor of `C`. -/
@[simp]
theorem forget_map_rightUnitor_hom (X : DrinfeldCenter C) :
    (forget C).map (ρ_ X).hom = (ρ_ ((forget C).obj X)).hom :=
  rfl

/-- The inverse right unitor of the centre is the inverse right unitor of `C`. -/
@[simp]
theorem forget_map_rightUnitor_inv (X : DrinfeldCenter C) :
    (forget C).map (ρ_ X).inv = (ρ_ ((forget C).obj X)).inv :=
  Center.rightUnitor_inv_f (C := C) X

/-- The inverse braiding of the centre is the inverse of the half-braiding of its second
argument at the underlying object of the first. -/
@[simp]
theorem forget_map_braiding_inv (X Y : DrinfeldCenter C) :
    (forget C).map (β_ X Y).inv = (halfBraiding X ((forget C).obj Y)).inv := by
  have h : (forget C).map (β_ X Y).hom ≫ (forget C).map (β_ X Y).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact (Iso.inv_ext (f := halfBraiding X ((forget C).obj Y)) h).symm

/-- The first zigzag identity of a pair of morphisms `𝟙 ⟶ X ⊗ Y` and `Y ⊗ X ⟶ 𝟙` of the centre
holds when it holds for their underlying morphisms of `C`. -/
theorem coevaluation_evaluation_of_forget {X Y : DrinfeldCenter C}
    (coev : 𝟙_ (DrinfeldCenter C) ⟶ X ⊗ Y) (ev : Y ⊗ X ⟶ 𝟙_ (DrinfeldCenter C))
    (h : (forget C).obj Y ◁ (forget C).map coev ≫ (α_ _ _ _).inv ≫
        (forget C).map ev ▷ (forget C).obj Y = (ρ_ _).hom ≫ (λ_ _).inv) :
    Y ◁ coev ≫ (α_ Y X Y).inv ≫ ev ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv :=
  hom_ext (by
    simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
      forget_map_associator_inv, forget_map_rightUnitor_hom, forget_map_leftUnitor_inv]
    exact h)

/-- The second zigzag identity of a pair of morphisms `𝟙 ⟶ X ⊗ Y` and `Y ⊗ X ⟶ 𝟙` of the centre
holds when it holds for their underlying morphisms of `C`. -/
theorem evaluation_coevaluation_of_forget {X Y : DrinfeldCenter C}
    (coev : 𝟙_ (DrinfeldCenter C) ⟶ X ⊗ Y) (ev : Y ⊗ X ⟶ 𝟙_ (DrinfeldCenter C))
    (h : (forget C).map coev ▷ (forget C).obj X ≫ (α_ _ _ _).hom ≫
        (forget C).obj X ◁ (forget C).map ev = (λ_ _).hom ≫ (ρ_ _).inv) :
    coev ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ev = (λ_ X).hom ≫ (ρ_ X).inv :=
  hom_ext (by
    simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
      forget_map_associator_hom, forget_map_leftUnitor_hom, forget_map_rightUnitor_inv]
    exact h)

end DrinfeldCenter

end TensorCat

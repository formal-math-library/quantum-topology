import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The three opposites of a monoidal category

A monoidal category `C` has three opposites: `C^op` with the arrows reversed, `C^mp` with the
tensor product reversed, and `C^mop` with both reversed. Here all three live on the objects of
`C` itself, as a category structure together with a monoidal structure, so that they can be
compared with `C` and with each other on the nose. `Sanity.lean` identifies them with Mathlib's
`Cᵒᵖ`, `Cᴹᵒᵖ` and `Cᴹᵒᵖᵒᵖ`.
-/

universe v u

namespace CategoryTheory.MonoidalCategory

open Opposite MonoidalOpposite

variable (C : Type u) [𝒞 : Category.{v} C]

/-- The category structure on the objects of `C` in which an arrow from `X` to `Y` is an arrow
from `Y` to `X` of `C`, with the order of composition reversed. -/
@[reducible] def reversedCategory : Category.{v} C where
  Hom X Y := Y ⟶ X
  id X := 𝟙 X
  comp f g := g ≫ f
  id_comp f := Category.comp_id f
  comp_id f := Category.id_comp f
  assoc f g h := (Category.assoc h g f).symm

variable {C} in
/-- An isomorphism of `C`, read in the category with reversed arrows. -/
@[reducible] def reversedIso {X Y : C} (e : X ≅ Y) : @Iso C (reversedCategory C) X Y :=
  @Iso.mk C (reversedCategory C) X Y e.inv e.hom e.hom_inv_id e.inv_hom_id

variable [ℳ : MonoidalCategory C]

/-- The monoidal structure of `C`, read in the category with reversed arrows: the tensor
product keeps its order. -/
@[reducible] def reversedArrows : @MonoidalCategory C (reversedCategory C) :=
  @MonoidalCategory.mk C (reversedCategory C)
    (@MonoidalCategoryStruct.mk C (reversedCategory C)
      (fun X Y => X ⊗ Y) (fun X {Y₁ Y₂} (f : Y₂ ⟶ Y₁) => X ◁ f)
      (fun {X₁ X₂} (f : X₂ ⟶ X₁) Y => f ▷ Y)
      (fun {X₁ Y₁ X₂ Y₂} (f : Y₁ ⟶ X₁) (g : Y₂ ⟶ X₂) => f ⊗ₘ g) (𝟙_ C)
      (fun X Y Z => reversedIso (α_ X Y Z)) (fun X => reversedIso (λ_ X))
      (fun X => reversedIso (ρ_ X)))
    (fun {X₁ Y₁ X₂ Y₂} (f : Y₁ ⟶ X₁) (g : Y₂ ⟶ X₂) =>
      (congrArg Quiver.Hom.unop (tensorHom_def (C := Cᵒᵖ) f.op g.op) :))
    (fun X Y => (congrArg Quiver.Hom.unop (id_tensorHom_id (C := Cᵒᵖ) (op X) (op Y)) :))
    (fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} (f₁ : Y₁ ⟶ X₁) (f₂ : Y₂ ⟶ X₂) (g₁ : Z₁ ⟶ Y₁) (g₂ : Z₂ ⟶ Y₂) =>
      (congrArg Quiver.Hom.unop
        (tensorHom_comp_tensorHom (C := Cᵒᵖ) f₁.op f₂.op g₁.op g₂.op) :))
    (fun X Y => (congrArg Quiver.Hom.unop (whiskerLeft_id (C := Cᵒᵖ) (op X) (op Y)) :))
    (fun X Y => (congrArg Quiver.Hom.unop (id_whiskerRight (C := Cᵒᵖ) (op X) (op Y)) :))
    (fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} (f₁ : Y₁ ⟶ X₁) (f₂ : Y₂ ⟶ X₂) (f₃ : Y₃ ⟶ X₃) =>
      (congrArg Quiver.Hom.unop (associator_naturality (C := Cᵒᵖ) f₁.op f₂.op f₃.op) :))
    (fun {X Y} (f : Y ⟶ X) =>
      (congrArg Quiver.Hom.unop (leftUnitor_naturality (C := Cᵒᵖ) f.op) :))
    (fun {X Y} (f : Y ⟶ X) =>
      (congrArg Quiver.Hom.unop (rightUnitor_naturality (C := Cᵒᵖ) f.op) :))
    (fun W X Y Z =>
      (congrArg Quiver.Hom.unop (pentagon (C := Cᵒᵖ) (op W) (op X) (op Y) (op Z)) :))
    (fun X Y => (congrArg Quiver.Hom.unop (triangle (C := Cᵒᵖ) (op X) (op Y)) :))

/-- The monoidal structure on the category `C` with the order of the tensor product swapped:
the new `X ⊗ Y` is `Y ⊗ X`. -/
@[reducible] def reversedTensor : MonoidalCategory C where
  tensorObj X Y := Y ⊗ X
  whiskerLeft X _ _ f := f ▷ X
  whiskerRight f X := X ◁ f
  tensorHom f g := g ⊗ₘ f
  tensorUnit := 𝟙_ C
  associator X Y Z := (α_ Z Y X).symm
  leftUnitor X := ρ_ X
  rightUnitor X := λ_ X
  tensorHom_def f g := (congrArg Quiver.Hom.unmop (tensorHom_def (C := Cᴹᵒᵖ) f.mop g.mop) :)
  id_tensorHom_id X Y :=
    (congrArg Quiver.Hom.unmop (id_tensorHom_id (C := Cᴹᵒᵖ) (mop X) (mop Y)) :)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    (congrArg Quiver.Hom.unmop
      (tensorHom_comp_tensorHom (C := Cᴹᵒᵖ) f₁.mop f₂.mop g₁.mop g₂.mop) :)
  whiskerLeft_id X Y := (congrArg Quiver.Hom.unmop (whiskerLeft_id (C := Cᴹᵒᵖ) (mop X) (mop Y)) :)
  id_whiskerRight X Y :=
    (congrArg Quiver.Hom.unmop (id_whiskerRight (C := Cᴹᵒᵖ) (mop X) (mop Y)) :)
  associator_naturality f₁ f₂ f₃ :=
    (congrArg Quiver.Hom.unmop (associator_naturality (C := Cᴹᵒᵖ) f₁.mop f₂.mop f₃.mop) :)
  leftUnitor_naturality f :=
    (congrArg Quiver.Hom.unmop (leftUnitor_naturality (C := Cᴹᵒᵖ) f.mop) :)
  rightUnitor_naturality f :=
    (congrArg Quiver.Hom.unmop (rightUnitor_naturality (C := Cᴹᵒᵖ) f.mop) :)
  pentagon W X Y Z :=
    (congrArg Quiver.Hom.unmop (pentagon (C := Cᴹᵒᵖ) (mop W) (mop X) (mop Y) (mop Z)) :)
  triangle X Y := (congrArg Quiver.Hom.unmop (triangle (C := Cᴹᵒᵖ) (mop X) (mop Y)) :)

/-- The opposites of a monoidal category `C`, as a category structure on the objects of `C`
together with a monoidal structure for it. Reversing the composition only gives `C^op`: the
arrows of `C` are turned around and the tensor product keeps its order. Reversing the tensor
product only gives `C^mp`: the category is that of `C`, and the new `X ⊗ Y` is the old
`Y ⊗ X`. Reversing both gives `C^mop`. Reversing neither gives back `C`.
See more: dsps-dualizable-tensor-categories p.39
Convention: the three opposites are carried by the objects of `C` itself, and are selected by two Booleans; with both `false` the value is `C` with its own structure. -/
def opposite (reverseComposition reverseTensor : Bool) (C : Type u) [𝒞 : Category.{v} C]
    [ℳ : MonoidalCategory C] : Σ' cat : Category.{v} C, @MonoidalCategory C cat :=
  match reverseComposition, reverseTensor with
  | false, false => ⟨𝒞, ℳ⟩
  | true, false => ⟨reversedCategory C, reversedArrows C⟩
  | false, true => ⟨𝒞, reversedTensor C⟩
  | true, true => ⟨reversedCategory C, @reversedTensor C (reversedCategory C) (reversedArrows C)⟩

end CategoryTheory.MonoidalCategory

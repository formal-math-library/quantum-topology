import Canon.CategoryTheory.Monoidal.Opposites
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Tests for `CategoryTheory.MonoidalCategory.opposite`

The three opposites are compared with Mathlib's `Cᵒᵖ`, `Cᴹᵒᵖ` and `Cᵒᵖᴹᵒᵖ`, with each other,
and computed on the words in two letters (where the tensor product is not commutative) and on
the category of types (where arrows cannot be turned around).
-/

namespace CategoryTheory.MonoidalCategory.opposite

universe v u

open Opposite MonoidalOpposite

/-- The objects of `C`, to be used with a category structure and a monoidal structure `s` on
them other than the given ones. -/
def Carrier (C : Type u) (_s : Σ' cat : Category.{v} C, @MonoidalCategory C cat) : Type u := C

instance Carrier.category (C : Type u) (s : Σ' cat : Category.{v} C, @MonoidalCategory C cat) :
    Category.{v} (Carrier C s) := s.1

instance Carrier.monoidalCategory (C : Type u)
    (s : Σ' cat : Category.{v} C, @MonoidalCategory C cat) : MonoidalCategory (Carrier C s) := s.2

section Mathlib

variable (C : Type u) [𝒞 : Category.{v} C] [ℳ : MonoidalCategory C]

/-- The comparison of `C^op` with Mathlib's opposite category: `op` on objects and on arrows. -/
def toOp : Carrier C (opposite true false C) ⥤ Cᵒᵖ where
  obj := fun X : C => op X
  map := fun {X Y : C} (f : Y ⟶ X) => f.op
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

instance toOp_monoidal : (toOp C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun (X Y Z : C) => by
        change 𝟙 (op X ⊗ op Y) ▷ op Z ≫ 𝟙 _ ≫ (α_ (op X) (op Y) (op Z)).hom =
          (α_ (op X) (op Y) (op Z)).hom ≫ op X ◁ 𝟙 (op Y ⊗ op Z) ≫ 𝟙 _
        simp
      left_unitality := fun (X : C) => by
        change (λ_ (op X)).hom = 𝟙 (𝟙_ Cᵒᵖ) ▷ op X ≫ 𝟙 _ ≫ (λ_ (op X)).hom
        simp
      right_unitality := fun (X : C) => by
        change (ρ_ (op X)).hom = op X ◁ 𝟙 (𝟙_ Cᵒᵖ) ≫ 𝟙 _ ≫ (ρ_ (op X)).hom
        simp }

/-- `C^op` is Mathlib's opposite category: the comparison functor is bijective on arrows. -/
theorem toOp_map_bijective (X Y : Carrier C (opposite true false C)) :
    Function.Bijective ((toOp C).map (X := X) (Y := Y)) :=
  ⟨fun _ _ h => Quiver.Hom.op_inj h, fun g => ⟨g.unop, rfl⟩⟩

/-- `C^op` has Mathlib's monoidal structure on the opposite category: the comparison functor is
monoidal with identity structure maps. -/
theorem toOp_μ (X Y : Carrier C (opposite true false C)) :
    Functor.LaxMonoidal.μ (toOp C) X Y = 𝟙 _ ∧ Functor.LaxMonoidal.ε (toOp C) = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- The comparison of `C^mp` with Mathlib's monoidal opposite: `mop` on objects and on
arrows. -/
def toMop : Carrier C (opposite false true C) ⥤ Cᴹᵒᵖ where
  obj := fun X : C => mop X
  map := fun {X Y : C} (f : X ⟶ Y) => f.mop
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

instance toMop_monoidal : (toMop C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun (X Y Z : C) => by
        change 𝟙 (mop X ⊗ mop Y) ▷ mop Z ≫ 𝟙 _ ≫ (α_ (mop X) (mop Y) (mop Z)).hom =
          (α_ (mop X) (mop Y) (mop Z)).hom ≫ mop X ◁ 𝟙 (mop Y ⊗ mop Z) ≫ 𝟙 _
        simp
      left_unitality := fun (X : C) => by
        change (λ_ (mop X)).hom = 𝟙 (𝟙_ Cᴹᵒᵖ) ▷ mop X ≫ 𝟙 _ ≫ (λ_ (mop X)).hom
        simp
      right_unitality := fun (X : C) => by
        change (ρ_ (mop X)).hom = mop X ◁ 𝟙 (𝟙_ Cᴹᵒᵖ) ≫ 𝟙 _ ≫ (ρ_ (mop X)).hom
        simp }

/-- `C^mp` is Mathlib's monoidal opposite: the comparison functor is bijective on arrows. -/
theorem toMop_map_bijective (X Y : Carrier C (opposite false true C)) :
    Function.Bijective ((toMop C).map (X := X) (Y := Y)) :=
  ⟨fun _ _ h => Quiver.Hom.mop_inj h, fun g => ⟨g.unmop, rfl⟩⟩

/-- `C^mp` has the monoidal structure of Mathlib's monoidal opposite: the comparison functor is
monoidal with identity structure maps. -/
theorem toMop_μ (X Y : Carrier C (opposite false true C)) :
    Functor.LaxMonoidal.μ (toMop C) X Y = 𝟙 _ ∧ Functor.LaxMonoidal.ε (toMop C) = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- The comparison of `C^mop` with Mathlib's monoidal opposite of the opposite category. -/
def toMopOp : Carrier C (opposite true true C) ⥤ Cᵒᵖᴹᵒᵖ where
  obj := fun X : C => mop (op X)
  map := fun {X Y : C} (f : Y ⟶ X) => f.op.mop
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

instance toMopOp_monoidal : (toMopOp C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun (X Y Z : C) => by
        change 𝟙 (mop (op X) ⊗ mop (op Y)) ▷ mop (op Z) ≫ 𝟙 _ ≫
            (α_ (mop (op X)) (mop (op Y)) (mop (op Z))).hom =
          (α_ (mop (op X)) (mop (op Y)) (mop (op Z))).hom ≫
            mop (op X) ◁ 𝟙 (mop (op Y) ⊗ mop (op Z)) ≫ 𝟙 _
        simp
      left_unitality := fun (X : C) => by
        change (λ_ (mop (op X))).hom =
          𝟙 (𝟙_ Cᵒᵖᴹᵒᵖ) ▷ mop (op X) ≫ 𝟙 _ ≫ (λ_ (mop (op X))).hom
        simp
      right_unitality := fun (X : C) => by
        change (ρ_ (mop (op X))).hom =
          mop (op X) ◁ 𝟙 (𝟙_ Cᵒᵖᴹᵒᵖ) ≫ 𝟙 _ ≫ (ρ_ (mop (op X))).hom
        simp }

/-- `C^mop` is Mathlib's `Cᵒᵖᴹᵒᵖ`: the comparison functor is bijective on arrows. -/
theorem toMopOp_map_bijective (X Y : Carrier C (opposite true true C)) :
    Function.Bijective ((toMopOp C).map (X := X) (Y := Y)) :=
  ⟨fun _ _ h => Quiver.Hom.op_inj (Quiver.Hom.mop_inj h), fun g => ⟨g.unmop.unop, rfl⟩⟩

/-- `C^mop` has the monoidal structure of Mathlib's `Cᵒᵖᴹᵒᵖ`: the comparison functor is
monoidal with identity structure maps. -/
theorem toMopOp_μ (X Y : Carrier C (opposite true true C)) :
    Functor.LaxMonoidal.μ (toMopOp C) X Y = 𝟙 _ ∧ Functor.LaxMonoidal.ε (toMopOp C) = 𝟙 _ :=
  ⟨rfl, rfl⟩

end Mathlib

section Relations

variable (C : Type u) [𝒞 : Category.{v} C] [ℳ : MonoidalCategory C]

/-- Reversing neither the composition nor the tensor product gives back `C`. -/
theorem false_false : opposite false false C = ⟨𝒞, ℳ⟩ :=
  rfl

/-- `(C^op)^op` is `C`. -/
theorem op_op :
    @opposite true false C (opposite true false C).1 (opposite true false C).2 = ⟨𝒞, ℳ⟩ :=
  rfl

/-- `(C^mp)^mp` is `C`. -/
theorem mp_mp :
    @opposite false true C (opposite false true C).1 (opposite false true C).2 = ⟨𝒞, ℳ⟩ :=
  rfl

/-- `(C^mop)^mop` is `C`. -/
theorem mop_mop :
    @opposite true true C (opposite true true C).1 (opposite true true C).2 = ⟨𝒞, ℳ⟩ :=
  rfl

/-- `(C^op)^mp` is `C^mop`. -/
theorem mp_op :
    @opposite false true C (opposite true false C).1 (opposite true false C).2 =
      opposite true true C :=
  rfl

/-- `(C^mp)^op` is `C^mop`. -/
theorem op_mp :
    @opposite true false C (opposite false true C).1 (opposite false true C).2 =
      opposite true true C :=
  rfl

/-- In `C^op` and in `C^mop` an arrow from `X` to `Y` is an arrow of `C` from `Y` to `X`; in
`C^mp` it is an arrow of `C` from `X` to `Y`. -/
theorem hom_eq (X Y : C) :
    @Quiver.Hom C (opposite true false C).1.toQuiver X Y = (Y ⟶ X) ∧
      @Quiver.Hom C (opposite true true C).1.toQuiver X Y = (Y ⟶ X) ∧
      @Quiver.Hom C (opposite false true C).1.toQuiver X Y = (X ⟶ Y) :=
  ⟨rfl, rfl, rfl⟩

/-- The tensor product keeps its order in `C^op` and is swapped in `C^mp` and in `C^mop`. -/
theorem tensorObj_eq (X Y : C) :
    @tensorObj C (opposite true false C).1 (opposite true false C).2.toMonoidalCategoryStruct
        X Y = X ⊗ Y ∧
      @tensorObj C (opposite false true C).1 (opposite false true C).2.toMonoidalCategoryStruct
        X Y = Y ⊗ X ∧
      @tensorObj C (opposite true true C).1 (opposite true true C).2.toMonoidalCategoryStruct
        X Y = Y ⊗ X :=
  ⟨rfl, rfl, rfl⟩

/-- The associator of `C^mp` is the inverse associator of `C` with its arguments reversed. -/
theorem mp_associator (X Y Z : C) :
    @associator C (opposite false true C).1 (opposite false true C).2.toMonoidalCategoryStruct
      X Y Z = (α_ Z Y X).symm :=
  rfl

/-- The unit constraints of `C^mp` are those of `C`, exchanged. -/
theorem mp_unitors (X : C) :
    @leftUnitor C (opposite false true C).1 (opposite false true C).2.toMonoidalCategoryStruct
        X = ρ_ X ∧
      @rightUnitor C (opposite false true C).1 (opposite false true C).2.toMonoidalCategoryStruct
        X = λ_ X :=
  ⟨rfl, rfl⟩

end Relations

section Words

/-- In `C^mp`, for `C` the words in two letters under concatenation, `a ⊗ b` is the word
`ba`. -/
theorem mp_tensorObj_word :
    @tensorObj (Discrete (FreeMonoid Bool)) (opposite false true (Discrete (FreeMonoid Bool))).1
      (opposite false true (Discrete (FreeMonoid Bool))).2.toMonoidalCategoryStruct
      (Discrete.mk (FreeMonoid.of true)) (Discrete.mk (FreeMonoid.of false)) =
      Discrete.mk (FreeMonoid.of false * FreeMonoid.of true) :=
  rfl

/-- Non-example: `C^mp` is not `C`. For the words in two letters `a ⊗ b` is not the word `ab`
any more. -/
theorem mp_tensorObj_word_ne :
    @tensorObj (Discrete (FreeMonoid Bool)) (opposite false true (Discrete (FreeMonoid Bool))).1
      (opposite false true (Discrete (FreeMonoid Bool))).2.toMonoidalCategoryStruct
      (Discrete.mk (FreeMonoid.of true)) (Discrete.mk (FreeMonoid.of false)) ≠
      Discrete.mk (FreeMonoid.of true * FreeMonoid.of false) := by
  intro h
  have h' : FreeMonoid.of false * FreeMonoid.of true = FreeMonoid.of true * FreeMonoid.of false :=
    congrArg Discrete.as h
  have h'' := congrArg FreeMonoid.toList h'
  simp at h''

/-- In `C^op`, for `C` the words in two letters, `a ⊗ b` is still the word `ab`. -/
theorem op_tensorObj_word :
    @tensorObj (Discrete (FreeMonoid Bool)) (opposite true false (Discrete (FreeMonoid Bool))).1
      (opposite true false (Discrete (FreeMonoid Bool))).2.toMonoidalCategoryStruct
      (Discrete.mk (FreeMonoid.of true)) (Discrete.mk (FreeMonoid.of false)) =
      Discrete.mk (FreeMonoid.of true * FreeMonoid.of false) :=
  rfl

/-- In `C^mop`, for `C` the words in two letters, `a ⊗ b` is the word `ba`. -/
theorem mop_tensorObj_word :
    @tensorObj (Discrete (FreeMonoid Bool)) (opposite true true (Discrete (FreeMonoid Bool))).1
      (opposite true true (Discrete (FreeMonoid Bool))).2.toMonoidalCategoryStruct
      (Discrete.mk (FreeMonoid.of true)) (Discrete.mk (FreeMonoid.of false)) =
      Discrete.mk (FreeMonoid.of false * FreeMonoid.of true) :=
  rfl

end Words

section Types

/-- In `C^op`, for `C` the category of types, there is an arrow from the one-point type to the
empty type and none back. -/
theorem op_hom_type :
    Nonempty (@Quiver.Hom Type (opposite true false Type).1.toQuiver PUnit PEmpty) ∧
      IsEmpty (@Quiver.Hom Type (opposite true false Type).1.toQuiver PEmpty PUnit) :=
  ⟨⟨TypeCat.ofHom PEmpty.elim⟩, ⟨fun f => PEmpty.elim ((show PUnit ⟶ PEmpty from f) PUnit.unit)⟩⟩

/-- In `C^mp`, for `C` the category of types, the arrows keep their direction: there is one
from the empty type to the one-point type and none back. -/
theorem mp_hom_type :
    Nonempty (@Quiver.Hom Type (opposite false true Type).1.toQuiver PEmpty PUnit) ∧
      IsEmpty (@Quiver.Hom Type (opposite false true Type).1.toQuiver PUnit PEmpty) :=
  ⟨⟨TypeCat.ofHom PEmpty.elim⟩, ⟨fun f => PEmpty.elim ((show PUnit ⟶ PEmpty from f) PUnit.unit)⟩⟩

/-- In `C^mop`, for `C` the category of types, the arrows are reversed as in `C^op`. -/
theorem mop_hom_type :
    Nonempty (@Quiver.Hom Type (opposite true true Type).1.toQuiver PUnit PEmpty) ∧
      IsEmpty (@Quiver.Hom Type (opposite true true Type).1.toQuiver PEmpty PUnit) :=
  ⟨⟨TypeCat.ofHom PEmpty.elim⟩, ⟨fun f => PEmpty.elim ((show PUnit ⟶ PEmpty from f) PUnit.unit)⟩⟩

/-- In `C^op`, for `C` the category of types, the associator from `(X ⊗ Y) ⊗ Z` to
`X ⊗ (Y ⊗ Z)` is the function from `X × (Y × Z)` to `(X × Y) × Z` that regroups a triple. -/
theorem op_associator_type (X Y Z : Type) (x : X) (y : Y) (z : Z) :
    (show X × (Y × Z) ⟶ (X × Y) × Z from
      @Iso.hom Type (opposite true false Type).1 _ _
        (@associator Type (opposite true false Type).1
          (opposite true false Type).2.toMonoidalCategoryStruct X Y Z)) (x, (y, z)) =
      ((x, y), z) :=
  rfl

/-- In `C^mp`, for `C` the category of types, the associator from `(X ⊗ Y) ⊗ Z` to
`X ⊗ (Y ⊗ Z)` is the function from `Z × (Y × X)` to `(Z × Y) × X` that regroups a triple. -/
theorem mp_associator_type (X Y Z : Type) (x : X) (y : Y) (z : Z) :
    (show Z × (Y × X) ⟶ (Z × Y) × X from
      (@associator Type (opposite false true Type).1
        (opposite false true Type).2.toMonoidalCategoryStruct X Y Z).hom) (z, (y, x)) =
      ((z, y), x) :=
  rfl

/-- In `C^op`, for `C` the category of types, the left unit constraint from `𝟙 ⊗ X` to `X` is
the function from `X` to `PUnit × X` that adds the point. -/
theorem op_leftUnitor_type (X : Type) (x : X) :
    (show X ⟶ PUnit × X from
      @Iso.hom Type (opposite true false Type).1 _ _
        (@leftUnitor Type (opposite true false Type).1
          (opposite true false Type).2.toMonoidalCategoryStruct X)) x = (PUnit.unit, x) :=
  rfl

/-- In `C^mp`, for `C` the category of types, the left unit constraint from `𝟙 ⊗ X` to `X` is
the function from `X × PUnit` to `X` that forgets the point. -/
theorem mp_leftUnitor_type (X : Type) (x : X) :
    (show X × PUnit ⟶ X from
      (@leftUnitor Type (opposite false true Type).1
        (opposite false true Type).2.toMonoidalCategoryStruct X).hom) (x, PUnit.unit) = x :=
  rfl

/-- In `C^op`, for `C` the category of types, whiskering an arrow from `Y₁` to `Y₂` (a function
`f` from `Y₂` to `Y₁`) on the left by `X` is the function from `X × Y₂` to `X × Y₁` applying
`f` to the second entry. -/
theorem op_whiskerLeft_type (X : Type) {Y₁ Y₂ : Type} (f : Y₂ → Y₁) (x : X) (y : Y₂) :
    (show X × Y₂ ⟶ X × Y₁ from
      @whiskerLeft Type (opposite true false Type).1
        (opposite true false Type).2.toMonoidalCategoryStruct X Y₁ Y₂ (TypeCat.ofHom f))
      (x, y) = (x, f y) :=
  rfl

/-- In `C^mp`, for `C` the category of types, whiskering an arrow `f` from `Y₁` to `Y₂` on the
left by `X` is the function from `Y₁ × X` to `Y₂ × X` applying `f` to the first entry. -/
theorem mp_whiskerLeft_type (X : Type) {Y₁ Y₂ : Type} (f : Y₁ → Y₂) (x : X) (y : Y₁) :
    (show Y₁ × X ⟶ Y₂ × X from
      @whiskerLeft Type (opposite false true Type).1
        (opposite false true Type).2.toMonoidalCategoryStruct X Y₁ Y₂ (TypeCat.ofHom f))
      (y, x) = (f y, x) :=
  rfl

end Types

end CategoryTheory.MonoidalCategory.opposite

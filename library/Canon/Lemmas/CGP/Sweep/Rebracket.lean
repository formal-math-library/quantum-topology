/-
Rebracketings of rows in the category of ribbon graphs.
-/
import Canon.Lemmas.CGP.Sweep.Isotopy
import Canon.Lemmas.RibbonDiagram.Sweep.Events
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Rebracketings of rows

Two rows with the same signed colours are joined by a rebracketing, and any two rebracketings
between the same rows are equal; so are their classes in the category of ribbon graphs.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

open LinkPicture

section Free

variable {C : Type u}

/-- The signed colours of a flat row. -/
theorem letters_flatRow : ∀ r : List (C × Bool), letters (flatRow r) = r
  | [] => rfl
  | x :: r => congrArg (x :: ·) (letters_flatRow r)

/-- The flat row of two lists one after the other is the tensor product of their flat rows, up
to rebracketing. -/
def flatRowAppendIso : (k m : List (C × Bool)) → (flatRow (k ++ m) ≅ flatRow k ⊗ flatRow m)
  | [], m => (λ_ (flatRow m)).symm
  | x :: k, m =>
    whiskerLeftIso (FreeMonoidalCategory.of x) (flatRowAppendIso k m) ≪≫
      (α_ (FreeMonoidalCategory.of x) (flatRow k) (flatRow m)).symm

/-- Every row is the flat row of its signed colours, up to rebracketing. -/
def flatRowLettersIso : (X : FreeMonoidalCategory (C × Bool)) → (X ≅ flatRow (letters X))
  | FreeMonoidalCategory.of x => (ρ_ (FreeMonoidalCategory.of x)).symm
  | FreeMonoidalCategory.unit => Iso.refl _
  | FreeMonoidalCategory.tensor X Y =>
    tensorIso (flatRowLettersIso X) (flatRowLettersIso Y) ≪≫
      (flatRowAppendIso (letters X) (letters Y)).symm

/-- Rows with the same signed colours are joined by a rebracketing. -/
theorem nonempty_hom_of_letters_eq {A B : FreeMonoidalCategory (C × Bool)}
    (h : letters A = letters B) : Nonempty (A ⟶ B) :=
  ⟨(flatRowLettersIso A).hom ≫ eqToHom (congrArg flatRow h) ≫ (flatRowLettersIso B).inv⟩

end Free

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Row

/-- A morphism of the category of ribbon graphs is a rebracketing: it is built from the classes
of the rebracketings of rows, the identities, the associators and the unitors by composition and
by tensoring with a row on either side.  Every rebracketing is the class of a rebracketing of
rows (`RibbonDiagramB.Row.IsStruct.exists_eq_ofStruct`). -/
inductive IsStruct : {X Y : Row C} → (X ⟶ Y) → Prop
  | id (X : Row C) : IsStruct (𝟙 X)
  | ofStruct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) : IsStruct (Row.ofStruct s)
  | associator_hom (X Y Z : Row C) : IsStruct (α_ X Y Z).hom
  | associator_inv (X Y Z : Row C) : IsStruct (α_ X Y Z).inv
  | leftUnitor_hom (X : Row C) : IsStruct (λ_ X).hom
  | leftUnitor_inv (X : Row C) : IsStruct (λ_ X).inv
  | rightUnitor_hom (X : Row C) : IsStruct (ρ_ X).hom
  | rightUnitor_inv (X : Row C) : IsStruct (ρ_ X).inv
  | eqToHom {X Y : Row C} (h : X = Y) : IsStruct (CategoryTheory.eqToHom h)
  | comp {X Y Z : Row C} {a : X ⟶ Y} {b : Y ⟶ Z} (ha : IsStruct a) (hb : IsStruct b) :
      IsStruct (a ≫ b)
  | whiskerRight {X Y : Row C} {a : X ⟶ Y} (ha : IsStruct a) (Z : Row C) : IsStruct (a ▷ Z)
  | whiskerLeft (Z : Row C) {X Y : Row C} {a : X ⟶ Y} (ha : IsStruct a) : IsStruct (Z ◁ a)

namespace IsStruct

/-- A rebracketing is the class of a rebracketing of rows. -/
theorem exists_eq_ofStruct {X Y : Row C} {a : X ⟶ Y} (ha : IsStruct a) :
    ∃ s : @Quiver.Hom (FreeMonoidalCategory (C × Bool)) _ X Y, a = Row.ofStruct s := by
  induction ha with
  | id X => exact ⟨𝟙 _, (ofStruct_id X).symm⟩
  | ofStruct s => exact ⟨s, rfl⟩
  | associator_hom X Y Z =>
    exact ⟨(@MonoidalCategoryStruct.associator (FreeMonoidalCategory (C × Bool)) _ _ X Y Z).hom,
      rfl⟩
  | associator_inv X Y Z =>
    exact ⟨(@MonoidalCategoryStruct.associator (FreeMonoidalCategory (C × Bool)) _ _ X Y Z).inv,
      rfl⟩
  | leftUnitor_hom X =>
    exact ⟨(@MonoidalCategoryStruct.leftUnitor (FreeMonoidalCategory (C × Bool)) _ _ X).hom, rfl⟩
  | leftUnitor_inv X =>
    exact ⟨(@MonoidalCategoryStruct.leftUnitor (FreeMonoidalCategory (C × Bool)) _ _ X).inv, rfl⟩
  | rightUnitor_hom X =>
    exact ⟨(@MonoidalCategoryStruct.rightUnitor (FreeMonoidalCategory (C × Bool)) _ _ X).hom,
      rfl⟩
  | rightUnitor_inv X =>
    exact ⟨(@MonoidalCategoryStruct.rightUnitor (FreeMonoidalCategory (C × Bool)) _ _ X).inv,
      rfl⟩
  | eqToHom h =>
    subst h
    exact ⟨𝟙 _, (ofStruct_id _).symm⟩
  | comp _ _ iha ihb =>
    obtain ⟨s, rfl⟩ := iha
    obtain ⟨t, rfl⟩ := ihb
    exact ⟨s ≫ t, (ofStruct_comp s t).symm⟩
  | whiskerRight _ Z iha =>
    obtain ⟨s, rfl⟩ := iha
    exact ⟨s ▷ Z, (ofStruct_whiskerRight s Z).symm⟩
  | whiskerLeft Z _ iha =>
    obtain ⟨s, rfl⟩ := iha
    exact ⟨@MonoidalCategoryStruct.whiskerLeft (FreeMonoidalCategory (C × Bool)) _ _ Z _ _ s,
      (ofStruct_whiskerLeft Z s).symm⟩

/-- Two rebracketings between the same rows are equal. -/
theorem eq {X Y : Row C} {a b : X ⟶ Y} (ha : IsStruct a) (hb : IsStruct b) : a = b := by
  obtain ⟨s, rfl⟩ := ha.exists_eq_ofStruct
  obtain ⟨t, rfl⟩ := hb.exists_eq_ofStruct
  exact congrArg _ (@Subsingleton.elim _ (FreeMonoidalCategory.subsingleton_hom _ _) s t)

/-- A rebracketing has an inverse, which is a rebracketing. -/
theorem exists_inv {X Y : Row C} {a : X ⟶ Y} (ha : IsStruct a) :
    ∃ b : Y ⟶ X, IsStruct b ∧ a ≫ b = 𝟙 X ∧ b ≫ a = 𝟙 Y := by
  obtain ⟨s, rfl⟩ := ha.exists_eq_ofStruct
  refine ⟨Row.ofStruct (@Groupoid.inv (FreeMonoidalCategory (C × Bool)) _ _ _ s), ofStruct _,
    ?_, ?_⟩
  · exact eq (comp (ofStruct _) (ofStruct _)) (id _)
  · exact eq (comp (ofStruct _) (ofStruct _)) (id _)

/-- Rows with the same signed colours are joined by a rebracketing. -/
theorem exists_of_letters_eq {X Y : Row C} (h : letters X = letters Y) :
    ∃ a : X ⟶ Y, IsStruct a := by
  obtain ⟨s⟩ := nonempty_hom_of_letters_eq h
  exact ⟨Row.ofStruct s, ofStruct s⟩

end IsStruct

end Row

end RibbonDiagramB

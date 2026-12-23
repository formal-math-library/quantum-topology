/-
Quotients of braided monoidal categories by relations compatible with the tensor product.
-/
import Canon.CategoryTheory.Monoidal.WhiskerStable
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# Quotients of monoidal categories

A relation on the morphisms of a monoidal category that is stable under whiskering on both sides
has a monoidal quotient category, braided when the category is, and the quotient functor is
monoidal and braided.  These are definitions rather than instances; a category defined as such
a quotient declares them as its structure.

## Main definitions

* `CategoryTheory.Quotient.monoidalCategory`, `CategoryTheory.Quotient.braidedCategory`: the
  structures on the quotient.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Quotient

variable (r : HomRel C) [HomRel.IsStableUnderWhisker r]

theorem map_whiskerLeft_congr (Z : C) {X Y : C} {f g : X ⟶ Y} (h : HomRel.CompClosure r f g) :
    (functor r).map (Z ◁ f) = (functor r).map (Z ◁ g) := by
  obtain ⟨a, b, u, m, m', w, h⟩ := h
  simp only [MonoidalCategory.whiskerLeft_comp, Functor.map_comp]
  rw [Quotient.sound r (HomRel.IsStableUnderWhisker.whiskerLeft Z h)]

theorem map_whiskerRight_congr (Z : C) {X Y : C} {f g : X ⟶ Y} (h : HomRel.CompClosure r f g) :
    (functor r).map (f ▷ Z) = (functor r).map (g ▷ Z) := by
  obtain ⟨a, b, u, m, m', w, h⟩ := h
  simp only [MonoidalCategory.comp_whiskerRight, Functor.map_comp]
  rw [Quotient.sound r (HomRel.IsStableUnderWhisker.whiskerRight Z h)]

/-- The tensor product of the quotient: that of representatives. -/
abbrev monoidalStruct : MonoidalCategoryStruct (Quotient r) where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  whiskerLeft X _ _ f :=
    Quot.liftOn f (fun f => (functor r).map (X.as ◁ f)) fun _ _ h =>
      map_whiskerLeft_congr r X.as h
  whiskerRight f Y :=
    Quot.liftOn f (fun f => (functor r).map (f ▷ Y.as)) fun _ _ h =>
      map_whiskerRight_congr r Y.as h
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := (functor r).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (functor r).mapIso (λ_ X.as)
  rightUnitor X := (functor r).mapIso (ρ_ X.as)

/-- The monoidal structure of the quotient. -/
@[implicit_reducible]
def monoidalCategory : MonoidalCategory (Quotient r) :=
  letI := monoidalStruct r
  { tensorHom_def := fun _ _ => rfl
    id_tensorHom_id := fun X₁ X₂ => by
      exact (((functor r).map_comp _ _).symm.trans (congrArg (functor r).map (by simp))).trans
        ((functor r).map_id _)
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      obtain ⟨f₁, rfl⟩ := Quot.exists_rep f₁
      obtain ⟨f₂, rfl⟩ := Quot.exists_rep f₂
      obtain ⟨g₁, rfl⟩ := Quot.exists_rep g₁
      obtain ⟨g₂, rfl⟩ := Quot.exists_rep g₂
      exact congrArg (functor r).map (by simp [whisker_exchange_assoc])
    whiskerLeft_id := fun X Y =>
      (congrArg (functor r).map (MonoidalCategory.whiskerLeft_id _ _)).trans
        ((functor r).map_id _)
    id_whiskerRight := fun X Y =>
      (congrArg (functor r).map (MonoidalCategory.id_whiskerRight _ _)).trans
        ((functor r).map_id _)
    associator_naturality := fun f₁ f₂ f₃ => by
      obtain ⟨f₁, rfl⟩ := Quot.exists_rep f₁
      obtain ⟨f₂, rfl⟩ := Quot.exists_rep f₂
      obtain ⟨f₃, rfl⟩ := Quot.exists_rep f₃
      have h := associator_naturality f₁ f₂ f₃
      simp only [MonoidalCategory.tensorHom_def] at h
      exact congrArg (functor r).map h
    leftUnitor_naturality := fun f => by
      obtain ⟨f, rfl⟩ := Quot.exists_rep f
      exact congrArg (functor r).map (leftUnitor_naturality f)
    rightUnitor_naturality := fun f => by
      obtain ⟨f, rfl⟩ := Quot.exists_rep f
      exact congrArg (functor r).map (rightUnitor_naturality f)
    pentagon := fun _ _ _ _ => congrArg (functor r).map (pentagon _ _ _ _)
    triangle := fun _ _ => congrArg (functor r).map (triangle _ _) }

attribute [local instance] monoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- The quotient functor is monoidal. -/
@[implicit_reducible]
def functorMonoidal : (functor r).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
        rfl
      left_unitality := fun X => by
        simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
        rfl
      right_unitality := fun X => by
        simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        rfl }

attribute [local instance] functorMonoidal

variable [BraidedCategory C]

/-- The braiding of the quotient: that of representatives. -/
@[implicit_reducible]
def braidedCategory : BraidedCategory (Quotient r) where
  braiding X Y := (functor r).mapIso (β_ X.as Y.as)
  braiding_naturality_right X {Y Z} f := by
    obtain ⟨f, rfl⟩ := Quot.exists_rep f
    exact congrArg (functor r).map (BraidedCategory.braiding_naturality_right X.as f)
  braiding_naturality_left {X Y} f Z := by
    obtain ⟨f, rfl⟩ := Quot.exists_rep f
    exact congrArg (functor r).map (BraidedCategory.braiding_naturality_left f Z.as)
  hexagon_forward X Y Z := congrArg (functor r).map (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse X Y Z := congrArg (functor r).map (BraidedCategory.hexagon_reverse _ _ _)

attribute [local instance] braidedCategory

/-- The quotient functor is braided. -/
@[implicit_reducible]
def functorBraided : (functor r).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (functor r).map _ = (functor r).map _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

end Quotient

end CategoryTheory

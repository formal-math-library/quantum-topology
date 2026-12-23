import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Pseudofunctors times a scalar

A scalar of a bicategory multiplies all its 2-morphisms, like a unit of the ground ring. If the
comparisons of composites of a pseudofunctor are multiplied by a scalar and those of identities are
divided by it, the laws of a pseudofunctor still hold.
-/

noncomputable section

open CategoryTheory Bicategory

namespace AdditionalLemmas

/-- A scalar of a bicategory: an automorphism of every 1-morphism that commutes with all 2-morphisms
and may be moved past compositions, like a number by which 2-morphisms are multiplied. -/
@[ext]
structure BicategoryScalar (D : Type*) [Bicategory D] where
  /-- The automorphism of a 1-morphism. -/
  app {a b : D} (f : a ⟶ b) : f ≅ f
  naturality {a b : D} {f g : a ⟶ b} (η : f ⟶ g) : η ≫ (app g).hom = (app f).hom ≫ η
  whiskerRight {a b c : D} (f : a ⟶ b) (g : b ⟶ c) : (app f).hom ▷ g = (app (f ≫ g)).hom
  whiskerLeft {a b c : D} (f : a ⟶ b) (g : b ⟶ c) : f ◁ (app g).hom = (app (f ≫ g)).hom

namespace BicategoryScalar

variable {B : Type*} [Bicategory B] {D : Type*} [Bicategory D]

/-- The scalar that changes nothing. -/
def one : BicategoryScalar D where
  app f := Iso.refl f
  naturality η := (Category.comp_id η).trans (Category.id_comp η).symm
  whiskerRight := id_whiskerRight
  whiskerLeft := whiskerLeft_id

instance : Inhabited (BicategoryScalar D) := ⟨one⟩

variable (s : BicategoryScalar D)

/-- A scalar before a 2-morphism and its inverse after it cancel. -/
theorem cancel {a b : D} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (s.app f).hom ≫ η ≫ (s.app g).inv ≫ θ = η ≫ θ := by
  rw [← Category.assoc, ← s.naturality, Category.assoc, Iso.hom_inv_id_assoc]

theorem inv_whiskerRight {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    (s.app f).inv ▷ g = (s.app (f ≫ g)).inv :=
  congrArg Iso.inv (Iso.ext (s.whiskerRight f g) : whiskerRightIso (s.app f) g = s.app (f ≫ g))

theorem inv_whiskerLeft {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    f ◁ (s.app g).inv = (s.app (f ≫ g)).inv :=
  congrArg Iso.inv (Iso.ext (s.whiskerLeft f g) : whiskerLeftIso f (s.app g) = s.app (f ≫ g))

/-- The pseudofunctor with the values of `F` whose comparisons of composites are multiplied by the
scalar. -/
def scaled (F : B ⥤ᵖ D) : B ⥤ᵖ D where
  toPrelaxFunctor := F.toPrelaxFunctor
  mapId a := F.mapId a ≪≫ (s.app _).symm
  mapComp f g := F.mapComp f g ≪≫ s.app _
  map₂_whisker_left f g h η := by simp [s.cancel]
  map₂_whisker_right η h := by simp [s.cancel]
  map₂_associator f g h := by
    simpa [s.cancel, s.whiskerRight, s.inv_whiskerLeft] using
      (s.cancel ((F.mapComp f g).hom ▷ F.map h ≫ (α_ _ _ _).hom ≫ F.map f ◁ (F.mapComp g h).inv)
        (F.mapComp f (g ≫ h)).inv).symm
  map₂_left_unitor f := by simp [s.cancel, s.inv_whiskerRight]
  map₂_right_unitor f := by simp [s.cancel, s.inv_whiskerLeft]

end BicategoryScalar

end AdditionalLemmas

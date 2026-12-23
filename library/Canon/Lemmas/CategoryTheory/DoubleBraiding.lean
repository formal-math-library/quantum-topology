import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The double braiding as a monoidal structure on the identity functor

In a braided monoidal category the braiding followed by the braiding back is a monoidal structure on
the identity functor, and with it this functor is braided.  An automorphism of the identity functor
is a twist exactly when it is a monoidal transformation from the identity with its usual monoidal
structure to the identity with this one.

## Main definitions

* `TensorCat.doubleBraiding C`: the identity functor with the double braiding.

## Main results

* `TensorCat.isMonoidal_doubleBraiding_iff`: the monoidal transformations are the twists.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of three objects does not depend on their bracketing. -/
theorem doubleBraiding_associativity (X Y Z : C) :
    (β_ X Y ≪≫ β_ Y X).hom ▷ Z ≫ (β_ (X ⊗ Y) Z ≪≫ β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (β_ Y Z ≪≫ β_ Z Y).hom ≫ (β_ X (Y ⊗ Z) ≪≫ β_ (Y ⊗ Z) X).hom := by
  have h := congrArg (fun t => X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ t ≫ (α_ Y X Z).inv ≫
    (β_ Y X).hom ▷ Z ≫ (α_ X Y Z).hom)
      (BraidedCategory.braiding_naturality_left ((β_ X Z ≪≫ β_ Z X).hom) Y)
  rw [Iso.trans_hom (β_ (X ⊗ Y) Z), Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc]
  simpa using h

end

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The identity functor of a braided monoidal category with the double braiding
`X ⊗ Y ⟶ Y ⊗ X ⟶ X ⊗ Y` as its monoidal structure.  When the category has duals this is the double
dual functor: the Drinfeld morphisms `X ≅ X^**` compare the two monoidal structures, by
`TensorCat.monodromy_comp_drinfeldMorphism_tensor`. -/
def doubleBraiding : C ⥤ C :=
  𝟭 C

/-- The double braiding is a monoidal structure. -/
def doubleBraiding.coreMonoidal : (doubleBraiding C).CoreMonoidal where
  εIso := Iso.refl (𝟙_ C)
  μIso X Y := (β_ X Y ≪≫ β_ Y X : X ⊗ Y ≅ X ⊗ Y)
  μIso_hom_natural_left {X Y} f Z :=
    show f ▷ Z ≫ (β_ Y Z ≪≫ β_ Z Y).hom = (β_ X Z ≪≫ β_ Z X).hom ≫ f ▷ Z by simp
  μIso_hom_natural_right {X Y} Z f :=
    show Z ◁ f ≫ (β_ Z Y ≪≫ β_ Y Z).hom = (β_ Z X ≪≫ β_ X Z).hom ≫ Z ◁ f by simp
  associativity := doubleBraiding_associativity
  left_unitality X := show (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫
    (β_ (𝟙_ C) X ≪≫ β_ X (𝟙_ C)).hom ≫ (λ_ X).hom by simp
  right_unitality X := show (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫
    (β_ X (𝟙_ C) ≪≫ β_ (𝟙_ C) X).hom ≫ (ρ_ X).hom by simp

/-- With the double braiding the identity functor is braided. -/
instance : (doubleBraiding C).Braided where
  __ := (doubleBraiding.coreMonoidal C).toMonoidal
  braided X Y := show (β_ X Y ≪≫ β_ Y X).hom ≫ (β_ X Y).hom =
    (β_ X Y).hom ≫ (β_ Y X ≪≫ β_ X Y).hom by simp

variable {C}

/-- **An automorphism of the identity functor is a twist exactly when it is monoidal** from the
identity functor to the identity functor with the double braiding. -/
theorem isMonoidal_doubleBraiding_iff (θ : 𝟭 C ≅ 𝟭 C) :
    NatTrans.IsMonoidal (F₁ := 𝟭 C) (F₂ := doubleBraiding C) θ.hom ↔ IsTwist θ := by
  have h : ∀ {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y), (f ⊗ₘ g) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (f ⊗ₘ g) := fun f g => by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
  refine ⟨fun hθ X Y => ?_, fun hθ => ⟨?_, fun X Y => ?_⟩⟩
  · exact (Category.id_comp _).symm.trans ((hθ.tensor X Y).trans (h _ _))
  · exact (Category.id_comp _).trans hθ.app_unit
  · exact (Category.id_comp _).trans ((hθ X Y).trans (h _ _).symm)

end TensorCat

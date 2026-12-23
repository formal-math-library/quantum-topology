/-
Inverting half-braidings is a monoidal equivalence that reverses the braiding.
-/
import Canon.Lemmas.CategoryTheory.RightCenter

/-!
# The equivalence of the two centres

`CategoryTheory.Center.leftToRight`, which inverts half-braidings, is a monoidal equivalence from
the centre to the centre of right half-braidings, and carries the inverse braiding to the
braiding (EGNO, Exercise 7.13.5).

## Main definitions

* `CategoryTheory.Center.leftRightEquivalence`: the equivalence.

## Main results

* `CategoryTheory.Center.leftToRight_μ`: its tensorators lie over identities.
* `CategoryTheory.Center.leftToRight_braiding`: it reverses the braiding.
-/

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory MonoidalOpposite Functor.LaxMonoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Inverting half-braidings, as an equivalence of the centres. -/
@[simps! functor inverse]
def leftRightEquivalence : Center C ≌ (Center Cᴹᵒᵖ)ᴹᵒᵖ :=
  Equivalence.mk (leftToRight C) (rightToLeft C) (eqToIso (leftToRight_rightToLeft C).symm)
    (eqToIso (rightToLeft_leftToRight C))

/-- An isomorphism in the centre over an identity. -/
@[simps]
def isoOfId {D : Type u} [Category.{v} D] [MonoidalCategory D] {X : D} (b c : HalfBraiding X)
    (h : ∀ U, (b.β U).hom = (c.β U).hom) :
    @Iso (Center D) _ ⟨X, b⟩ ⟨X, c⟩ where
  hom := { f := 𝟙 X, comm := fun U => by simp [h U] }
  inv := { f := 𝟙 X, comm := fun U => by simp [h U] }
  hom_inv_id := Center.ext _ _ (Category.comp_id _)
  inv_hom_id := Center.ext _ _ (Category.comp_id _)

/-- The inverse of a tensor product of half-braidings, seen in the monoidal opposite, is the
tensor product of their inverses. -/
theorem toRight_tensor (X Y : Center C) (U : Cᴹᵒᵖ) :
    ((X ⊗ Y).2.toRight.β U).hom =
      ((((leftToRight C).obj X ⊗ (leftToRight C).obj Y).unmop).2.β U).hom :=
  Quiver.Hom.unmop_inj (by
    change ((X ⊗ Y).2.β U.unmop).inv =
      (_ ≫ _ ◁ (X.2.β U.unmop).inv.mop ≫ _ ≫ _ ≫ _ : _ ⟶ _).unmop
    dsimp [leftToRight]
    simp
    rfl)

/-- The tensorator of the inversion of half-braidings. -/
def leftToRightμ (X Y : Center C) :
    (leftToRight C).obj X ⊗ (leftToRight C).obj Y ≅ (leftToRight C).obj (X ⊗ Y) :=
  (isoOfId _ _ fun U => (toRight_tensor C X Y U).symm).mop

/-- Inverting half-braidings is monoidal. -/
def leftToRightCore : (leftToRight C).CoreMonoidal where
  εIso := (isoOfId _ _ fun U => Quiver.Hom.unmop_inj (by
    dsimp [leftToRight, HalfBraiding.toRight]
    simp
    rfl)).mop
  μIso := leftToRightμ C
  μIso_hom_natural_left {X Y} f X' := Quiver.Hom.unmop_inj <| Center.ext _ _ <|
    Quiver.Hom.unmop_inj (by
      change f.f ▷ X'.1 ≫ 𝟙 (Y.1 ⊗ X'.1) = 𝟙 (X.1 ⊗ X'.1) ≫ f.f ▷ X'.1
      simp)
  μIso_hom_natural_right {X Y} X' f := Quiver.Hom.unmop_inj <| Center.ext _ _ <|
    Quiver.Hom.unmop_inj (by
      change X'.1 ◁ f.f ≫ 𝟙 (X'.1 ⊗ Y.1) = 𝟙 (X'.1 ⊗ X.1) ≫ X'.1 ◁ f.f
      simp)
  associativity X Y Z := Quiver.Hom.unmop_inj <| Center.ext _ _ <| Quiver.Hom.unmop_inj (by
    simp only [unmop_comp, unmop_whiskerLeft, unmop_whiskerRight, unmop_hom_associator,
      comp_f, whiskerLeft_f, whiskerRight_f, associator_inv_f]
    change 𝟙 (X.1 ⊗ Y.1) ▷ Z.1 ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom =
      (α_ X.1 Y.1 Z.1).hom ≫ X.1 ◁ 𝟙 (Y.1 ⊗ Z.1) ≫ 𝟙 _
    simp)
  left_unitality X := Quiver.Hom.unmop_inj <| Center.ext _ _ <| Quiver.Hom.unmop_inj (by
    change (λ_ X.1).hom = 𝟙 (𝟙_ C) ▷ X.1 ≫ 𝟙 _ ≫ (λ_ X.1).hom
    simp)
  right_unitality X := Quiver.Hom.unmop_inj <| Center.ext _ _ <| Quiver.Hom.unmop_inj (by
    change (ρ_ X.1).hom = X.1 ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.1).hom
    simp)

/-- Inverting half-braidings is monoidal. -/
instance : (leftToRight C).Monoidal :=
  (leftToRightCore C).toMonoidal

/-- The tensorators of the inversion of half-braidings lie over identities. -/
theorem leftToRight_μ (X Y : Center C) :
    (μ (leftToRight C) X Y).unmop.f.unmop = 𝟙 (X.1 ⊗ Y.1) :=
  rfl

/-- Inverting half-braidings carries the inverse braiding to the braiding. -/
theorem leftToRight_braiding (X Y : Center C) :
    (β_ ((leftToRight C).obj X) ((leftToRight C).obj Y)).hom ≫ μ (leftToRight C) Y X ≫
      (leftToRight C).map (β_ Y X).hom = μ (leftToRight C) X Y :=
  Quiver.Hom.unmop_inj <| Center.ext _ _ <| Quiver.Hom.unmop_inj (by
    change (Y.2.β X.1).inv ≫ 𝟙 (Y.1 ⊗ X.1) ≫ (Y.2.β X.1).hom = 𝟙 (X.1 ⊗ Y.1)
    simp)

end CategoryTheory.Center

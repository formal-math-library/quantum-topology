import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe v u v₁ v₂ u₁ u₂

open CategoryTheory.MonObj

namespace CategoryTheory

open Limits MonoidalCategory MonoidalOpposite

section Covers

variable {C : Type u} [Category.{v} C]

/-- `p : P ⟶ X` is a *projective cover* of `X` in EGNO's universal sense: `P` is projective, `p`
is an epimorphism, and every epimorphism `g : Q ⟶ X` from a projective object `Q` factors as
`g = h ≫ p` through an epimorphism `h : Q ⟶ P`. Implied by the essential-epimorphism form
`CategoryTheory.IsProjectiveCover` of `Canon.RepresentationTheory.Modular.ProjectiveCover`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.6.6.
Catalogue: qt-def-projective-cover. -/
structure IsUniversalProjectiveCover {P X : C} (p : P ⟶ X) : Prop where
  /-- `P` is projective. -/
  projective : Projective P
  /-- `p` is an epimorphism. -/
  epi : Epi p
  /-- Every epimorphism from a projective object factors through `p` via an epimorphism. -/
  exists_epi_fac : ∀ {Q : C} (g : Q ⟶ X), Projective Q → Epi g →
    ∃ h : Q ⟶ P, Epi h ∧ h ≫ p = g

/-- `i : X ⟶ Q` is an *injective hull* of `X`: `Q` is injective, `i` is a monomorphism, and every
monomorphism `g : X ⟶ J` into an injective object `J` factors as `g = i ≫ h` through a
monomorphism `h : Q ⟶ J`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.6.7.
See more: Webb, A course in finite group representation theory, §8.5, unnumbered.
Catalogue: qt-def-injective-hull. -/
structure IsInjectiveHull {X Q : C} (i : X ⟶ Q) : Prop where
  /-- `Q` is injective. -/
  injective : Injective Q
  /-- `i` is a monomorphism. -/
  mono : Mono i
  /-- Every monomorphism into an injective object factors through `i` via a monomorphism. -/
  exists_mono_fac : ∀ {J : C} (g : X ⟶ J), Injective J → Mono g →
    ∃ h : Q ⟶ J, Mono h ∧ i ≫ h = g

end Covers

/-- Auxiliary: the condition of EGNO's surjective functors for any functor `F : C ⥤ D` into a
category with zero morphisms, additive or not: every simple object `Y` of `D` is a subquotient
of `F X` for some `X : C`: there are `W`, a monomorphism `W ⟶ F X` and an epimorphism `W ⟶ Y`.
EGNO say ⸤surjective⸥ of additive functors only: that is `Functor.IsAdditiveSubquotientSurjective`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.8.3 (auxiliary; the
printed notion is `Functor.IsAdditiveSubquotientSurjective`).
Catalogue: qt-def-surjective-functor-in-the-locally-finite-abelian-sense. -/
class Functor.IsSubquotientSurjective {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [HasZeroMorphisms D] (F : C ⥤ D) : Prop where
  /-- Every simple object of `D` is a subquotient of the image of some object of `C`. -/
  exists_subquotient : ∀ Y : D, Simple Y →
    ∃ (X : C) (W : D) (i : W ⟶ F.obj X) (q : W ⟶ Y), Mono i ∧ Epi q

/-- An additive functor `F : C ⥤ D` between preadditive categories is *surjective* (EGNO) if
every simple object `Y` of `D` is a subquotient of `F X` for some `X : C`: there are `W`, a
monomorphism `W ⟶ F X` and an epimorphism `W ⟶ Y`. A subquotient is read as a quotient of a
subobject; in an abelian `D` this is the same as a subobject of a quotient (not proved here).
This is weaker than essential surjectivity.
Not claimed: that `C` and `D` are locally finite abelian, as in EGNO; that is left to the
statements; these at present use the auxiliary `Functor.IsSubquotientSurjective`, on additive
functors, where the two agree.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.8.3.
Catalogue: qt-def-surjective-functor-in-the-locally-finite-abelian-sense. -/
class Functor.IsAdditiveSubquotientSurjective {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (F : C ⥤ D) [F.Additive] : Prop where
  /-- Every simple object of `D` is a subquotient of the image of some object of `C`. -/
  exists_subquotient : ∀ Y : D, Simple Y →
    ∃ (X : C) (W : D) (i : W ⟶ F.obj X) (q : W ⟶ Y), Mono i ∧ Epi q

section BaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- The free right `A`-module structure on `X ⊗ A`: `mop A` acts through
`(X ⊗ A) ⊗ A ≅ X ⊗ (A ⊗ A) ⟶ X ⊗ A`, the associator followed by `X ◁ μ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §9.10, unnumbered, prose after
Exercise 9.10.5.
Catalogue: qt-con-base-change-functor-c-c-a. -/
@[reducible]
def ModObj.baseChange (A : C) [MonObj A] (X : C) : ModObj (mop A) (X ⊗ A) where
  smul := (α_ X A A).hom ≫ X ◁ μ[A]
  one_smul := by
    change (X ⊗ A) ◁ η[A] ≫ (α_ X A A).hom ≫ X ◁ μ[A] = (ρ_ (X ⊗ A)).hom
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one,
      whiskerLeft_rightUnitor, Iso.hom_inv_id_assoc]
  mul_smul := by
    change (X ⊗ A) ◁ μ[A] ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (α_ (X ⊗ A) A A).inv ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc_flip]
    monoidal

/-- The base change functor `C ⥤ C_A`, `X ↦ X_A = X ⊗ A`, from `C` to right `A`-modules in `C`
(`Mod C (mop A)`), with `f ↦ f ▷ A`: the free right `A`-module functor.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §9.10, unnumbered, prose after
Exercise 9.10.5.
Catalogue: qt-con-base-change-functor-c-c-a. -/
def Mod.baseChange (A : C) [MonObj A] : C ⥤ Mod C (mop A) where
  obj X := { X := X ⊗ A, mod := ModObj.baseChange A X }
  map {X Y} f := Mod.Hom.mk' (f ▷ A) (by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f ▷ A =
      (f ▷ A) ▷ A ≫ (α_ Y A A).hom ≫ Y ◁ μ[A]
    rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc])
  map_id X := Mod.hom_ext _ _ (id_whiskerRight X A)
  map_comp f g := Mod.hom_ext _ _ (comp_whiskerRight f g A)

end BaseChange

end CategoryTheory

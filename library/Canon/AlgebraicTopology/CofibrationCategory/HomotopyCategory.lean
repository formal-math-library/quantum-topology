import Canon.AlgebraicTopology.CofibrationCategory.Basic
import Mathlib.CategoryTheory.Localization.Construction

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace HomotopicalAlgebra

section

variable (C : Type u₁) [Category.{v₁} C] [CategoryWithWeakEquivalences C]

/-- The homotopy category `Ho(C)` of a cofibration category `C`: the category obtained from `C`
by localizing at the weak equivalences. It has the objects of `C`, and
`(weakEquivalences C).Q : C ⥤ HoCat C` is Schwede's localization functor `γ`. Schwede's explicit
model, with morphisms `X ⟶ Y` the left-homotopy classes `[X, ωY]` into the chosen fibrant
replacement, is identified with it by his Theorem 1.15(ii) (an informal consequence).
See more: Schwede, Symmetric spectra, Ch. IV, Definition 1.12.
Catalogue: ht-def-homotopy-category-of-a-model-category. -/
abbrev HoCat := (weakEquivalences C).Localization

end

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences D] [CategoryWithCofibrations D]

/-- A functor `F : C ⥤ D` is exact if it sends weak equivalences to weak equivalences and
cofibrations to cofibrations, together with the further conditions given by the fields below.
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.3.
Catalogue: ht-def-exact-functor-2. -/
class IsExactFunctor (F : C ⥤ D) : Prop where
  /-- `F` sends weak equivalences to weak equivalences -/
  map_weakEquivalences ⦃X Y : C⦄ (f : X ⟶ Y) :
    weakEquivalences C f → weakEquivalences D (F.map f)
  /-- `F` sends cofibrations to cofibrations -/
  map_cofibrations ⦃X Y : C⦄ (f : X ⟶ Y) : cofibrations C f → cofibrations D (F.map f)
  /-- `F` sends initial objects to initial objects -/
  isInitial_obj {X : C} (hX : IsInitial X) : Nonempty (IsInitial (F.obj X))
  /-- `F` sends a pushout square along a cofibration `i` to a pushout square -/
  isPushout_map {A B A' B' : C} {i : A ⟶ B} {v : A ⟶ A'} {u : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : IsPushout i v u i') (hi : cofibrations C i) :
    IsPushout (F.map i) (F.map v) (F.map u) (F.map i')

/-- The derived functor `Ho(F) : Ho(C) ⥤ Ho(D)` of an exact functor `F`. The composite `F ⋙ γ^D`
takes weak equivalences to isomorphisms. The universal property of the localization then gives
the unique functor with `γ^C ⋙ Ho(F) = F ⋙ γ^D`.
See more: Schwede, Symmetric spectra, Ch. IV, p. 399, prose after the definition of exact functor.
Catalogue: ht-con-derived-functor-between-homotopy-categories. -/
noncomputable def HoCat.map (F : C ⥤ D) [IsExactFunctor F] :
    (weakEquivalences C).Localization ⥤ (weakEquivalences D).Localization :=
  Localization.Construction.lift (F ⋙ (weakEquivalences D).Q) fun _ _ f hf ↦
    (weakEquivalences D).Q_inverts _ (IsExactFunctor.map_weakEquivalences f hf)

/-- An exact functor `F : C ⥤ D` has the approximation property
if (App1) a morphism `α` of `C` is a weak equivalence if and only if `F.map α` is one, and (App2)
for every object `A` of `C`, every fibrant object `Z` of `D` and every `φ : F.obj A ⟶ Z` there
are a morphism `α : A ⟶ A'` of `C` and a weak equivalence `ψ : F.obj A' ⟶ Z` with
`F.map α ≫ ψ = φ`. Exactness is part of the class (`toIsExactFunctor`).
See more: Schwede, Symmetric spectra, Ch. IV, Exercise E.IV.4.
Catalogue: ht-def-approximation-property. -/
class HasApproximationProperty (F : C ⥤ D) : Prop extends IsExactFunctor F where
  /-- (App1) `F` preserves and reflects weak equivalences -/
  weakEquivalences_iff ⦃X Y : C⦄ (α : X ⟶ Y) :
    weakEquivalences C α ↔ weakEquivalences D (F.map α)
  /-- (App2) maps from `F.obj A` to a fibrant object factor through `F` up to a weak
  equivalence -/
  exists_weakEquivalence (A : C) (Z : D) (hZ : HasTrivialCofibrationExtensions Z)
    (φ : F.obj A ⟶ Z) :
    ∃ (A' : C) (α : A ⟶ A') (ψ : F.obj A' ⟶ Z), weakEquivalences D ψ ∧ F.map α ≫ ψ = φ

end HomotopicalAlgebra

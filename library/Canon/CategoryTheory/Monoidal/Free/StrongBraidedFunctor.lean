/-
Strong braided monoidal functors and their monoidal natural transformations.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The category of strong braided monoidal functors

`Fun^{⊗,sym}(F, C)`: the category of strong braided (for symmetric categories: symmetric) monoidal
functors `F ⥤ C` and monoidal natural transformations, with restriction along a functor and
precomposition with a braided functor.  The universal properties of free symmetric monoidal
categories are stated with it in `Canon.CategoryTheory.Monoidal.Free.Presentation`.

## Main definitions

* `CategoryTheory.StrongBraidedFunctor F C`: the category `Fun^{⊗,sym}(F, C)`.
* `CategoryTheory.StrongBraidedFunctor.restrict J`: `Φ ↦ J ⋙ Φ`, into the functor category.
* `CategoryTheory.StrongBraidedFunctor.precomp J`: `Φ ↦ J ⋙ Φ`, for a braided functor `J`.
* `CategoryTheory.StrongBraidedFunctor.toNatTrans θ`: the natural transformation under a morphism.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

section Symmetric

universe v u v' u' v₂ u₂

variable (F : Type u) [Category.{v} F] [MonoidalCategory F] [BraidedCategory F]
  (C : Type u') [Category.{v'} C] [MonoidalCategory C] [BraidedCategory C]

/-- `Fun^{⊗,sym}(F, C)`: symmetric (strong braided) monoidal functors `F ⥤ C` and monoidal natural
transformations, the full subcategory of lax braided functors with invertible `ε` and `μ`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 22).
See more: Schommer-Pries, The classification of two-dimensional extended topological field theories
(thesis), §2.12.2, prose (printed p. 159).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-set. -/
abbrev StrongBraidedFunctor : Type _ :=
  ObjectProperty.FullSubcategory fun Φ : LaxBraidedFunctor F C =>
    IsIso (ε Φ.toFunctor) ∧ ∀ X Y, IsIso (μ Φ.toFunctor X Y)

variable {F C}

/-- Restriction `Φ ↦ J ⋙ Φ` of symmetric monoidal functors along a functor `J : E ⥤ F`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 22).
See more: Schommer-Pries, The classification of two-dimensional extended topological field theories
(thesis), §2.12.2, prose (printed p. 159).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-set. -/
def StrongBraidedFunctor.restrict {E : Type u₂} [Category.{v₂} E] (J : E ⥤ F) :
    StrongBraidedFunctor F C ⥤ (E ⥤ C) where
  obj Φ := J ⋙ Φ.obj.toFunctor
  map θ := Functor.whiskerLeft J θ.hom.hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Precomposition with a symmetric monoidal functor `J : F₀ ⥤ F`, as a functor
`Fun^{⊗,sym}(F, C) ⥤ Fun^{⊗,sym}(F₀, C)`. See more: Carqueville–Runkel, Introductory lectures on
topological quantum field theory, §3.2, unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def StrongBraidedFunctor.precomp {F₀ : Type u₂} [Category.{v₂} F₀] [MonoidalCategory F₀]
    [BraidedCategory F₀] (J : F₀ ⥤ F) [J.Braided] :
    StrongBraidedFunctor F C ⥤ StrongBraidedFunctor F₀ C where
  obj Φ := ⟨{ toFunctor := J ⋙ Φ.obj.toFunctor, laxBraided := inferInstance }, by
    have := Φ.property.1
    refine ⟨by dsimp; infer_instance, fun X Y => ?_⟩
    have := Φ.property.2 (J.obj X) (J.obj Y)
    dsimp; infer_instance⟩
  map θ := ObjectProperty.homMk <| InducedCategory.homMk
    { hom := Functor.whiskerLeft J θ.hom.hom.hom
      isMonoidal := NatTrans.IsMonoidal.whiskerLeft (F₁ := J) θ.hom.hom.hom }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The natural transformation under a morphism of `Fun^{⊗,sym}(F, C)`; it determines the
morphism, whose only further content is that the transformation is monoidal. -/
def StrongBraidedFunctor.toNatTrans {Φ Ψ : StrongBraidedFunctor F C} (θ : Φ ⟶ Ψ) :
    Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
  θ.hom.hom.hom

/-- The transformation under a composite is the composite of the transformations. -/
@[simp]
lemma StrongBraidedFunctor.toNatTrans_comp {Φ Ψ Χ : StrongBraidedFunctor F C} (θ : Φ ⟶ Ψ)
    (θ' : Ψ ⟶ Χ) : toNatTrans (θ ≫ θ') = toNatTrans θ ≫ toNatTrans θ' :=
  rfl

end Symmetric

end CategoryTheory

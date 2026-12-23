import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w v u

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.Abelian

variable (k : Type w) [Ring k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasInjectiveResolutions C]

/-- For an object `V₀` of a `k`-linear abelian category `C` with injective resolutions, the
`i`-th right derived functor `M ↦ Ext^i(V₀, M)` of the left exact functor
`M ↦ Hom_C(V₀, M)` into `k`-modules, computed from injective resolutions of `M`. Frenkel's
`Ext^i_{ĝ,G[[t]]}(V₀, -)` is the case `C = ĝ_c-mod^{G[[t]]}`, `V₀` the vacuum module.
See more: Frenkel, *Langlands correspondence for loop groups*, §10.3.4, unnumbered, p. 323.
Catalogue: rt-not-derived-functors-ext-i-g-t. -/
noncomputable def extRightDerived (V₀ : C) (i : ℕ) : C ⥤ ModuleCat.{v} k :=
  ((linearCoyoneda k C).obj (op V₀)).rightDerived i

end CategoryTheory.Abelian

namespace CategoryTheory

variable (A : Type*) [Category A] [MonoidalCategory A] [SymmetricCategory A]
  (B : Type*) [Category B] [MonoidalCategory B] [SymmetricCategory B]

/-- A Picard (additive) functor `A ⥤ B` between symmetric monoidal categories: a functor `F`
with a natural isomorphism `F a₁ ⊗ F a₂ ≅ F (a₁ ⊗ a₂)` compatible with the associativity and
commutativity constraints. No unit isomorphism is part of the data: between Picard categories
one is induced automatically.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §3.4.6, unnumbered.
Catalogue: rt-def-picard-functor. -/
structure PicardFunctor extends A ⥤ B where
  /-- The tensor isomorphism `F a₁ ⊗ F a₂ ≅ F (a₁ ⊗ a₂)`. -/
  μIso : ∀ a₁ a₂ : A, obj a₁ ⊗ obj a₂ ≅ obj (a₁ ⊗ a₂)
  /-- Naturality of the tensor isomorphism in the first variable. -/
  μIso_hom_natural_left : ∀ {X Y : A} (f : X ⟶ Y) (X' : A),
    map f ▷ obj X' ≫ (μIso Y X').hom = (μIso X X').hom ≫ map (f ▷ X')
  /-- Naturality of the tensor isomorphism in the second variable. -/
  μIso_hom_natural_right : ∀ {X Y : A} (X' : A) (f : X ⟶ Y),
    obj X' ◁ map f ≫ (μIso X' Y).hom = (μIso X' X).hom ≫ map (X' ◁ f)
  /-- Compatibility with the associativity constraints. -/
  associativity : ∀ X Y Z : A,
    (μIso X Y).hom ▷ obj Z ≫ (μIso (X ⊗ Y) Z).hom ≫ map (α_ X Y Z).hom =
      (α_ (obj X) (obj Y) (obj Z)).hom ≫ obj X ◁ (μIso Y Z).hom ≫ (μIso X (Y ⊗ Z)).hom
  /-- Compatibility with the commutativity constraints. -/
  braided : ∀ X Y : A,
    (μIso X Y).hom ≫ map (β_ X Y).hom = (β_ (obj X) (obj Y)).hom ≫ (μIso Y X).hom

end CategoryTheory

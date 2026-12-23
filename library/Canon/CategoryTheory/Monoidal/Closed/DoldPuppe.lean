import Canon.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

universe v u v₂ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The dual of an object `X` of a closed monoidal category: the internal hom from `X` to the
unit.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §1, unnumbered (immediately
after the definition of a closed category), p. 118.
Catalogue: ht-def-dual-object-in-a-closed-monoidal-category. -/
def dual (X : C) : C := (ihom X).obj (𝟙_ C)

variable [SymmetricCategory C]

/-- The pairing `λ : F(X, Y) ∧ F(X', Y') → F(X ∧ X', Y ∧ Y')`: the adjoint of
`(X ∧ X') ∧ F(X, Y) ∧ F(X', Y') → (X ∧ F(X, Y)) ∧ (X' ∧ F(X', Y')) → Y ∧ Y'`, the middle
interchange followed by two evaluations.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §1, unnumbered (paragraph
introducing λ and its specializations), p. 118.
Catalogue: ht-con-general-pairing-and-its-specializations-and-in-a-closed-cate. -/
def pairing (X Y X' Y' : C) :
    (ihom X).obj Y ⊗ (ihom X').obj Y' ⟶ (ihom (X ⊗ X')).obj (Y ⊗ Y') :=
  curry (tensorμ X X' ((ihom X).obj Y) ((ihom X').obj Y') ≫
    ((ihom.ev X).app Y ⊗ₘ (ihom.ev X').app Y'))

/-- The specialization `ν : DX ∧ DY → D(X ∧ Y)` of `λ` at `Y = Y' = S`, followed by
`S ∧ S ≅ S`: the adjoint of `(X ∧ Y) ∧ DX ∧ DY → (X ∧ DX) ∧ (Y ∧ DY) → S ∧ S ≅ S`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §1, unnumbered (paragraph
introducing λ and its specializations), p. 118.
Catalogue: ht-con-general-pairing-and-its-specializations-and-in-a-closed-cate. -/
def dualPairing (X Y : C) :
    (ihom X).obj (𝟙_ C) ⊗ (ihom Y).obj (𝟙_ C) ⟶ (ihom (X ⊗ Y)).obj (𝟙_ C) :=
  curry ((tensorμ X Y ((ihom X).obj (𝟙_ C)) ((ihom Y).obj (𝟙_ C)) ≫
    ((ihom.ev X).app (𝟙_ C) ⊗ₘ (ihom.ev Y).app (𝟙_ C))) ≫ (λ_ (𝟙_ C)).hom)

/-- The biduality map `μ : X → DDX`, the adjoint of `DX ∧ X → X ∧ DX → S`, the symmetry
followed by evaluation (LMS's `ε : DX ∧ X → S`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §1, unnumbered (paragraph
introducing μ), p. 119.
Catalogue: ht-con-biduality-map. -/
def toBidual (X : C) : X ⟶ (ihom ((ihom X).obj (𝟙_ C))).obj (𝟙_ C) :=
  curry ((β_ ((ihom X).obj (𝟙_ C)) X).hom ≫ (ihom.ev X).app (𝟙_ C))

/-- An object `X` is *finite* (Dold–Puppe; dualizable) if there is a coevaluation
`η : S → X ∧ DX` such that `X ≅ S ∧ X → X ∧ DX ∧ X → X ∧ S ≅ X` is the identity, where the
middle map is `η ∧ 1` and the last is `1 ∧ ε` with `ε : DX ∧ X → S` the evaluation.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition 1.1, p. 119.
Catalogue: ht-def-dualizable-object-3. -/
def IsFinite (X : C) : Prop :=
  ∃ η : 𝟙_ C ⟶ X ⊗ (ihom X).obj (𝟙_ C),
    η ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ((β_ ((ihom X).obj (𝟙_ C)) X).hom ≫ (ihom.ev X).app (𝟙_ C)) =
      (λ_ X).hom ≫ (ρ_ X).inv

end MonoidalClosed

namespace Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- For a lax monoidal functor `(Φ, λ, φ)`, Dold and Puppe's condition on an object `X`: `X` is
finite and `φ : ΦX ∧ ΦY → Φ(X ∧ Y)` is an isomorphism for every object `Y`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §1, unnumbered (sentence
following Proposition 1.9), p. 122.
Catalogue: ht-def-dold-puppe-s-term-for-a-finite-object-compatible-with-a-mono. -/
structure IsStrongAtFinite (Φ : C ⥤ D) [Φ.LaxMonoidal] (X : C) : Prop where
  /-- `X` is a finite object of `C`. -/
  isFinite : MonoidalClosed.IsFinite X
  /-- `φ : ΦX ⊗ ΦY ⟶ Φ(X ⊗ Y)` is an isomorphism for every `Y`. -/
  isIso_μ (Y : C) : IsIso (μ Φ X Y)

end Functor.LaxMonoidal

end CategoryTheory

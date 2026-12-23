import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Pre-composition and post-composition with a 1-morphism

For a 1-morphism `σ : a ⟶ b` of a bicategory, the functors `σ* : (b ⟶ c) ⥤ (a ⟶ c)` and
`σ_* : (d ⟶ a) ⥤ (d ⟶ b)` between hom-categories, as a name for the pair of Mathlib's
`Bicategory.precomp` and `Bicategory.postcomp`.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The pre-composition functor `σ* : (b ⟶ c) ⥤ (a ⟶ c)` and the post-composition functor
`σ_* : (d ⟶ a) ⥤ (d ⟶ b)` of a 1-morphism `σ : a ⟶ b` of a bicategory, as a pair. The first sends
a 1-morphism `τ : b ⟶ c` to `σ ≫ τ` and a 2-morphism `θ` to the whiskering `σ ◁ θ`; the second
sends `ρ : d ⟶ a` to `ρ ≫ σ` and a 2-morphism `θ` to the whiskering `θ ▷ σ`. These are Mathlib's
`Bicategory.precomp c σ` and `Bicategory.postcomp d σ`.

See more: schommer-pries-thesis-2d-extended-tqft p.275
Convention: `σ ≫ τ` is the composite in diagrammatic order, `σ` first and then `τ`. -/
abbrev compositionFunctors {a b : B} (σ : a ⟶ b) (c d : B) :
    ((b ⟶ c) ⥤ (a ⟶ c)) × ((d ⟶ a) ⥤ (d ⟶ b)) :=
  (precomp c σ, postcomp d σ)

end CategoryTheory.Bicategory

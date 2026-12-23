import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A lax monoidal functor `(F, λ, φ)` is *strong* if its unit map `λ = ε F : 𝟙_ D ⟶ F.obj (𝟙_ C)`
and every component `φ = μ F X Y : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)` are isomorphisms.
Lewis–May–Steinberger call such a functor a *strict* monoidal functor. This is a property of the
given lax structure; the same functor with the same structure is a `Functor.Monoidal` after a
choice of inverses (`Functor.Monoidal.ofLaxMonoidal`).

See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §1, unnumbered (paragraph
preceding Proposition 1.9), p. 122.
Catalogue: ht-def-lax-monoidal-functor-2. -/
def Functor.LaxMonoidal.IsStrong (F : C ⥤ D) [F.LaxMonoidal] : Prop :=
  IsIso (ε F) ∧ ∀ X Y : C, IsIso (μ F X Y)

end CategoryTheory

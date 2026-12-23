/-
Direct sums of domain walls and indecomposable walls.
-/
import Canon.DefectTQFT.Walls.WallBicategory
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Indecomposable domain walls

* `DefectTQFT.WallLabel.IsDirectSum F F₁ F₂`: the label `F` is that of the sum of two walls.
* `DefectTQFT.WallLabel.IsIndecomposable F`: the wall is nonzero and no such sum of nonzero walls.
-/

universe v u

namespace DefectTQFT

open CategoryTheory Limits MonoidalCategory TensorCat

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B]

namespace WallLabel

/-- `F` labels the **direct sum** of the walls of `F₁` and `F₂`: it is the product of the two
algebras over `(A, B)`, by projections that are algebra maps and respect both actions.

See more: kmrs-domain-walls-between p.20
See more: standard textbooks
Convention: the coalgebra is not compared; a Δ-separable symmetric Frobenius algebra is determined by its algebra. -/
def IsDirectSum (F F₁ F₂ : WallLabel A B) : Prop :=
  ∃ (p₁ : F.algebra.obj ⟶ F₁.algebra.obj) (p₂ : F.algebra.obj ⟶ F₂.algebra.obj),
    IsMonHom p₁ ∧ IsMonHom p₂ ∧
      F.algebra.bimodule.actLeft ≫ p₁ = A ◁ p₁ ≫ F₁.algebra.bimodule.actLeft ∧
      F.algebra.bimodule.actLeft ≫ p₂ = A ◁ p₂ ≫ F₂.algebra.bimodule.actLeft ∧
      F.algebra.bimodule.actRight ≫ p₁ = p₁ ▷ B ≫ F₁.algebra.bimodule.actRight ∧
      F.algebra.bimodule.actRight ≫ p₂ = p₂ ▷ B ≫ F₂.algebra.bimodule.actRight ∧
      Nonempty (IsLimit (BinaryFan.mk p₁ p₂))

/-- The wall labelled by `F` is **indecomposable**: `F` is nonzero, and whenever it is the direct
sum of two algebras over `(A, B)`, one of them is zero.

See more: standard textbooks
Convention: direct sums are taken up to isomorphism of algebras over `(A, B)`; the zero algebra is not indecomposable. -/
def IsIndecomposable (F : WallLabel A B) : Prop :=
  ¬ IsZero F.algebra.obj ∧
    ∀ F₁ F₂ : WallLabel A B, IsDirectSum F F₁ F₂ →
      IsZero F₁.algebra.obj ∨ IsZero F₂.algebra.obj

end WallLabel

end DefectTQFT

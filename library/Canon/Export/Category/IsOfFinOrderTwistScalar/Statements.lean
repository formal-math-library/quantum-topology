/-
Statement: Vafa's theorem on the twists of a modular category.
-/
import Canon.TensorCat.Modular
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Vafa's theorem

In a modular category over an algebraically closed field the twist of a simple object is a
root of unity.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a modular category over an algebraically closed field the twist acts on each simple object
as a nonzero scalar, and some positive power of this scalar is one.

Catalogue: qt-thm-w-export-isoffinorder-twistscalar -/
theorem isOfFinOrder_twistScalar (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsModular k θ)
    (X : C) [Simple X] :
    θ.hom.app X = TensorCat.twistScalar k θ X • 𝟙 X ∧ TensorCat.twistScalar k θ X ≠ 0 ∧
      ∃ N : ℕ, 0 < N ∧ TensorCat.twistScalar k θ X ^ N = 1 :=
  sorry

end Export

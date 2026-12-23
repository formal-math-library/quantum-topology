/-
Statement: non-degenerate braided fusion categories are invertible in the Morita 4-category.
-/
import Canon.BraidedDualizability.Invertible
import Canon.PrTensor.IndCompletion
import Canon.TensorCat.Centralizer
import Mathlib.Algebra.CharZero.Defs
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Morita invertibility of non-degenerate braided fusion categories

A braided fusion category with trivial Müger centre gives an invertible object of the Morita
4-category of braided tensor categories.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type (u + 1)} [Category.{u} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] [TensorCat.IsFusion k A]

/-- Let `A` be a braided fusion category with trivial Müger centre over an algebraically closed
field of characteristic zero.  It has an ind-completion among braided tensor categories, and
every such completion is invertible for the Deligne product up to Morita equivalence.

Catalogue: qt-thm-w-export-isnondegenerate-isinvertible
Convention: the 4-category is that of braided tensor categories in the presentable setting, in which `A` is represented by its ind-completion, and invertibility is read on its cells. -/
theorem isInvertibleObject_of_hasTrivialMugerCenter (hA : TensorCat.HasTrivialMugerCenter A) :
    (∃ (X : PrTensor.BrTensCat k) (I : A ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
        (_ : I.Linear k), PrTensor.IsIndCompletion I) ∧
      ∀ (X : PrTensor.BrTensCat k) (I : A ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k],
        PrTensor.IsIndCompletion I →
          BraidedDualizability.IsInvertibleObject (⊤ : PrTensor.SubBrTens k) ⟨X, trivial⟩ :=
  sorry

end Export

import Canon.BraidedDualizability.Invertible.Proofs
import Canon.Export.Category.IsNondegenerateIsInvertible.Statements

/-!
# Morita invertibility of non-degenerate braided fusion categories

The proof of `Export.isInvertibleObject_of_hasTrivialMugerCenter`.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type (u + 1)} [Category.{u} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] [TensorCat.IsFusion k A]

/-- A braided fusion category with trivial Müger centre has an ind-completion among braided tensor
categories, and every such completion is invertible up to Morita equivalence.

Route: this is one direction of the criterion of the cited paper for braided fusion categories,
`BraidedDualizability.isInvertibleObject_iff_hasTrivialMugerCenter_proved`, which rests on
`Canon.isInvertible_iff_isNondegenerate_proved`; there factorisability and cofactorisability
replace the general criterion for invertibility of dualisable objects. -/
theorem isInvertibleObject_of_hasTrivialMugerCenter_proved
    (hA : TensorCat.HasTrivialMugerCenter A) :
    (∃ (X : PrTensor.BrTensCat k) (I : A ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
        (_ : I.Linear k), PrTensor.IsIndCompletion I) ∧
      ∀ (X : PrTensor.BrTensCat k) (I : A ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k],
        PrTensor.IsIndCompletion I →
          BraidedDualizability.IsInvertibleObject (⊤ : PrTensor.SubBrTens k) ⟨X, trivial⟩ :=
  ⟨(BraidedDualizability.isInvertibleObject_iff_hasTrivialMugerCenter_proved k A).1,
    fun X I _ _ _ hI =>
      ((BraidedDualizability.isInvertibleObject_iff_hasTrivialMugerCenter_proved k A).2 X I
        hI).2 hA⟩

end Export

import Canon.BraidedDualizability.Invertible.Proofs.Cells
import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.Existence
import Canon.BraidedDualizability.Invertible.Statements

/-!
# Invertible braided fusion categories

The proof of `BraidedDualizability.isInvertibleObject_iff_hasTrivialMugerCenter`.
-/

universe u

open CategoryTheory PrTensor

namespace BraidedDualizability

/-- A braided tensor category is invertible in `BrTens` exactly when its translation is invertible
in the Morita theory under `Canon.Other`. -/
theorem isInvertibleObject_top_iff {k : Type u} [Field k] (X : BrTensCat k) :
    IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩ ↔
      (Canon.Bridge.PrTensorCells.br X).IsInvertible := by
  rw [← Invertible.exists_inverse_cells_iff]
  constructor
  · rintro ⟨Y, P, ⟨T⟩, C, D, E, F, hE, hE', hF, hF'⟩
    exact ⟨Y.1, P.1, T, C.1, D.1, E.1, F.1, hE, hE', hF, hF'⟩
  · rintro ⟨Y, P, T, C, D, E, F, hE, hE', hF, hF'⟩
    exact ⟨⟨Y, trivial⟩, ⟨P, trivial⟩, ⟨T⟩, ⟨C, trivial⟩, ⟨D, trivial⟩, ⟨E, trivial⟩,
      ⟨F, trivial⟩, hE, hE', hF, hF'⟩

/-- The ind-completion of a braided fusion category exists in `BrTens` and is invertible there
exactly when the Müger centre is trivial.

Route: the source deduces the equivalence from its general criterion for invertibility of
dualisable objects and from factorisability and cofactorisability of non-degenerate categories,
for which it cites Shimizu, Farsad, Gainutdinov and Runkel, and its own computation of the
Drinfeld map. Here `Canon.isInvertible_iff_isNondegenerate_proved` is used: factorisability is
`Canon.BraidedTensorCatProduct.bijective_map` with `exists_retract_map`, cofactorisability is
`Canon.BraidedTensorCatProduct.bijective_crossing`, and Morita theory of multifusion categories is
`Canon.CenteredBimodule.areEquivalent_of_morita`.
Departures: only the fusion case is treated; the general criterion, the Hopf pairing and the
Drinfeld map are not used, the two composites being compared with the identities directly, and
the converse read off from any inverse (`Canon.BraidedTensorCat.IsInvertible.isNondegenerate`).
The ind-completion, which the source takes as given, is realised on families of vector spaces
indexed by the simple objects (`Invertible.exists_indCompletion`); non-degeneracy passes to its
compact objects by `Invertible.mugerCenter_iff`, and cells are translated by
`isInvertibleObject_top_iff`. -/
theorem isInvertibleObject_iff_hasTrivialMugerCenter_proved (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [TensorCat.IsFusion k A] :
    (∃ (X : BrTensCat k) (I : A ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive) (_ : I.Linear k),
        IsIndCompletion I) ∧
      ∀ (X : BrTensCat k) (I : A ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k],
        IsIndCompletion I →
          (IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩ ↔
            TensorCat.HasTrivialMugerCenter A) :=
  ⟨Invertible.exists_indCompletion k A, fun X I _ _ _ hI =>
    (isInvertibleObject_top_iff X).trans (Invertible.isInvertible_br_iff X I hI)⟩

end BraidedDualizability

import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Bridge
import Canon.BraidedDualizability.TensExistence.Statements
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Tens

/-!
# Tens exists and is 1-dualizable: the proof

The Morita 3-category of algebras in the 2-category of presentable categories exists and is
presented as `Tens`; in every presented space each tensor category has its reverse as dual.

* `BraidedDualizability.exists_tens_and_isKDualizable_one_proved`: the result.
-/

universe u

open CategoryTheory HigherCat PrTensor

namespace BraidedDualizability

/-- The Morita 3-category of tensor categories exists as a symmetric monoidal complete 3-fold
Segal space, and every space presented as it is 1-dualizable.

Route: the published account cites two results, both proved here. The first is the higher Morita
category of algebras in a symmetric monoidal 2-category, here `Pr`: as in the general construction,
`exists_isMoritaRows` completes the Segal spaces of composable algebras, and `exists_labelsStrings`
finds the cells of `Tens` in them, so that `exists_tensPresentation` presents the completion as
`Tens`. The second is the duality of an algebra with its opposite:
`tensPresentation_isKDualizable_one` takes the category itself as evaluation and coevaluation with
the reverse category. As the coherence is that of the given space, the zigzags are not computed, a
departure: they commute with monoidal functors and fix a point and a copoint
(`TensBridge.LabelData.exists_fixed`), so they are invertible
(`TensBridge.LabelData.isIso_of_natural`, `TensBridge.LabelData.exists_exactPairing_of_exchange`),
and `isKDualizable_one_of_exactPairing` turns the pairings into duals in the space. -/
theorem exists_tens_and_isKDualizable_one_proved (k : Type u) [Field k] :
    (∃ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3,
        IsSymmetricMonoidalComplete T ∧ Nonempty (TensPresentation k T)) ∧
      ∀ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3, IsSymmetricMonoidalComplete T →
        Nonempty (TensPresentation k T) → IsKDualizable 1 T :=
  let ⟨T, ⟨P⟩⟩ := exists_tensPresentation k
  ⟨⟨T, P.monoidal, ⟨P⟩⟩, fun _ _ ⟨P⟩ => tensPresentation_isKDualizable_one P⟩

end BraidedDualizability

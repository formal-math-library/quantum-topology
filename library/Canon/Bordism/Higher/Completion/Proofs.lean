import Canon.Bordism.Higher.Completion.Statements
import Canon.Bridge.Proofs.HigherBord.Comparison.FramedModel
import Canon.Bridge.Proofs.HigherBord.Completion.Values
import Canon.Bridge.Proofs.HigherBord.Natural.Tuples
import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.Bridge.Proofs.HigherBord.Smoothing.Tuples
import Canon.Bridge.Proofs.HigherCat.Completion.Clauses
import Canon.Bridge.Proofs.HigherCat.Duals.Replacement
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Segal

/-!
# Proofs: the bordism `(∞, d)`-categories and their duals

The spaces of smooth families of bordisms map by restriction to the standard simplices to the
spaces of continuous families, by a weak equivalence at every level, natural in the intervals and
in the finite pointed sets. The continuous families form a symmetric monoidal fold Segal space
with Kan levels, with duals in the framed case, and these properties pass to every replacement
and completion.
-/

open CategoryTheory HigherCat HigherCat.Bridge CobordismLurie

namespace HigherBord

-- The instance that the statements elaborate to; the imports here would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Bordisms and framed bordisms, up to levelwise weak equivalence, form symmetric monoidal
fold Segal spaces, and their completions are symmetric monoidal `(∞, d)`-categories.

Route: follows Calaque and Scheimbauer, Propositions 5.11, 5.19 and 7.2. Segal condition,
essential constancy and disjoint union, for continuous families:
`Canon.isSymmetricMonoidalNFoldSegalSpace_pBordOfDim`,
`Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr`. Completion, Lemma 3.7:
`HigherCat.Bridge.exists_isCompletion_of_comparison`,
`HigherCat.Bridge.isSymmetricMonoidalComplete_of_isCompletion`. Departures: the conditions are
proved for continuous families over standard simplices, which have Kan levels
(`Canon.kanComplex_pBordOfDim`, `Canon.kanComplex_pBordFr`), and carried to replacements and
completions of the smooth families by restriction, a levelwise weak equivalence
(`isWeakEquivalence_tupleComparison`, `isWeakEquivalence_framedComparison`) because continuous
families are smoothed relative to faces (`hasSmoothing`, `hasFramedSmoothing`). The symmetric
monoidal structure is the one of Proposition 7.2, so the tower of Theorem 7.4 is not used. -/
theorem isSymmetricMonoidal_of_isCompletion_pBordGamma_proved (n : ℕ) :
    (∀ d : ℕ, d ≤ n →
      (∀ (P' : NUpleSimplicialSpace.{0} d) (j : PBord n d ⟶ P'),
        (∀ K, IsWeakEquivalence (j.app K)) → (∀ K, SSet.KanComplex (P'.obj K)) →
          IsNFoldSegal P') ∧
      Nonempty ((PBordGamma n d).obj (1 : ℕ) ≅ PBord n d) ∧
      (∀ (P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordGamma n d ⟶ P'),
        (∀ m K, IsWeakEquivalence ((j.app m).app K)) →
          (∀ m K, SSet.KanComplex ((P'.obj m).obj K)) → IsSymmetricMonoidal P') ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : PBordGamma n d ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : PBordGamma n d ⟶ B),
        IsCompletionOfGamma k → IsSymmetricMonoidalComplete B) ∧
    ((∀ (P' : NUpleSimplicialSpace.{0} n) (j : PBordFr n n ⟶ P'),
        (∀ K, IsWeakEquivalence (j.app K)) → (∀ K, SSet.KanComplex (P'.obj K)) →
          IsNFoldSegal P') ∧
      Nonempty ((PBordFrGamma n n).obj (1 : ℕ) ≅ PBordFr n n) ∧
      (∀ (P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : PBordFrGamma n n ⟶ P'),
        (∀ m K, IsWeakEquivalence ((j.app m).app K)) →
          (∀ m K, SSet.KanComplex ((P'.obj m).obj K)) → IsSymmetricMonoidal P') ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k → IsSymmetricMonoidalComplete B) := by
  refine ⟨fun d hd => ?_, segal_and_completion_of_comparison (framedComparison n)
    (isWeakEquivalence_framedComparison_app n)
    (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n)
    Canon.kanComplex_pBordFr (nonempty_pBordFrGamma_one_iso n n)⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = e + d := ⟨n - d, by omega⟩
  exact segal_and_completion_of_comparison (tupleComparison (e + d) d)
    (isWeakEquivalence_tupleComparison fun m k => hasSmoothing (e + d) d m k)
    (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordOfDim e d)
    (Canon.kanComplex_pBordOfDim (e + d)) (nonempty_pBordGamma_one_iso (e + d) d)

/-- The `(∞, n)`-category of framed bordisms has duals, and every object is fully dualizable.

Route: follows Calaque and Scheimbauer, Section 9.3, which treats `n = 2`, and Remark 9.11, by
which the argument extends to every `n`: a finite set of framed points has duals and every cell
adjoints, found in standard steps and handles, for continuous families
(`HigherCat.Bridge.hasDualCells_pBordFr`,
`HigherCat.Bridge.HasDualCells.isFullyDualizable`). Departures: for `n = 2` the source needs no
completion, Remark 5.25; here, for every `n`, the duals are transported to every completion of a
replacement of the smooth families along restriction (`isWeakEquivalence_framedComparison`,
`HigherCat.Bridge.hasDuals_of_comparison`, `HigherCat.Bridge.isFullyDualizable_of_comparison`). -/
theorem isFullyDualizable_of_isCompletion_pBordFrGamma_proved (n : ℕ) (hn : 1 ≤ n) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
      IsCompletionOfGamma k) ∧
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
      IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧ HasDuals B ∧
          ∀ x : (B.obj (1 : ℕ)).Obj, IsFullyDualizable B x := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, hex, hB⟩ := (isSymmetricMonoidal_of_isCompletion_pBordGamma_proved (d + 1)).2
  have hc := isWeakEquivalence_framedComparison_app (d + 1)
  refine ⟨hex, fun B k hk => ⟨hB B k hk, ?_⟩⟩
  obtain ⟨P, j, i, -, hj, hi⟩ := hk
  exact ⟨hasDuals_of_comparison _ hc j i hj hi, isFullyDualizable_of_comparison _ hc j i hj hi⟩

end HigherBord

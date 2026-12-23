import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLurie.Completion.Proofs.Functors
import Canon.CobordismLurie.DualizablePart.Proofs
import Canon.CobordismLurie.FibrewiseBounded.Proofs
import Canon.CobordismLurie.Framed.Proofs.Bordisms
import Canon.CobordismLurie.Framed.Statements
import Canon.CobordismLurie.RecursiveAdjoints.Proofs

/-!
# The framed cobordism hypothesis in the terms of the source: proof
-/

open CategoryTheory Opposite HigherCat HigherBord

namespace CobordismLurie

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The framed cobordism hypothesis in the terms of the source.

Route: the framed cobordism hypothesis for uncompleted bordisms, the library's form of
Theorem 2.4.6, is `HigherBord.cobordism_hypothesis_framed_proved`; completion does not change the
functors into complete targets (`Completion.isWeakEquivalence_funPrecomp_app`). Example 2.3.23, that
the bordism category has duals, and its existence are
`Framed.isSymmetricMonoidalComplete_and_hasDuals_of_framed` and
`Framed.exists_isCompletion_of_framed`. The part with duals of Claim 2.3.19 is
`exists_universal_part_with_duals_proved`. Departures: fibrewise bounded bordisms are compared
with uniformly bounded ones by `isWeakEquivalence_toFib_proved`, and recursive duals with the
library's by `adjoints_and_duals_are_recursive_proved`; Remark 2.4.8 is obtained at every level
from the universal property on objects by `Completion.isWeakEquivalence_funPostcomp_app_of_core`,
as both functor categories are essentially constant. -/
theorem framed_cobordism_hypothesis_proved (n : ℕ) (hn : 1 ≤ n) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrFibGamma n n ⟶ B),
        IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B) ∧
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (i : Cfd ⟶ C), IsDualPartRec i) ∧
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrFibGamma n n ⟶ B)
      (hk : IsCompletionOfGamma k),
        (∃ hB : IsSymmetricMonoidalComplete B, HasDualsRec B hB) ∧
        (∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C),
          HasDualsRec C hC →
            IsCompleteNFoldSegal (symmMonoidalFun B C) ∧
            IsEssentiallyConstant (symmMonoidalFun B C) ∧
            IsWeakEquivalence (evalFramedPointAlong k (Or.inl hk) C hC)) ∧
        ∀ (C Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (i : Cfd ⟶ C),
          IsSymmetricMonoidalComplete C → IsDualPartRec i →
            ∀ K, IsWeakEquivalence ((funPostcomp B i).app K) := by
  have ht := (isWeakEquivalence_toFib_proved n).2
  have hrec := adjoints_and_duals_are_recursive_proved.2 n hn
  refine ⟨?_, fun C hC => ?_, fun B k hk => ?_⟩
  · obtain ⟨P, B, j, i, hj, hi⟩ := Framed.exists_isCompletion_of_framed _ ht hn
    exact ⟨B, j ≫ i, ⟨P, j, i, rfl, hj, hi⟩,
      (Framed.isSymmetricMonoidalComplete_and_hasDuals_of_framed _ ht hn j i hj hi).1⟩
  · obtain ⟨Cfd, p, hfd, hdfd, huniv, -⟩ := exists_universal_part_with_duals_proved n hn C hC
    exact ⟨Cfd, p, ⟨hfd, (hrec Cfd hfd).1 hdfd⟩,
      fun D hD hd => huniv D hD ((hrec D hD).2 hd)⟩
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  obtain ⟨hB, hBd⟩ :=
    Framed.isSymmetricMonoidalComplete_and_hasDuals_of_framed _ ht hn j i hj hi
  have hk' : IsCompletionOfGamma (PBordFrGamma.toFib n n ≫ j ≫ i) :=
    ⟨P, _, i, Category.assoc _ j i, fun m K => (ht m K).comp (hj m K), hi⟩
  have hcat := cobordism_hypothesis_framed_proved n
  refine ⟨⟨hB, (hrec B hB).1 hBd⟩, fun C hC hd => ?_, fun C Cfd p hC hp K => ?_⟩
  · have h := Completion.isCompleteNFoldSegal_and_isEssentiallyConstant hk' hC
      ((hcat C hC).1 hn).1
    exact ⟨h.1, h.2, (Completion.isWeakEquivalence_evalObj_iff hk' hC _).2
      ((hcat C hC).2 ((hrec C hC).2 hd)).2⟩
  · obtain ⟨⟨hfd, -⟩, huniv⟩ := hp
    exact Completion.isWeakEquivalence_funPostcomp_app_of_core hk' hfd hC p
      ((hcat Cfd hfd).1 hn).1 ((hcat C hC).1 hn).1 (huniv B hB ((hrec B hB).1 hBd)) K

end CobordismLurie

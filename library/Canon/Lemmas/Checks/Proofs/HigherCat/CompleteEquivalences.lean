/-
Dwyer-Kan equivalences between complete n-fold Segal spaces are the levelwise weak equivalences.
-/
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalEquivalentObj

/-!
# Equivalences of complete n-fold Segal spaces

Between complete n-fold Segal spaces the Dwyer–Kan equivalences are the maps that are weak
equivalences in every level (Calaque and Scheimbauer, p. 15 and Remark 2.13).

## Main statements

* `Checks.HomotopyCategory.isDwyerKanEquivalence_iff_forall_isWeakEquivalence`
-/

universe u

open CategoryTheory HigherCat

namespace Checks.HomotopyCategory

/-- A map of complete n-fold Segal spaces is a Dwyer–Kan equivalence when it is a weak equivalence
in every level. -/
theorem isDwyerKanEquivalence_iff_forall_isWeakEquivalence : ∀ {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} n} (_ : IsCompleteNFoldSegal X) (_ : IsCompleteNFoldSegal Y)
    (f : X ⟶ Y), IsDwyerKanEquivalence f ↔ ∀ K, IsWeakEquivalence (f.app K)
  | 0, _, _, hX, hY, _ => ⟨fun h => h.isWeakEquivalence_app_of_isCompleteNFoldSegal hX hY,
      fun h => h _⟩
  | _ + 1, _, _, hX, hY, f => ⟨fun h => h.isWeakEquivalence_app_of_isCompleteNFoldSegal hX hY,
      FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence f
        (FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hX.1)
        (FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hY.1)⟩

end Checks.HomotopyCategory

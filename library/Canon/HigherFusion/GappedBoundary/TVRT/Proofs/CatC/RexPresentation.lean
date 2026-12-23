/-
The presentation of `Cat_ℂ` by strings of right exact functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Presentation
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexLabels
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexSpecial
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.SpecialSegal
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringLabelling
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FibrantCompletion

/-!
# Right exact functors present `Cat_ℂ`

The strings of right exact displayed functors are the cells of a symmetric monoidal 2-fold Segal
space, whose completion is `Cat_ℂ`.

## Main results

* `FurtherProofs.CatC.exists_catCPresentation`
-/

open CategoryTheory HigherCat HigherFusion Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

/-- The strings of right exact functors have a completion that is `Cat_ℂ`. -/
theorem exists_catCPresentation :
    ∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (i : nerveGamma rexDiagram ⟶ K),
      IsSymmetricMonoidalComplete K ∧ Canon.IsInjectivelyFibrant (Bridge.toGammaSpace K) ∧
        (∀ m, IsDwyerKanEquivalence (i.app m)) ∧ Nonempty (CatCPresentation K) := by
  have hQ := isSpecialDiagram_rexDiagram
  have hS := hQ.isSymmetricMonoidalSegal
  obtain ⟨K, i, hK, hK', hi⟩ := exists_fibrantCompletion hS fun _ _ => kanComplex_nerveGamma ..
  obtain ⟨o, L, t, h⟩ := exists_isStringLabelling
  have hL := h.isLabelling (hQ.isStringColumn (1 : ℕ)) (hQ.eq_of_hom (1 : ℕ))
  exact ⟨K, i, hK, hK', fun m => (hi m).2.2, ⟨hL.presentation i (hS.1 (1 : ℕ)) hK (hi (1 : ℕ)).2.2⟩⟩

end FurtherProofs.CatC

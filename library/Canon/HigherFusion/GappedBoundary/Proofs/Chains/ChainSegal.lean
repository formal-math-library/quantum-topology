/-
A chain of endomorphisms as a pair span of its first arrow and the chain of the others.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairSpan
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal

/-!
# Chains of endomorphisms as pair spans

* `HigherFusion.isPairSpan_endChains`: the decomposition of a chain.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)}

/-- A chain of `a + 1` endomorphisms is its first arrow and the chain of the others. -/
theorem isPairSpan_endChains (hY : IsCompleteNFoldSegal Y) (y : Y.Obj) (a : ℕ) :
    IsPairSpan (chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
      (endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2)))) :=
  ⟨isNFoldSegal_endChainSpace hY.1 y _, PairEquivalence.isCompleteNFoldSegal_homSpace hY y y,
    isCompleteNFoldSegal_endChainSpace hY y a, isWeakEquivalence_lift_firstEdge hY.1 y a⟩

end HigherFusion

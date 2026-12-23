import Canon.HigherFusion.Condensation.Envelope

/-!
# Restriction along fully faithful maps exhausted by condensates

The property carried through the induction on the number of directions that proves the theorems on
the condensation completion: into a condensation complete target, restriction of functors along a
fully faithful map whose target consists of condensates of the image is a weak equivalence.

## Main definitions

* `HigherFusion.Condensation.RestrictionEquivalence n`: the property for `n + 1` directions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion.Condensation

/-- For complete (n+1)-fold Segal spaces `W`, `T` and `D`, the last condensation complete, and a
fully faithful `j : W ⟶ T` such that every object of `T` is a condensate of one of the image,
restriction of coherent maps along `j` is a weak equivalence. -/
def RestrictionEquivalence (n : ℕ) : Prop :=
  ∀ (W T D : NUpleSimplicialSpace.{u} (n + 1)) (j : W ⟶ T), IsCompleteNFoldSegal W →
    IsCompleteNFoldSegal T → IsCompleteNFoldSegal D → IsCondensationComplete D →
    IsFullyFaithful j → CondensatesExhaust j → IsWeakEquivalence (coherentNat.precomp j D)

end HigherFusion.Condensation

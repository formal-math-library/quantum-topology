import Canon.Bridge.Proofs.HigherCat.Tower.Diagonal
import Canon.Bridge.Proofs.HigherCat.Tower.Product

/-!
# A tower seen as the diagonal of a double tower

A map from a tower into the diagonal of a double tower is a weak equivalence of homotopy limits
when it extends to the double tower, the extension being one on every row.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_postcomp_diagonal`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat.Bridge

/-- A map of double towers that is a weak equivalence of homotopy limits on every row is one on
the diagonal. -/
theorem isWeakEquivalence_postcomp_diagonal {V W : ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u}}
    (hV : ∀ p, SSet.KanComplex (V.obj p)) (hW : ∀ p, SSet.KanComplex (W.obj p)) (ε : V ⟶ W)
    (h : ∀ m, IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
      (Functor.whiskerLeft (Prod.sectR m ℕᵒᵖ) ε))) :
    IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
      (Functor.whiskerLeft diagonalIndex ε)) := by
  refine (isWeakEquivalence_diagonalRestrict V).of_comp_left ?_
  change IsWeakEquivalence (coherentNat.reindex diagonalIndex _ V ≫
    coherentNat.postcomp (diagonalIndex ⋙ 𝟙_ (ℕᵒᵖ × ℕᵒᵖ ⥤ SSet.{u})) _)
  rw [← coherentNat.postcomp_reindex]
  exact (isWeakEquivalence_postcomp_of_sectR hV hW ε h).comp (isWeakEquivalence_diagonalRestrict W)

end HigherCat.Bridge

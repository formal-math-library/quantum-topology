import Canon.CategoryTheory.FintypeCat.Bimonoidal
import Canon.CategoryTheory.FintypeCat.Bimonoidal.Sanity

namespace HT.Witnesses.CategoryTheory.FintypeCat.Bimonoidal

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

/-- The object `3 = {0, 1, 2}` of the permutation category `Σ`, with `Σ(3, 3) = Σ₃`
(Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2, pdf p. 12). -/
def sigmaThree : PermutationCategory := PermutationCategory.mk 3

/-- The automorphisms of `3` in `Σ` form the symmetric group `Σ₃`, of order `3! = 6`. -/
theorem sigmaThree_card_end : Nat.card (sigmaThree ⟶ sigmaThree) = 6 :=
  FintypeCat.Skeleton.Sanity.permutationCategory_card_end 3

/-- `3` is not the unit `0` of `Σ`: there is no bijection `3 ≅ 0`. -/
theorem sigmaThree_ne_unit : sigmaThree ≠ 𝟙_ PermutationCategory := by
  intro h
  exact absurd (congrArg PermutationCategory.len h) (by decide)

/-- `3` is the concatenation `2 ⊗ 1` of the monoidal structure of `Σ`. -/
theorem sigmaThree_eq_tensor :
    sigmaThree = PermutationCategory.mk 2 ⊗ PermutationCategory.mk 1 := rfl

end HT.Witnesses.CategoryTheory.FintypeCat.Bimonoidal

import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.BaseComparison

/-!
# Adjoints for 1-morphisms in the homotopy 2-category

A complete n-fold Segal space, `n ≥ 2`, admits adjoints for 1-morphisms exactly when every
1-morphism of its homotopy 2-category has a left and a right adjoint there.

## Main results

* `CobordismLurie.RecursiveAdjoints.admitsAdjoints_one_iff_homotopyBicategory`
-/

universe u

open CategoryTheory HigherCat

namespace CobordismLurie.RecursiveAdjoints

/-- Adjoints for 1-morphisms are adjoints in the homotopy 2-category. -/
theorem admitsAdjoints_one_iff_homotopyBicategory {n : ℕ}
    {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X) :
    (∀ (a b : HomotopyBicategory X hX.1) (f : a ⟶ b),
        (∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
          ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r)) ↔ AdmitsAdjoints 1 X :=
  (admitsAdjoints_one_iff_of_comparison
    (hr := HomotopyBicategory.isSegalSpace_cellsOne_row hX.1)
    (hc := HomotopyBicategory.isSegalSpace_cellsOne_column hX.1) hX
    (HomotopyBicategory.cellsComparison hX.1)
    (HomotopyBicategory.isEquivalence_hom_cellsComparison hX.1)
    (HomotopyBicategory.surjective_obj_cellsComparison hX.1)).symm

end CobordismLurie.RecursiveAdjoints

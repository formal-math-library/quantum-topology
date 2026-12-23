import Canon.CobordismLurie.RecursiveAdjoints.Statements
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Recursive

/-!
# Proof that the adjoints and duals of the library are the recursive ones

## Main results

* `CobordismLurie.adjoints_and_duals_are_recursive_proved`
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The recursive adjoints and duals are those of `HigherCat`.

Route: Lurie gives both notions as definitions, with nothing to prove; the departure is that the
library reads them in the cells, so the agreement is proved here by induction on `k`
(`admitsAdjointsRec_iff_admitsAdjoints`, through `RecursiveAdjoints.iff_admitsAdjoints_of_step`;
the spaces of arrows stay complete by `RecursiveAdjoints.isCompleteNFoldSegal_homSpace`).
Route: for `k = 1` the homotopy 2-category is compared with the bicategory of the pinned cells by
a surjective local equivalence (`RecursiveAdjoints.admitsAdjoints_one_iff_homotopyBicategory`).
Route: the step from `k` to `k + 1` descends adjunctions to the homotopy fibres of the source and
target map and lifts them back (`RecursiveAdjoints.admitsAdjoints_succ_iff`).
Route: duals of objects are duals in the homotopy category of the first direction
(`admitsAdjoints_one_deloopingSpace_iff_isDualizable`), and with the first part this gives the
second (`hasDuals_iff_hasDualsRec`). -/
theorem adjoints_and_duals_are_recursive_proved :
    (∀ (n k : ℕ) (X : NUpleSimplicialSpace.{u} n) (hX : IsCompleteNFoldSegal X),
        0 < k → k < n →
          (AdmitsAdjointsRec k X (isNFoldSegal_of_complete hX) ↔ AdmitsAdjoints k X)) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
        (hC : IsSymmetricMonoidalComplete C), HasDuals C ↔ HasDualsRec C hC :=
  ⟨fun _ _ _ hX hk hkn => admitsAdjointsRec_iff_admitsAdjoints hX _ hk hkn,
    fun _ hn _ hC => hasDuals_iff_hasDualsRec hn hC⟩

end CobordismLurie

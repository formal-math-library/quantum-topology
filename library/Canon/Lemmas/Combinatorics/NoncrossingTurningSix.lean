/-
Turning pairs against chains for six points.
-/
import Canon.Lemmas.Combinatorics.NoncrossingTurning
import Canon.Lemmas.Combinatorics.NoncrossingTurningSix.Table

/-!
# Turning pairs against chains for six points

The table for six points passes its tests. So when two partitions of six points have no
intersection or sum among the subspaces of partitions, every chain shares with all the partitions
comparable to both the product set of some pair of cyclically adjacent points.

## Main results

* `NoncrossingPartition.Turning.Six.valid_table`: the kernel checks.
* `NoncrossingPartition.exists_adjacent_of_turning_six`: the common product set.
-/

namespace NoncrossingPartition

namespace Turning.Six

theorem length_check : (sortedLabellings 6).length = table.count := by decide +kernel

theorem row_check :
    ((sortedLabellings 6).zipIdx.all fun p => table.checkRow p.1 p.2) = true := by
  decide +kernel

theorem relation_check :
    ((List.range table.count).all fun j => (List.range table.count).all fun i =>
    table.checkRelation (table.covers.getD j []) j i) = true := by
  decide +kernel

theorem pair_check :
    ((List.range table.count).all fun j => (List.range j).all fun i => table.checkPair i j) =
      true := by
  decide +kernel

theorem states_check : ((List.range table.count).all fun j =>
    table.checkStates (table.states.getD j []) (table.covers.getD j []) j) = true := by
  decide +kernel

/-- The table passes all tests. -/
theorem valid_table : table.Valid where
  length := length_check
  odd := by decide +kernel
  row := row_check
  relation := relation_check
  pair := pair_check
  states := states_check
  good := by decide +kernel

/-- The chosen pairs are those of cyclically adjacent points. -/
theorem adjacent_of_mem_products : ∀ o ∈ table.products, ∃ i j : Fin 6,
    i.val = o.1 ∧ j.val = o.2.1 ∧ (j = i + 1 ∨ i = j + 1) := by
  decide +kernel

end Turning.Six

open Turning Set in
/-- **A turning pair and a chain share a product set.** -/
theorem exists_adjacent_of_turning_six {u u' : NoncrossingPartition 6}
    {D : Set (NoncrossingPartition 6)} (hD : IsChain (· ≤ ·) D)
    (hfail : ¬ ∃ z z', blockSubspace (m := 5) (ZMod 2) z =
        blockSubspace (ZMod 2) u ⊓ blockSubspace (ZMod 2) u' ∧
      blockSubspace (m := 5) (ZMod 2) z' =
        blockSubspace (ZMod 2) u ⊔ blockSubspace (ZMod 2) u') :
    ∃ i j : Fin 6, (j = i + 1 ∨ i = j + 1) ∧
      ∀ z, z ∈ D ∨ (u ≤ z ∨ z ≤ u) ∧ (u' ≤ z ∨ z ≤ u') →
        (∀ y, z.1 i y → y = i) ∨ z.1 i j := by
  obtain ⟨o, ho, h⟩ := exists_product_of_valid Six.valid_table hD hfail
  obtain ⟨i, j, hi, hj, hadj⟩ := Six.adjacent_of_mem_products o ho
  exact ⟨i, j, hadj, fun z hz => h z hz i j hi hj⟩

end NoncrossingPartition

/-
The lengths of the lists that two minima at the left end read.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Gradings
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Weights

/-!
# The lengths of the lists read by two minima

Letters weigh at least one, and a list with a product of partners that is not zero which two
minima at the left end read weighs four at most.  So it has four letters at most.

## Main results

* `BorderedKnot.length_le_twoMinima`: the bound, for a minimum at `1` or `3` above a leftmost one.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S T : Finset ℕ}

/-- A list with a product of partners that is not zero which two minima read has four entries at
most. -/
theorem length_le_twoMinima (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S) (hT : minimumPoints 1 (minimumPoints c S) = T)
    {p q : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).Gen} {w : List (PureElement m k S)}
    (h : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).op p w q ≠ 0) (hw : Duality.wordMap w ≠ 0) :
    w.length ≤ 4 := by
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero h
  obtain ⟨u, hu⟩ := exists_coeff_ne_zero hw
  obtain ⟨hwu, hcases⟩ := MinimaFirst.weights_of_coeff
    (twoMinima_isDABimodule hc hm hS h12 h34 hT)
    (fun p as q b hb => weights_twoMinima hc hm hS h12 h34 hT hb)
    (fun p => (twoMinima_gradings p).1)
    (fun t ht => mem_twoMinimaPoints hc hT (Finset.mem_Icc.1 ht).1) h12 h34 hm hb hu
  refine ((Duality.DualBasis.mem_letterLists.1
    (Duality.DualBasis.mem_letterLists_of_coeff hu)).1).trans ?_
  rw [← Finset.sum_congr rfl fun t _ => hwu t]
  rcases hcases with ⟨-, hs⟩ | ⟨d, hd, he, hone, hz, -⟩
  · exact le_trans hs (by norm_num)
  · rw [Finset.sum_eq_add_of_mem d (d + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (Nat.ne_of_lt (Nat.lt_succ_self d))
      fun t _ ht => hz t ht.1 ht.2]
    omega

end BorderedKnot

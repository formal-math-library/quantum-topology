/-
The gradings of two minima below the leftmost points, in either order.
-/
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Duality.Graded
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.States
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Weights

/-!
# The gradings of two minima

The minimum at `3` with the leftmost minimum below it and two leftmost minima join the same
points: `1` with `2`, `3` with `4` and each further point with the one four places to the left on
the line below both.  Both products have zero gradings, and since minima are flat their
operations keep the weights along these arcs, so they have degree minus one.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.twoMinimaArcs`: the arcs.

## Main results

* `BorderedKnot.settled_twoMinima`: the lower minimum settles the upper one.
* `BorderedKnot.weights_twoMinima`: the weights of a term of a product.
* `BorderedKnot.twoMinima_isGradedBy`: the products are graded by the arcs.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations Duality

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S T : Finset ℕ}

/-- The arcs of two minima at the first four points. -/
def twoMinimaArcs : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim (fun t => Sum.inr (t + 4)) fun s =>
    if s = 1 then Sum.inr 2 else if s = 2 then Sum.inr 1 else if s = 3 then Sum.inr 4
    else if s = 4 then Sum.inr 3 else Sum.inl (s - 4)

/-- A leftmost minimum settles a minimum above it: the weights between them are those of the
inputs. -/
theorem settled_twoMinima (hc : 1 ≤ c) (hcm : c + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (hone : c ∈ S ↔ c + 1 ∉ S) :
    Settled (reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S))
      (reducedMinimumOver m k (minimumPoints c S) c S) := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  refine settled_of_bound (minimum_isDABimodule hcross hc hcm hS hone) fun g h as =>
    ⟨∑ t ∈ minimumPoints c S ∩ Finset.Icc 1 (m - 2), inputWeight as (shiftUp c t),
      fun g' h' steps hfl hp l _ _ _ _ => Finset.sum_le_sum fun t ht => ?_⟩
  obtain ⟨-, hw⟩ := MinimaFirst.steps_weight (minimum_flat hcross hc hcm hS hone) steps h h' hp
  rw [hw t (Finset.mem_inter.1 ht).2, hfl]

/-- The upward points below a minimum lie on its line. -/
theorem minimumPoints_subset_line (hc : 1 ≤ c) (hcm : c + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m) :
    minimumPoints c S ⊆ Finset.Icc 1 (m - 2) := fun t ht => by
  have := Finset.mem_Icc.1 (hS (mem_minimumPoints.1 ht))
  rw [Finset.mem_Icc]
  unfold shiftUp at this
  split_ifs at this <;> omega

/-- The legs of a leftmost minimum below a minimum at `1` or `3`. -/
theorem legs_twoMinima (hc : c = 1 ∨ c = 3) (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S) :
    (c ∈ S ↔ c + 1 ∉ S) ∧ (1 ∈ minimumPoints c S ↔ 1 + 1 ∉ minimumPoints c S) := by
  simp only [mem_minimumPoints]
  rcases hc with rfl | rfl <;>
    simp only [shiftUp, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]
  · exact ⟨h12, h34⟩
  · exact ⟨h34, h12⟩

/-- A leftmost minimum below a minimum at `1` or `3` gives a type DA bimodule. -/
theorem twoMinima_isDABimodule (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S) (hT : minimumPoints 1 (minimumPoints c S) = T) :
    ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).IsDABimodule := by
  subst hT
  obtain ⟨hone, hleg⟩ := legs_twoMinima hc h12 h34
  exact (settled_twoMinima (by omega) (by omega) hS hone).isDABimodule_box
    (minimum_isDABimodule (fun _ _ _ _ => positiveCrossing_isDABimodule) le_rfl (by omega)
      (minimumPoints_subset_line (by omega) (by omega) hS) hleg)
    (minimum_isDABimodule (fun _ _ _ _ => positiveCrossing_isDABimodule) (by omega) (by omega) hS
      hone)

/-- A term of a leftmost minimum below a minimum at `1` or `3`: the weights agree at both pairs
of ends and the others pass four places to the left. -/
theorem weights_twoMinima (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S) (hT : minimumPoints 1 (minimumPoints c S) = T)
    {g h : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).Gen}
    {as : List (PureElement m k S)} {b : PureElement (m - 2 - 2) (k - 1 - 1) T}
    (hb : coeff (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).op g as h) b ≠ 0) :
    inputWeight as 1 = inputWeight as 2 ∧ inputWeight as 3 = inputWeight as 4 ∧
      ∀ t ∈ Finset.Icc 1 (m - 2 - 2), b.totalWeight t = inputWeight as (t + 4) := by
  subst hT
  obtain ⟨hone, hleg⟩ := legs_twoMinima hc h12 h34
  exact MinimaFirst.isFlatPair_box hm hc
    (minimum_flat (fun _ _ _ _ => positiveCrossing_isDABimodule) (by omega) (by omega) hS hone)
    (minimum_one_flat hleg) g as h b hb

/-- The arcs form an oriented matching. -/
theorem twoMinimaArcs_isOrientedMatching (hm : 4 ≤ m) (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S)
    (hT : ∀ t, 1 ≤ t → (t ∈ T ↔ t + 4 ∈ S)) :
    IsOrientedMatching (m - 2 - 2) T m S twoMinimaArcs := by
  rintro (t | s) hp
  · simp only [boundaryPoints, Finset.inl_mem_disjSum, Finset.mem_Icc] at hp
    simp [twoMinimaArcs, boundaryPoints, IsUpward, hT t hp.1]
    omega
  · simp only [boundaryPoints, Finset.inr_mem_disjSum, Finset.mem_Icc] at hp
    rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s by omega) with
      rfl | rfl | rfl | rfl | hs
    iterate 4
      simp [twoMinimaArcs, boundaryPoints, IsUpward, h12, h34]
      omega
    have e : s - 4 + 4 = s := by omega
    simp [twoMinimaArcs, boundaryPoints, IsUpward, show s ≠ 1 by omega, show s ≠ 2 by omega,
      show s ≠ 3 by omega, show s ≠ 4 by omega, hT (s - 4) (by omega), e]
    omega

/-- The upward points below two minima at the first four points. -/
theorem mem_twoMinimaPoints (hc : c = 1 ∨ c = 3) (hT : minimumPoints 1 (minimumPoints c S) = T)
    {t : ℕ} (ht : 1 ≤ t) : t ∈ T ↔ t + 4 ∈ S := by
  rw [← hT, mem_minimumPoints, mem_minimumPoints]
  suffices e : shiftUp c (shiftUp 1 t) = t + 4 by rw [e]
  unfold shiftUp
  split_ifs <;> omega

/-- The operations of the products have degree minus one for the zero grading. -/
theorem hasDegree_twoMinima (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S) (hT : minimumPoints 1 (minimumPoints c S) = T)
    (g : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).Gen) (as : List (PureElement m k S))
    (h : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).Gen)
    (b : PureElement (m - 2 - 2) (k - 1 - 1) T)
    (hb : coeff (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).op g as h) b ≠ 0) :
    HasDegree ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)) twoMinimaArcs (fun _ _ => 0) (-1) g
        (inputWeight as) (wordDegree as) h b := by
  have hB := twoMinima_isDABimodule (k := k) hc hm hS h12 h34 hT
  obtain ⟨e12, e34, hw⟩ := weights_twoMinima hc hm hS h12 h34 hT hb
  refine ⟨(hB.outgoing g as h b hb).1, (hB.outgoing g as h b hb).2, ?_, fun p hp => ?_⟩
  · have := hB.maslov_op g as h b hb
    simp only [wordDegree]
    linarith
  rcases p with t | s
  · have ht := Finset.inl_mem_disjSum.1 hp
    simp [arcWeight, twoMinimaArcs, hw t ht,
      mem_twoMinimaPoints hc hT (Finset.mem_Icc.1 ht).1]
  · have hs := Finset.mem_Icc.1 (Finset.inr_mem_disjSum.1 hp)
    rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s by omega) with
      rfl | rfl | rfl | rfl | hs5
    · by_cases h1 : 1 ∈ S
      · simp [arcWeight, twoMinimaArcs, h1, h12.1 h1, e12]
      · simp [arcWeight, twoMinimaArcs, h1, not_not.1 (mt h12.2 h1), e12]
    · by_cases h1 : 1 ∈ S
      · simp [arcWeight, twoMinimaArcs, h1, h12.1 h1, e12]
      · simp [arcWeight, twoMinimaArcs, h1, not_not.1 (mt h12.2 h1), e12]
    · by_cases h1 : 3 ∈ S
      · simp [arcWeight, twoMinimaArcs, h1, h34.1 h1, e34]
      · simp [arcWeight, twoMinimaArcs, h1, not_not.1 (mt h34.2 h1), e34]
    · by_cases h1 : 3 ∈ S
      · simp [arcWeight, twoMinimaArcs, h1, h34.1 h1, e34]
      · simp [arcWeight, twoMinimaArcs, h1, not_not.1 (mt h34.2 h1), e34]
    · have e : s - 4 + 4 = s := by omega
      have hw' := hw (s - 4) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have hmem := mem_twoMinimaPoints hc hT (show 1 ≤ s - 4 by omega)
      rw [e] at hw' hmem
      simp [arcWeight, twoMinimaArcs, show s ≠ 1 by omega, show s ≠ 2 by omega,
        show s ≠ 3 by omega, show s ≠ 4 by omega, hw', hmem]

/-- The generators of the products have zero gradings. -/
theorem twoMinima_gradings (g : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
    (reducedMinimumOver m k (minimumPoints c S) c S)).Gen) :
    ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)).maslov g = 0 ∧
      ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)).alexander g = 0 := by
  obtain ⟨f, hf⟩ := MinimumStack.exists_eq_minimumOf m k (minimumPoints c S) c S
  revert g
  rw [hf]
  exact fun _ => ⟨add_zero (0 : ℤ), add_zero (0 : ℚ)⟩

/-- The products are graded by the arcs. -/
theorem twoMinima_isGradedBy (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S) (hT : minimumPoints 1 (minimumPoints c S) = T) :
    ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).IsGradedBy twoMinimaArcs :=
  (laws_of_hasDegree
    (twoMinimaArcs_isOrientedMatching hm h12 h34 fun _ ht => mem_twoMinimaPoints hc hT ht)
    (fun _ _ _ => rfl) (fun g => by simp [(twoMinima_gradings g).2])
    (hasDegree_twoMinima hc hm hS h12 h34 hT)).2.2

end BorderedKnot

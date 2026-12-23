/-
The largest part of a prime diagram with at most six ends.
-/
import Canon.Lemmas.Diagram.EightEnds

/-!
# The largest part with at most six ends

The number of arcs that lead out of a part of a diagram is submodular.  Let `S` be a part with at
most six ends, and let no larger part with at most six ends have at most half of the crossings.
Then at least eight arcs lead out of every part that has more crossings than `S` and leaves more
crossings than `S` has.  So two parts with eight ends that hold `S` and a common crossing more have
a union with eight ends.

## Main results

* `Diagram.PD.numOut_union_add_numOut_inter_le`: submodularity.
* `Diagram.PD.eight_le_numOut`, `Diagram.PD.numOut_union_le_eight`: what it says for the largest
  part with six ends.
-/

namespace Diagram

namespace PD

variable {D : PD} {S X Y : Set D.Crossing}

/-- The number of arcs that lead out of a part, as a sum. -/
theorem numOut_eq_sum (S : Set D.Crossing) [DecidablePred (· ∈ S)] :
    D.numOut S = ∑ d : D.Dart, if d.1 ∈ S ∧ (D.edge d).1 ∉ S then 1 else 0 := by
  rw [numOut, Set.ncard_eq_toFinset_card', ← Finset.card_filter]
  congr 1
  ext d
  simp

/-- **Submodularity.** -/
theorem numOut_union_add_numOut_inter_le (X Y : Set D.Crossing) :
    D.numOut (X ∪ Y) + D.numOut (X ∩ Y) ≤ D.numOut X + D.numOut Y := by
  classical
  simp only [numOut_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases h1 : d.1 ∈ X <;> by_cases h2 : d.1 ∈ Y <;> by_cases h3 : (D.edge d).1 ∈ X <;>
    by_cases h4 : (D.edge d).1 ∈ Y <;> simp [h1, h2, h3, h4]

/-- An arc from a crossing of one part only to a crossing of the other part only makes a difference
of two. -/
theorem numOut_union_add_numOut_inter_add_two_le {d : D.Dart} (hX : d.1 ∈ X) (hY : d.1 ∉ Y)
    (hX' : (D.edge d).1 ∉ X) (hY' : (D.edge d).1 ∈ Y) :
    D.numOut (X ∪ Y) + D.numOut (X ∩ Y) + 2 ≤ D.numOut X + D.numOut Y := by
  classical
  have h : (2 : ℕ) ≤ ∑ e : D.Dart, if e = d ∨ e = D.edge d then 1 else 0 := by
    rw [← Finset.card_filter, ← Finset.card_pair (D.edge_ne d).symm]
    refine Finset.card_le_card fun e he => ?_
    simpa using he
  refine (Nat.add_le_add_left h _).trans ?_
  simp only [numOut_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rcases eq_or_ne e d with rfl | he
  · simp [hX, hY, hX', hY']
  rcases eq_or_ne e (D.edge d) with rfl | he'
  · simp [hX, hY, hX', hY', D.edge_edge]
  by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.1 ∈ Y <;> by_cases h3 : (D.edge e).1 ∈ X <;>
    by_cases h4 : (D.edge e).1 ∈ Y <;> simp [h1, h2, h3, h4, he, he']

/-- The ends of the two differences. -/
theorem numOut_sdiff_add_numOut_sdiff_le (X Y : Set D.Crossing) :
    D.numOut (X \ Y) + D.numOut (Y \ X) ≤ D.numOut X + D.numOut Y := by
  have h := D.numOut_union_add_numOut_inter_le X Yᶜ
  rw [← D.numOut_compl (X ∪ Yᶜ), Set.compl_union, compl_compl, Set.inter_comm Xᶜ, D.numOut_compl Y]
    at h
  rw [add_comm]
  exact h

/-- **Parts larger than the largest one with six ends.** -/
theorem eight_le_numOut (hS : ∀ Y : Set D.Crossing, D.numOut Y ≤ 6 →
      2 * Y.ncard ≤ D.numCrossings → Y.ncard ≤ S.ncard) (h : S.ncard < X.ncard)
    (h' : X.ncard + S.ncard < D.numCrossings) : 8 ≤ D.numOut X := by
  by_contra! h8
  obtain ⟨m, hm⟩ := D.even_numOut X
  have h1 : X.ncard + Xᶜ.ncard = D.numCrossings := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 := hS X (by omega)
  have h3 := hS Xᶜ (by rw [numOut_compl]; omega)
  omega

/-- Two parts with at most eight ends that hold the largest one with six ends and a common crossing
more have a union with at most eight ends. -/
theorem numOut_union_le_eight (hS : ∀ Y : Set D.Crossing, D.numOut Y ≤ 6 →
      2 * Y.ncard ≤ D.numCrossings → Y.ncard ≤ S.ncard) (hX : D.numOut X ≤ 8) (hY : D.numOut Y ≤ 8)
    (hSX : S ⊆ X) (hSY : S ⊆ Y) (h : X.ncard + S.ncard < D.numCrossings) {c : D.Crossing}
    (hc : c ∉ S) (hcX : c ∈ X) (hcY : c ∈ Y) : D.numOut (X ∪ Y) ≤ 8 := by
  have h1 : S.ncard < (X ∩ Y).ncard :=
    Set.ncard_lt_ncard ⟨Set.subset_inter hSX hSY, fun h => hc (h ⟨hcX, hcY⟩)⟩ (Set.toFinite _)
  have h2 := Set.ncard_le_ncard (s := X ∩ Y) (t := X) Set.inter_subset_left (Set.toFinite _)
  have h3 := eight_le_numOut hS h1 (by omega)
  have h4 := D.numOut_union_add_numOut_inter_le X Y
  omega

end PD

end Diagram

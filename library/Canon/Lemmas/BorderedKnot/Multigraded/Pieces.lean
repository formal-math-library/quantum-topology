/-
The gradings of crossings, maxima and minima on the strands of a diagram.
-/
import Canon.Lemmas.BorderedKnot.CrossingNegative
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.MinimumBimodule
import Canon.Lemmas.BorderedKnot.Multigraded.Equivalence
import Canon.Lemmas.BorderedKnot.RowPairing
import Canon.FurtherNotions.UpperDiagram

/-!
# Gradings of the pieces on strands

A grading with one value on each arc of a piece gives one on the strands, when the two ends of each
arc lie on one strand: the sum over the arcs on the strand.  So the bimodules of crossings keep the
refined gradings of the corners, and those of maxima and reduced minima keep the grading zero.

## Main results

* `ComparisonTheorems.Strands.isGraded_positiveCrossing`,
  `ComparisonTheorems.Strands.isGraded_negativeCrossing`, `ComparisonTheorems.Strands.isGraded_maximum`,
  `ComparisonTheorems.Strands.isGraded_reducedMinimum`: the gradings of the pieces.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot SliceAlgebra DAOperations FurtherTheory IteratedProduct

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ m k c : ℕ} {S₂ S₁ S : Finset ℕ} {ι : Type} {e e' : ℕ → ι}

/-- **From arcs to strands**: a grading that is balanced on every arc of the matching `W` gives, by
half the sum over the end points on each strand, a grading on strands that the operations keep. -/
theorem isHomogeneous_of_arcs {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (he : ∀ p ∈ boundaryPoints m₂ m₁, Sum.elim e e' (W p) = Sum.elim e e' p)
    {g : X.Gen → ℕ ⊕ ℕ → ℚ}
    (hg : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (X.op x as y) b ≠ 0 →
      ∀ p ∈ boundaryPoints m₂ m₁,
        let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
          (fun t => if t ∈ S₁ then -1 else 1)
        let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
        let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
        g x p + (σ p * inp p + σ (W p) * inp (W p)) =
          g y p + (σ p * out p + σ (W p) * out (W p))) :
    IsHomogeneous (X := X) (Y := X) e e'
      (fun x s => (∑ p ∈ boundaryPoints m₂ m₁ with Sum.elim e e' p = s, g x p) / 2)
      (fun x s => (∑ p ∈ boundaryPoints m₂ m₁ with Sum.elim e e' p = s, g x p) / 2) X.op := by
  intro x as y b hb s
  have hend : ∀ u : ℕ ⊕ ℕ → ℚ, ∑ p ∈ boundaryPoints m₂ m₁ with Sum.elim e e' p = s, u (W p) =
      ∑ p ∈ boundaryPoints m₂ m₁ with Sum.elim e e' p = s, u p := fun u => by
    refine Finset.sum_nbij' W W ?_ ?_ ?_ ?_ fun _ _ => rfl
    all_goals
      intro p hp
      obtain ⟨hp, hs⟩ := Finset.mem_filter.1 hp
    · exact Finset.mem_filter.2 ⟨(hW p hp).1, (he p hp).trans hs⟩
    · exact Finset.mem_filter.2 ⟨(hW p hp).1, (he p hp).trans hs⟩
    · exact (hW p hp).2.1
    · exact (hW p hp).2.1
  have h := Finset.sum_congr rfl fun p hp => hg x as y b hb p (Finset.mem_filter.1
    (show p ∈ (boundaryPoints m₂ m₁).filter fun p => Sum.elim e e' p = s from hp)).1
  simp only [Finset.sum_add_distrib] at h
  rw [hend fun p => Sum.elim (fun t => if t ∈ S₂ then (-1 : ℚ) else 1)
      (fun t => if t ∈ S₁ then -1 else 1) p *
        Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2) p,
    hend fun p => Sum.elim (fun t => if t ∈ S₂ then (-1 : ℚ) else 1)
      (fun t => if t ∈ S₁ then -1 else 1) p *
        Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0) p] at h
  have hsum : ∀ u : ℕ ⊕ ℕ → ℚ, ∑ p ∈ boundaryPoints m₂ m₁ with Sum.elim e e' p = s, u p =
      ∑ t ∈ Finset.Icc 1 m₂ with e t = s, u (.inl t) +
        ∑ t ∈ Finset.Icc 1 m₁ with e' t = s, u (.inr t) := fun u => by
    simp only [boundaryPoints, Finset.sum_filter, Finset.sum_disjSum]
    rfl
  simp only [hsum, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero] at h ⊢
  simp only [strandWeight]
  linarith

/-! ### Crossings -/

/-- If the names of the points above a crossing are those of the points below, moved along the arcs,
each arc has one name. -/
theorem elim_crossingArcs (hc : 1 ≤ c) (hm : c + 1 ≤ m)
    (he : ∀ t ∈ Finset.Icc 1 m, e' t = e (Equiv.swap c (c + 1) t)) :
    ∀ p ∈ boundaryPoints m m, Sum.elim e e' (crossingArcs c p) = Sum.elim e e' p := by
  rintro (t | t) hp
  · exact (he _ (swap_mem_Icc hc hm (Finset.inl_mem_disjSum.1 hp))).trans
      (congrArg e (Equiv.swap_apply_self _ _ t))
  · exact (he _ (Finset.inr_mem_disjSum.1 hp)).symm

/-- Half the sum of the refined grading of a corner over the end points of arcs on a strand. -/
theorem sum_crossingGrading (hc : 1 ≤ c) (hm : c + 1 ≤ m)
    (he : ∀ t ∈ Finset.Icc 1 m, e' t = e (Equiv.swap c (c + 1) t)) (T : Finset ℕ) (q : Corner)
    (s : ι) : (∑ p ∈ boundaryPoints m m with Sum.elim e e' p = s, crossingGrading T c q p) / 2 =
      cornerGrading e T c q s := by
  have hsum : ∀ u : ℕ → ℚ, ∑ p ∈ boundaryPoints m m with Sum.elim e e' p = s,
      Sum.elim u (u ∘ Equiv.swap c (c + 1)) p =
        2 * ∑ t ∈ Finset.Icc 1 m, if e t = s then u t else 0 := fun u => by
    rw [two_mul]
    nth_rw 2 [← sum_swap_Icc (fun t => if e t = s then u t else 0) (swap_mem_Icc hc hm)]
    simp only [boundaryPoints, Finset.sum_filter, Finset.sum_disjSum]
    exact congrArg _ (Finset.sum_congr rfl fun t ht => if_congr (by rw [← he t ht]; rfl) rfl rfl)
  refine (congrArg (· / 2) (hsum _)).trans ?_
  have hc0 : c ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hc, by omega⟩
  have hc1 : c + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hm⟩
  have hterm : ∀ (t : ℕ) (x y : ℚ),
      (if e t = s then (if t = c then x else 0) + if t = c + 1 then y else 0 else 0) =
        (if t = c then if e c = s then x else 0 else 0) +
          if t = c + 1 then if e (c + 1) = s then y else 0 else 0 := fun t x y => by
    obtain rfl | h1 := eq_or_ne t c
    · simp
    · obtain rfl | h2 := eq_or_ne t (c + 1)
      · simp
      · simp [h1, h2]
  simp only [cornerGrading, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hc0,
    if_pos hc1, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℚ) ≠ 0)]
  split_ifs <;> ring

/-- **The bimodule of a positive crossing keeps the gradings of its corners.** -/
theorem isGraded_positiveCrossing (he : ∀ t ∈ Finset.Icc 1 m, e' t = e (Equiv.swap c (c + 1) t)) :
    GradedOperations.IsGraded e e' ⟨positiveCrossing m k S c, fun g =>
      cornerGrading e (S.image (Equiv.swap c (c + 1))) c (CrossingState.corner g)⟩ := fun x => by
  obtain ⟨hc, hm⟩ := x.2.1
  rw [funext₂ fun g s => (sum_crossingGrading hc hm he _ _ s).symm]
  exact isHomogeneous_of_arcs (crossing_isOrientedMatching hc hm) (elim_crossingArcs hc hm he)
    (fun x as y b hb => positiveCrossing_balance hb) x

/-- **The bimodule of a negative crossing keeps the opposite gradings of its corners.** -/
theorem isGraded_negativeCrossing (he : ∀ t ∈ Finset.Icc 1 m, e' t = e (Equiv.swap c (c + 1) t)) :
    GradedOperations.IsGraded e e' ⟨negativeCrossing m k S c, fun g =>
      -cornerGrading e (S.image (Equiv.swap c (c + 1))) c (CrossingState.corner g)⟩ := fun x => by
  obtain ⟨hc, hm⟩ := x.2.1
  have h := isHomogeneous_of_arcs (X := negativeCrossing m k S c)
    (crossing_isOrientedMatching hc hm) (elim_crossingArcs hc hm he)
    fun x as y b hb => negativeCrossing_balance hb
  simp only [Finset.sum_neg_distrib, neg_div, sum_crossingGrading hc hm he] at h
  exact h x

/-! ### Maxima and minima -/

/-- **The bimodule of a maximum keeps the grading zero.** -/
theorem isGraded_maximum {up : Bool} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (hce : e c = e (c + 1)) (he : ∀ t ∈ Finset.Icc 1 m, e' t = e (shiftUp c t)) :
    GradedOperations.IsGraded e e' ⟨maximum m k S c up, 0⟩ := by
  have h := isHomogeneous_of_arcs (X := maximum m k S c up) (g := fun _ _ => 0) (e := e) (e' := e')
    (maximum_isOrientedMatching hS hc hcm) (by
      rintro (t | t) hp
      · obtain rfl | h1 := eq_or_ne t c
        · simp [maximumArcs, hce]
        obtain rfl | h2 := eq_or_ne t (c + 1)
        · simp [maximumArcs, hce]
        refine Eq.trans (b := e' (dropEnds c t)) (by simp [maximumArcs, h1, h2, dropEnds]) ?_
        rw [he _ (dropEnds_mem_Icc hc hcm (Finset.inl_mem_disjSum.1 hp) h1 h2),
          shiftUp_dropEnds h1 h2, Sum.elim_inl]
      · exact (he _ (Finset.inr_mem_disjSum.1 hp)).symm) fun x as y b hb => maximum_balance hc hb
  simp only [Finset.sum_const_zero, zero_div] at h
  exact h

/-- **The bimodule of a minimum on its partial Kauffman states keeps the grading zero.** -/
theorem isGraded_reducedMinimum (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hm : c + 1 ≤ m)
    (hone : c ∈ S ↔ c + 1 ∉ S) (hce : e' c = e' (c + 1))
    (he : ∀ t ∈ Finset.Icc 1 (m - 2), e t = e' (shiftUp c t)) :
    GradedOperations.IsGraded e e' ⟨reducedMinimum m k c S, 0⟩ := fun x as y b hb s => by
  obtain ⟨hcap, hthrough⟩ := minimum_flat (fun _ _ _ _ => positiveCrossing_isDABimodule) hc hm hS
    hone x as y b hb
  generalize b.totalWeight = w at hthrough ⊢
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hthrough he
  refine congrArg (0 + ·) ?_
  simp only [strandWeight, Finset.sum_filter, Nat.add_sub_cancel]
  rw [sum_shiftUp hc (by omega), ← hce, ← hcap]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => ?_) ?_).trans (add_zero _)
  · rw [← hthrough t ht, ← he t ht]
    exact if_congr Iff.rfl (congrArg (· * _) (if_congr mem_minimumPoints.symm rfl rfl)) rfl
  · rw [← ite_add_zero, ← add_mul]
    by_cases h : c ∈ S
    · simp [h, hone.1 h]
    · simp [h, not_not.1 (mt hone.2 h)]

end ComparisonTheorems.Strands

/-
The algebra operations on the inputs, moved onto the sequences of sets of chords.
-/
import Canon.Lemmas.BorderedFloer.CountModule.ChordSums

/-!
# Differentiated and multiplied inputs of weighted sums

Differentiating one input of a weighted sum, or multiplying two neighbouring ones, is the same as
applying the structure constants of the algebra to the sequences of sets of chords, up to the terms
in which one of the two factors has no chords.  Of these only the two at the ends survive.

## Main results

* `BorderedFloer.sum_weightedSum_differential`: the differentiated inputs.
* `BorderedFloer.sum_weightedSum_mul`: the multiplied inputs.
-/

open Finset

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The values of a function at the sequences with one set of chords replaced by those of its
differential, weighted by the structure constants. -/
noncomputable def chordDiffTerms (Z : PointedMatchedCircle k) :
    Finset (Fin (2 * k)) → List (Finset (Fin (4 * k) × Fin (4 * k))) →
      (List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) → ZMod 2
  | _, [], _ => 0
  | s, ρ :: ρs, F =>
    (∑ ρ' ∈ univ.filter Finset.Nonempty, diffConstant Z s ρ ρ' * F (ρ' :: ρs)) +
      chordDiffTerms Z (pairsAfter Z s ρ) ρs fun t => F (ρ :: t)

/-- The values of a function at the sequences with two neighbouring sets of chords replaced by
those of their product, weighted by the structure constants. -/
noncomputable def chordMergeTerms (Z : PointedMatchedCircle k) :
    Finset (Fin (2 * k)) → List (Finset (Fin (4 * k) × Fin (4 * k))) →
      (List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) → ZMod 2
  | s, ρ :: σ :: ρs, F =>
    (∑ ρ' ∈ univ.filter Finset.Nonempty, mulConstant Z s ρ σ ρ' * F (ρ' :: ρs)) +
      chordMergeTerms Z (pairsAfter Z s ρ) (σ :: ρs) fun t => F (ρ :: t)
  | _, _, _ => 0

/-- The idempotent of the last input after a sum over the inputs before it. -/
noncomputable def chordLastTerm (s : Finset (Fin (2 * k))) :
    List (MatchedAlgebra Z) → (List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) → ZMod 2
  | [], _ => 0
  | [a], F => a.coeffAt s ∅ * F []
  | a :: b :: as, F => ∑ ρ ∈ univ.filter Finset.Nonempty,
      a.coeffAt s ρ * chordLastTerm (pairsAfter Z s ρ) (b :: as) fun t => F (ρ :: t)

/-- A sum over all sets of chords, with the empty one apart. -/
theorem sum_sets_eq {R : Type*} [AddCommMonoid R]
    (f : Finset (Fin (4 * k) × Fin (4 * k)) → R) :
    ∑ ρ, f ρ = f ∅ + ∑ ρ ∈ univ.filter Finset.Nonempty, f ρ := by
  classical
  rw [← Finset.sum_filter_not_add_sum_filter univ Finset.Nonempty f]
  simp [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq']

/-- The first input differentiated. -/
theorem weightedSum_differential_cons (s : Finset (Fin (2 * k))) (a : MatchedAlgebra Z)
    (as : List (MatchedAlgebra Z)) (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    weightedSum s (differential a :: as) F = ∑ ρ ∈ univ.filter Finset.Nonempty,
      a.coeffAt s ρ * weightedSum (pairsAfter Z s ρ) as fun ρs =>
        ∑ ρ' ∈ univ.filter Finset.Nonempty, diffConstant Z s ρ ρ' * F (ρ' :: ρs) := by
  rw [weightedSum_cons]
  simp only [coeffAt_differential, Finset.sum_mul, sum_sets_eq (f := fun ρ => _ * _ * _),
    diffConstant_empty, mul_zero, zero_mul, zero_add, weightedSum_sum, weightedSum_mul_left,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
  by_cases h : diffConstant Z s ρ ρ' = 0
  · simp [h]
  · rw [pairsAfter_of_diffConstant h, mul_assoc]

/-- **The differentiated inputs.** -/
theorem sum_weightedSum_differential : ∀ (as : List (MatchedAlgebra Z)) (s : Finset (Fin (2 * k)))
    (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
    ∑ l : Fin as.length, weightedSum s (as.set (l : ℕ) (differential as[(l : ℕ)])) F =
      weightedSum s as fun ρs => chordDiffTerms Z s ρs F
  | [], s, F => by simp [weightedSum_nil, chordDiffTerms]
  | a :: as, s, F => by
    refine (Fin.sum_univ_succ (n := as.length) _).trans ?_
    simp only [Fin.val_zero, List.set_cons_zero, List.getElem_cons_zero, Fin.val_succ,
      List.set_cons_succ, List.getElem_cons_succ]
    rw [weightedSum_differential_cons, weightedSum_cons]
    simp only [weightedSum_cons, chordDiffTerms, weightedSum_add, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.mul_sum, sum_weightedSum_differential as]

/-- The first two inputs multiplied. -/
theorem weightedSum_mul_cons (s : Finset (Fin (2 * k))) (a b : MatchedAlgebra Z)
    (as : List (MatchedAlgebra Z)) (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    weightedSum s (a * b :: as) F =
      a.coeffAt s ∅ * weightedSum s (b :: as) F +
      (∑ ρ ∈ univ.filter Finset.Nonempty, a.coeffAt s ρ *
        (b.coeffAt (pairsAfter Z s ρ) ∅ *
          weightedSum (pairsAfter Z s ρ) as fun ρs => F (ρ :: ρs))) +
      ∑ ρ ∈ univ.filter Finset.Nonempty, a.coeffAt s ρ *
        ∑ σ ∈ univ.filter Finset.Nonempty, b.coeffAt (pairsAfter Z s ρ) σ *
          weightedSum (pairsAfter Z (pairsAfter Z s ρ) σ) as fun ρs =>
            ∑ ρ' ∈ univ.filter Finset.Nonempty, mulConstant Z s ρ σ ρ' * F (ρ' :: ρs) := by
  classical
  let T : Finset (Fin (4 * k) × Fin (4 * k)) → Finset (Fin (4 * k) × Fin (4 * k)) → ZMod 2 :=
    fun ρ σ => ∑ ρ' ∈ univ.filter Finset.Nonempty,
      a.coeffAt s ρ * b.coeffAt (pairsAfter Z s ρ) σ * mulConstant Z s ρ σ ρ' *
        weightedSum (pairsAfter Z s ρ') as fun ρs => F (ρ' :: ρs)
  have hT : weightedSum s (a * b :: as) F = ∑ ρ, ∑ σ, T ρ σ := by
    rw [weightedSum_cons]
    simp only [coeffAt_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
  have h0 : ∑ σ, T ∅ σ = a.coeffAt s ∅ * weightedSum s (b :: as) F := by
    have hterm : ∀ σ ρ', a.coeffAt s ∅ * b.coeffAt (pairsAfter Z s ∅) σ *
        mulConstant Z s ∅ σ ρ' * weightedSum (pairsAfter Z s ρ') as (fun ρs => F (ρ' :: ρs)) =
        if ρ' = σ then a.coeffAt s ∅ *
          (b.coeffAt s ρ' * weightedSum (pairsAfter Z s ρ') as fun ρs => F (ρ' :: ρs)) else 0 := by
      intro σ ρ'
      rw [pairsAfter_empty, mulConstant_empty_left, mul_assoc (a.coeffAt s ∅),
        coeffAt_mul_chordElement_coeffAt]
      by_cases h : ρ' = σ
      · subst h; rw [if_pos rfl, if_pos rfl, mul_assoc]
      · rw [if_neg h, if_neg h, mul_zero, zero_mul]
    calc ∑ σ, T ∅ σ = ∑ σ, ∑ ρ' ∈ univ.filter Finset.Nonempty, if ρ' = σ then a.coeffAt s ∅ *
          (b.coeffAt s ρ' * weightedSum (pairsAfter Z s ρ') as fun ρs => F (ρ' :: ρs)) else 0 :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ' _ => hterm σ ρ'
      _ = ∑ ρ' ∈ univ.filter Finset.Nonempty, a.coeffAt s ∅ *
          (b.coeffAt s ρ' * weightedSum (pairsAfter Z s ρ') as fun ρs => F (ρ' :: ρs)) := by
        rw [Finset.sum_comm]
        simp
      _ = _ := by rw [weightedSum_cons, Finset.mul_sum]
  have h1 : ∀ ρ, ρ.Nonempty → T ρ ∅ = a.coeffAt s ρ * (b.coeffAt (pairsAfter Z s ρ) ∅ *
      weightedSum (pairsAfter Z s ρ) as fun ρs => F (ρ :: ρs)) := by
    intro ρ hρ
    have hterm : ∀ ρ', a.coeffAt s ρ * b.coeffAt (pairsAfter Z s ρ) ∅ *
        mulConstant Z s ρ ∅ ρ' * weightedSum (pairsAfter Z s ρ') as (fun ρs => F (ρ' :: ρs)) =
        if ρ' = ρ then a.coeffAt s ρ * (b.coeffAt (pairsAfter Z s ρ) ∅ *
          weightedSum (pairsAfter Z s ρ) as fun ρs => F (ρ :: ρs)) else 0 := by
      intro ρ'
      rw [mulConstant_empty_right, mul_right_comm (a.coeffAt s ρ),
        coeffAt_mul_chordElement_coeffAt]
      by_cases h : ρ' = ρ
      · subst h; rw [if_pos rfl, if_pos rfl, mul_assoc]
      · rw [if_neg h, if_neg h, zero_mul, zero_mul]
    exact (Finset.sum_congr rfl fun ρ' _ => hterm ρ').trans (by simp [hρ])
  rw [hT, sum_sets_eq, h0, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun ρ hρ => ?_)
  rw [sum_sets_eq, h1 ρ (Finset.mem_filter.1 hρ).2, Finset.mul_sum]
  refine congrArg (HAdd.hAdd _) ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, weightedSum_sum, weightedSum_mul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  by_cases h : mulConstant Z s ρ σ ρ' = 0
  · simp [h]
  · rw [pairsAfter_of_mulConstant h]
    ring

/-- **The multiplied inputs.** -/
theorem sum_weightedSum_mul : ∀ (as : List (MatchedAlgebra Z)) (a : MatchedAlgebra Z)
    (s : Finset (Fin (2 * k))) (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
    ∑ l : Fin ((a :: as).length - 1), weightedSum s ((a :: as).take (l : ℕ) ++
        ((a :: as)[(l : ℕ)]'(by omega) * (a :: as)[(l : ℕ) + 1]'(by omega)) ::
          (a :: as).drop ((l : ℕ) + 2)) F =
      a.coeffAt s ∅ * weightedSum s as F + chordLastTerm s (a :: as) F +
        weightedSum s (a :: as) fun ρs => chordMergeTerms Z s ρs F
  | [], a, s, F => by
    simp [weightedSum_nil, weightedSum_cons, chordLastTerm, chordMergeTerms,
      CharTwo.add_self_eq_zero]
  | b :: as, a, s, F => by
    refine (Fin.sum_univ_succ (n := as.length) _).trans ?_
    simp only [Fin.val_zero, List.take_zero, List.nil_append, List.getElem_cons_zero,
      List.getElem_cons_succ, zero_add, List.drop_succ_cons, List.drop_zero, Fin.val_succ,
      List.take_succ_cons, List.cons_append]
    have key : ∀ ρ, ∑ l : Fin as.length, a.coeffAt s ρ * weightedSum (pairsAfter Z s ρ)
        ((b :: as).take (l : ℕ) ++
          ((b :: as)[(l : ℕ)]'(Nat.lt_succ_of_lt l.2) *
            as[(l : ℕ)]) :: as.drop ((l : ℕ) + 1))
        (fun t => F (ρ :: t)) =
      a.coeffAt s ρ * (b.coeffAt (pairsAfter Z s ρ) ∅ *
          (weightedSum (pairsAfter Z s ρ) as fun t => F (ρ :: t)) +
        chordLastTerm (pairsAfter Z s ρ) (b :: as) (fun t => F (ρ :: t)) +
        weightedSum (pairsAfter Z s ρ) (b :: as) fun ρs =>
          chordMergeTerms Z (pairsAfter Z s ρ) ρs fun t => F (ρ :: t)) := fun ρ => by
      rw [← Finset.mul_sum]
      exact congrArg _ (sum_weightedSum_mul as b (pairsAfter Z s ρ) fun t => F (ρ :: t))
    rw [weightedSum_mul_cons]
    simp only [weightedSum_cons (a := a)]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun ρ _ => key ρ]
    simp only [chordLastTerm, weightedSum_cons (a := b), chordMergeTerms, weightedSum_add, mul_add,
      Finset.sum_add_distrib]
    grind

end BorderedFloer

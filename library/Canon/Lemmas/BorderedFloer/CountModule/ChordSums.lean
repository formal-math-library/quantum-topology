/-
Sums over sequences of sets of chords weighted by the coefficients of the inputs.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Constants
import Canon.Lemmas.BorderedFloer.CountModule.Module

/-!
# Weighted sums over sequences of sets of chords

The operations of the counts are sums of counts weighted by the coefficients of the inputs along a
sequence of non-empty sets of chords.  Such sums unfold one input at a time, and a product of two of
them is one sum over the joined sequences when the first function only sees sequences that end in
the pairs at which the second sum starts.

## Main results

* `BorderedFloer.weightedSum_cons`: unfolding one input.
* `BorderedFloer.weightedSum_mul`: the product of two weighted sums.
-/

open Finset

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A sum over sequences of one more set of chords. -/
theorem chordSum_succ {R : Type*} [AddCommMonoid R] (n : ℕ)
    (G : List (Finset (Fin (4 * k) × Fin (4 * k))) → R) :
    chordSum (n + 1) G =
      ∑ ρ ∈ univ.filter Finset.Nonempty, chordSum n fun ρs => G (ρ :: ρs) := by
  classical
  simp only [chordSum, Finset.sum_filter]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Finset (Fin (4 * k) × Fin (4 * k))).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hρ : ρ.Nonempty <;> simp [Fin.forall_fin_succ, List.ofFn_succ, hρ]

/-- The sum over sequences of non-empty sets of chords of a function times the coefficients of the
inputs along the sequence. -/
noncomputable def weightedSum (s : Finset (Fin (2 * k))) (as : List (MatchedAlgebra Z))
    (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) : ZMod 2 :=
  chordSum as.length fun ρs => F ρs * inputProduct Z s as ρs

/-- Without inputs the sum is the value at the empty sequence. -/
theorem weightedSum_nil (s : Finset (Fin (2 * k)))
    (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    weightedSum (Z := Z) s [] F = F [] := by
  simp [weightedSum, chordSum, inputProduct]

/-- **One input at a time.** -/
theorem weightedSum_cons (s : Finset (Fin (2 * k))) (a : MatchedAlgebra Z)
    (as : List (MatchedAlgebra Z)) (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    weightedSum s (a :: as) F = ∑ ρ ∈ univ.filter Finset.Nonempty,
      a.coeffAt s ρ * weightedSum (pairsAfter Z s ρ) as fun ρs => F (ρ :: ρs) := by
  rw [weightedSum, List.length_cons, chordSum_succ]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [weightedSum, chordSum, Finset.mul_sum, inputProduct]
  exact Finset.sum_congr rfl fun ρs _ => mul_left_comm _ _ _

/-- A scalar comes out of the sum. -/
theorem weightedSum_mul_left (c : ZMod 2) (s : Finset (Fin (2 * k)))
    (as : List (MatchedAlgebra Z)) (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    weightedSum s as (fun ρs => c * F ρs) = c * weightedSum s as F := by
  simp only [weightedSum, chordSum, Finset.mul_sum, mul_assoc]

/-- The sum is additive in the function. -/
theorem weightedSum_add (s : Finset (Fin (2 * k))) (as : List (MatchedAlgebra Z))
    (F G : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    weightedSum s as (fun ρs => F ρs + G ρs) = weightedSum s as F + weightedSum s as G := by
  simp only [weightedSum, add_mul, chordSum_add]

/-- The sum commutes with finite sums of functions. -/
theorem weightedSum_sum {ι : Type*} (I : Finset ι) (s : Finset (Fin (2 * k)))
    (as : List (MatchedAlgebra Z))
    (F : ι → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    weightedSum s as (fun ρs => ∑ i ∈ I, F i ρs) = ∑ i ∈ I, weightedSum s as (F i) := by
  simp only [weightedSum, chordSum, Finset.sum_mul]
  exact Finset.sum_comm

/-- **A product of two weighted sums.** -/
theorem weightedSum_mul (t : Finset (Fin (2 * k))) (q : List (MatchedAlgebra Z))
    (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) :
    ∀ (p : List (MatchedAlgebra Z)) (s : Finset (Fin (2 * k)))
      (G : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2),
      (∀ ρs, G ρs ≠ 0 → occupiedAfter Z s ρs = t) →
      weightedSum s p G * weightedSum t q F =
        weightedSum s (p ++ q) fun ρs => G (ρs.take p.length) * F (ρs.drop p.length)
  | [], s, G, h => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero,
      weightedSum_mul_left, weightedSum_nil]
    by_cases hG : G [] = 0
    · simp [hG]
    · obtain rfl : s = t := h [] hG
      rfl
  | a :: p, s, G, h => by
    simp only [List.cons_append, weightedSum_cons, Finset.sum_mul, List.length_cons,
      List.take_succ_cons, List.drop_succ_cons]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [mul_assoc, weightedSum_mul t q F p (pairsAfter Z s ρ) (fun ρs => G (ρ :: ρs))]
    exact fun ρs hρs => h (ρ :: ρs) hρs

end BorderedFloer

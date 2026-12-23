/-
The Alexander grading of an adapted bimodule.
-/
import Canon.BorderedKnot.Bimodule
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Alexander degrees from the balance on the arcs

If a grading of a bimodule lifts to the arcs of a one-manifold and is balanced on every arc by
the weights of the inputs and the output, then its operations have Alexander degree zero.

## Main results

* `BorderedKnot.DAOperations.alexander_of_balance`: the Alexander degree.
* `BorderedKnot.sum_alexander_eq`: the Alexander grading of a list of inputs.
-/

namespace BorderedKnot

open SliceAlgebra

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- The Alexander gradings of the inputs add up to their weights counted with signs. -/
theorem sum_alexander_eq (as : List (PureElement m₁ k₁ S₁)) :
    (as.map PureElement.alexander).sum = ∑ t ∈ Finset.Icc 1 m₁,
      (if t ∈ S₁ then -1 else 1) * ((DAOperations.inputWeight as t : ℚ) / 2) := by
  induction as with
  | nil => simp [DAOperations.inputWeight]
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, PureElement.alexander, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [DAOperations.inputWeight, List.map_cons, List.sum_cons, Nat.cast_add]
    ring

/-- A sum over the boundary points of the values at partners is the sum of the values. -/
theorem sum_boundaryPoints_comp {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hW : DAOperations.IsOrientedMatching m₂ S₂ m₁ S₁ W) (f : ℕ ⊕ ℕ → ℚ) :
    ∑ p ∈ DAOperations.boundaryPoints m₂ m₁, f (W p) =
      ∑ p ∈ DAOperations.boundaryPoints m₂ m₁, f p :=
  Finset.sum_nbij' W W (fun p hp => (hW p hp).1) (fun p hp => (hW p hp).1)
    (fun p hp => (hW p hp).2.1) (fun p hp => (hW p hp).2.1) fun _ _ => rfl

/-- Balance on every arc gives Alexander degree zero. -/
theorem DAOperations.alexander_of_balance (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) (gr : X.Gen → ℕ ⊕ ℕ → ℚ)
    (hA : ∀ x, X.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2) (x y : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (b : PureElement m₂ k₂ S₂)
    (h : ∀ p ∈ boundaryPoints m₂ m₁,
      let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
        (fun t => if t ∈ S₁ then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
      gr x p + (σ p * inp p + σ (W p) * inp (W p)) =
        gr y p + (σ p * out p + σ (W p) * out (W p))) :
    b.alexander + X.alexander y = X.alexander x + (as.map PureElement.alexander).sum := by
  have hsum := Finset.sum_congr rfl h
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_boundaryPoints_comp hW fun p => Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
      (fun t => if t ∈ S₁ then -1 else 1) p *
        Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2) p,
    sum_boundaryPoints_comp hW fun p => Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
      (fun t => if t ∈ S₁ then -1 else 1) p *
        Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0) p] at hsum
  simp only [boundaryPoints, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add] at hsum
  rw [hA, hA, sum_alexander_eq, PureElement.alexander]
  simp only [boundaryPoints, Finset.sum_disjSum]
  linarith

end BorderedKnot

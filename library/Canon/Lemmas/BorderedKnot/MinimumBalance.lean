/-
Weights through the product of a minimum with two crossings.
-/
import Canon.Lemmas.BorderedKnot.BoxBimodule
import Canon.Lemmas.BorderedKnot.CrossingGradings
import Canon.Lemmas.BorderedKnot.MinimumGenerators

/-!
# Weights behind a minimum

A bimodule of a minimum is flat when the weights at the two ends agree and the others pass
through unchanged.  Behind a flat minimum at `p` the two crossings shift the weights by the
refined gradings of their corners; for a minimum at `p + 1` only two of these sums matter.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumStack.balance`: the weights of a term of the product.
* `BorderedKnot.MinimumStack.unpaired_gradings`: the gradings of the remaining generators vanish.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

variable {m k : ℕ} {S : Finset ℕ}

/-- The shifts of weights add up along corners. -/
theorem crossingShift_add (i : ℕ) (A B C : Corner) (t : ℕ) :
    crossingShift i A B t + crossingShift i B C t = crossingShift i A C t := by
  cases A <;> cases B <;> cases C <;> simp [crossingShift, Corner.grading] <;> split_ifs <;> rfl

open Classical in
/-- The weights put out along steps of a positive crossing. -/
theorem positiveCrossing_steps_weight {i : ℕ} (steps : List (positiveCrossing m k S i).Step)
    (X Y : CrossingState m k i) (h : (positiveCrossing m k S i).pathCoeff X steps Y ≠ 0) (t : ℕ) :
    (inputWeight ((positiveCrossing m k S i).outputsOf steps) t : ℤ) =
      inputWeight (steps.map fun s => s.1).flatten (Equiv.swap i (i + 1) t) +
        crossingShift i X.corner Y.corner t :=
  path_induction (Y := positiveCrossing m k S i) (fun X u l Y => (inputWeight l t : ℤ) =
      inputWeight u (Equiv.swap i (i + 1) t) +
        crossingShift i (CrossingState.corner X) (CrossingState.corner Y) t)
    (fun X => by
      have := crossingShift_add i (CrossingState.corner X) (CrossingState.corner X)
        (CrossingState.corner X) t
      simp [inputWeight]
      omega)
    (fun X u b Z v l Y hb hv => by
      have h1 := (positiveCrossing_coeff_cases hb).2.2.2.1 t
      have h2 := crossingShift_add i (CrossingState.corner X) (CrossingState.corner Z)
        (CrossingState.corner Y) t
      simp only [inputWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        Nat.cast_add] at hv h1 ⊢
      omega) steps X Y h

/-- The weights at the two ends agree on each term and the others pass through. -/
def IsFlatMinimum {S₂ : Finset ℕ} (c : ℕ) (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop :=
  ∀ x as y, ∀ b : PureElement (m - 2) (k - 1) S₂, coeff (M.op x as y) b ≠ 0 →
    inputWeight as c = inputWeight as (c + 1) ∧
      ∀ t ∈ Finset.Icc 1 (m - 2), b.totalWeight t = inputWeight as (shiftUp c t)

namespace MinimumStack

variable {p : ℕ} {S₂ : Finset ℕ}
variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- The grading of a kind on the arc of the cup. -/
def capGrade (q : Corner × Corner) : ℤ :=
  q.2.grading.1 - q.1.grading.1

/-- The grading of a kind on the strand that runs through both crossings. -/
def throughGrade (q : Corner × Corner) : ℤ :=
  q.2.grading.2 + q.1.grading.2

/-- The weights of a term of the product. -/
theorem balance (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hflat : IsFlatMinimum p (inner S f))
    {g h : (stack (inner S f)).Gen} {as : List (PureElement m k S)}
    {b : PureElement (m - 2) (k - 1) S₂} (hb : coeff ((stack (inner S f)).op g as h) b ≠ 0) :
    2 * (inputWeight as (p + 1) : ℤ) + capGrade (kind g) =
        2 * inputWeight as (p + 1 + 1) + capGrade (kind h) ∧
      2 * (b.totalWeight p : ℤ) =
        2 * inputWeight as p + throughGrade (kind g) - throughGrade (kind h) ∧
      ∀ t ∈ Finset.Icc 1 (m - 2), t ≠ p → b.totalWeight t = inputWeight as (shiftUp (p + 1) t) := by
  classical
  obtain ⟨sB, hflB, hpB, hbB⟩ := exists_steps_of_box hb
  obtain ⟨sA, hflA, hpA, hbA⟩ := exists_steps_of_box hbB
  have hwB := positiveCrossing_steps_weight sB _ _ hpB
  have hwA := positiveCrossing_steps_weight sA _ _ hpA
  rw [hflB] at hwB
  rw [hflA] at hwA
  obtain ⟨hcap, hthrough⟩ := hflat _ _ _ b hbA
  set l := (positiveCrossing m k (betweenPoints p S) (p + 1)).outputsOf sA
  have key : ∀ t, (inputWeight l t : ℤ) =
      inputWeight as (Equiv.swap p (p + 1) (Equiv.swap (p + 1) (p + 1 + 1) t)) +
        crossingShift p (kind g).2 (kind h).2 (Equiv.swap (p + 1) (p + 1 + 1) t) +
          crossingShift (p + 1) (kind g).1 (kind h).1 t := fun t => by
    rw [hwA t]
    exact congrArg (· + _) (hwB _)
  have hpar : ∀ A B : Corner, 2 * ((A.grading.1 - B.grading.1) / 2) = A.grading.1 - B.grading.1 ∧
      2 * ((A.grading.2 - B.grading.2) / 2) = A.grading.2 - B.grading.2 := fun A B => by
    cases A <;> cases B <;> decide
  have s1 : ∀ t, t ≠ p + 1 → t ≠ p + 1 + 1 → Equiv.swap (p + 1) (p + 1 + 1) t = t := fun t a b =>
    Equiv.swap_apply_of_ne_of_ne a b
  have s2 : ∀ t, t ≠ p → t ≠ p + 1 → Equiv.swap p (p + 1) t = t := fun t a b =>
    Equiv.swap_apply_of_ne_of_ne a b
  have h1 := (hpar (kind g).2 (kind h).2)
  have h2 := (hpar (kind g).1 (kind h).1)
  refine ⟨?_, ?_, fun t ht hne => ?_⟩
  · have e1 := key p
    have e2 := key (p + 1)
    rw [s1 p (by omega) (by omega), Equiv.swap_apply_left] at e1
    rw [Equiv.swap_apply_left, s2 _ (by omega) (by omega)] at e2
    simp only [crossingShift, show p ≠ p + 1 by omega, show p ≠ p + 1 + 1 by omega,
      show p + 1 + 1 ≠ p by omega, show p + 1 + 1 ≠ p + 1 by omega, if_true, if_false] at e1 e2
    unfold capGrade
    omega
  · rw [hthrough p (Finset.mem_Icc.2 ⟨hp, by omega⟩),
      show shiftUp p p = p + 1 + 1 by simp [shiftUp]]
    have e := key (p + 1 + 1)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right] at e
    simp only [crossingShift, show p + 1 + 1 ≠ p + 1 by omega, show p + 1 ≠ p by omega,
      if_true, if_false] at e
    unfold throughGrade
    omega
  · rw [hthrough t ht]
    have hs : shiftUp p t = shiftUp (p + 1) t ∧ (shiftUp p t < p ∨ p + 1 + 1 < shiftUp p t) := by
      simp only [shiftUp]; split_ifs <;> omega
    have e := key (shiftUp p t)
    rw [s1 _ (by omega) (by omega), s2 _ (by omega) (by omega)] at e
    simp only [crossingShift, show shiftUp p t ≠ p by omega, show shiftUp p t ≠ p + 1 by omega,
      show shiftUp p t ≠ p + 1 + 1 by omega, if_false, add_zero] at e
    rw [← hs.1]
    omega

/-- The upward points at the two crossings. -/
theorem mem_points :
    (p ∈ betweenPoints p S ↔ p + 1 ∈ S) ∧ (p + 1 ∈ betweenPoints p S ↔ p ∈ S) ∧
      (p + 1 ∈ innerPoints p S ↔ p + 1 + 1 ∈ S) ∧ (p + 1 + 1 ∈ innerPoints p S ↔ p ∈ S) := by
  simp only [mem_image_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show p + 1 + 1 ≠ p by omega) (show p + 1 + 1 ≠ p + 1 by omega),
    and_self]

/-- The gradings of the remaining generators vanish. -/
theorem unpaired_gradings (hS : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) {g : (stack (inner S f)).Gen}
    (hg : kind g = (.west, .north) ∨ kind g = (.east, .south)) :
    (stack (inner S f)).maslov g = 0 ∧ (stack (inner S f)).alexander g = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_points (p := p) (S := S)
  show 0 + (kind g).1.maslov (innerPoints p S) (p + 1) +
      (kind g).2.maslov (betweenPoints p S) p = 0 ∧
    0 + (kind g).1.alexander (innerPoints p S) (p + 1) +
      (kind g).2.alexander (betweenPoints p S) p = 0
  by_cases ha : p + 1 ∈ S <;> by_cases hb : p ∈ S <;>
    simp only [ha, true_iff, false_iff, not_not] at hS <;>
    rcases hg with e | e <;> rw [e] <;>
    simp [Corner.maslov, Corner.alexander, Corner.betweenOutgoing, Corner.positiveSign,
      Corner.grading, h1, h2, h3, h4, ha, hb, hS] <;>
    norm_num

end MinimumStack

end BorderedKnot

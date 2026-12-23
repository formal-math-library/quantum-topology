/-
The generators of the crossing bimodules and the transfer of Kauffman's state weights.
-/
import Canon.BorderedKnot.Crossing
import Canon.Lemmas.BorderedKnot.StateSum.Pieces
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Corners and quadrant weights

A corner of a crossing contributes `(-1) ^ M * u ^ (2 * A)` to the state sum, with `M` and `A` the
gradings of its generator.  These are the weights of the quadrants of the transfer, and the local
states of a crossing are its corners.

## Main results

* `BorderedKnot.StateSum.exists_cornerWeight`: the weights of the corners.
* `BorderedKnot.StateSum.sum_corner_eq_crossingStep`: the corners over a pair of states.
-/

namespace BorderedKnot.StateSum

open Finset

variable {R : Type*} [CommRing R]

/-- The weight of a corner of a crossing with directions `a`, `b` above it, whose strand from the
bottom left to the top right is the upper one if `cp`. -/
def cornerWeight (u : Rˣ) (a b cp : Bool) : Corner → Rˣ
  | .north => wN u a b cp
  | .south => wS u a b cp
  | .west => wW u a b cp
  | .east => wE u a b cp

/-- **The weights of the corners are their signed gradings.**  `S` are the upward points above
the crossing of the strands `i` and `i + 1`. -/
theorem exists_cornerWeight (u : Rˣ) (S : Finset ℕ) (i : ℕ) (cp : Bool) (q : Corner) :
    ∃ z : ℤ, (z : ℚ) = 2 * ((if cp then 1 else -1) *
        q.alexander (S.image (Equiv.swap i (i + 1))) i) ∧
      (cornerWeight u (decide (i ∈ S)) (decide (i + 1 ∈ S)) cp q : R) =
        ((((if cp then 1 else -1) * q.maslov (S.image (Equiv.swap i (i + 1))) i).negOnePow : ℤ) : R) *
          ((u ^ z : Rˣ) : R) := by
  have h₁ : i ∈ S.image (Equiv.swap i (i + 1)) ↔ i + 1 ∈ S := by
    constructor
    · intro h
      obtain ⟨t, ht, e⟩ := mem_image.1 h
      exact (Equiv.injective _ (e.trans (Equiv.swap_apply_right i (i + 1)).symm)) ▸ ht
    · exact fun h => mem_image.2 ⟨i + 1, h, Equiv.swap_apply_right _ _⟩
  have h₂ : i + 1 ∈ S.image (Equiv.swap i (i + 1)) ↔ i ∈ S := by
    constructor
    · intro h
      obtain ⟨t, ht, e⟩ := mem_image.1 h
      exact (Equiv.injective _ (e.trans (Equiv.swap_apply_left i (i + 1)).symm)) ▸ ht
    · exact fun h => mem_image.2 ⟨i, h, Equiv.swap_apply_left _ _⟩
  refine ⟨(if cp then 1 else -1) * (((if i + 1 ∈ S then -1 else 1) * q.grading.1 +
    (if i ∈ S then -1 else 1) * q.grading.2) / 2), ?_, ?_⟩ <;>
    simp only [Corner.alexander, Corner.maslov, Corner.betweenOutgoing, Corner.positiveSign, h₁,
      h₂] <;>
    by_cases ha : i ∈ S <;> by_cases hb : i + 1 ∈ S <;> cases q <;> cases cp <;>
    simp [ha, hb, cornerWeight, wN, wS, wW, wE, quadrant, signUnit, Corner.grading] <;> norm_num

/-- **The local states of a crossing are its corners.** -/
theorem sum_corner_eq_crossingStep (u : Rˣ) {i : ℕ} (hi : 1 ≤ i) (a b cp : Bool) (y x : Finset ℕ) :
    (∑ q : Corner, open Classical in
      if q.Fits i y ∧ q.lowerState i y = x then (cornerWeight u a b cp q : R) else 0) =
      crossingStep u i a b cp y x := by
  classical
  have hwest : (i ∉ y ∧ i - 1 ∈ y) ∧ insert i (y.erase (i - 1)) = x ↔
      y ≠ x ∧ i ∈ x ∧ i - 1 ∉ x ∧ y = insert (i - 1) (x.erase i) := by
    constructor
    · rintro ⟨⟨h₁, h₂⟩, rfl⟩
      refine ⟨fun e => h₁ (e ▸ mem_insert_self _ _), mem_insert_self _ _, ?_, ?_⟩
      · simp; omega
      · rw [erase_insert (fun h => h₁ (mem_of_mem_erase h)), insert_erase h₂]
    · rintro ⟨-, h₁, h₂, rfl⟩
      refine ⟨⟨?_, mem_insert_self _ _⟩, ?_⟩
      · simp; omega
      · rw [erase_insert (fun h => h₂ (mem_of_mem_erase h)), insert_erase h₁]
  have heast : (i ∉ y ∧ i + 1 ∈ y) ∧ insert i (y.erase (i + 1)) = x ↔
      y ≠ x ∧ i ∈ x ∧ i + 1 ∉ x ∧ y = insert (i + 1) (x.erase i) := by
    constructor
    · rintro ⟨⟨h₁, h₂⟩, rfl⟩
      refine ⟨fun e => h₁ (e ▸ mem_insert_self _ _), mem_insert_self _ _, ?_, ?_⟩
      · simp
      · rw [erase_insert (fun h => h₁ (mem_of_mem_erase h)), insert_erase h₂]
    · rintro ⟨-, h₁, h₂, rfl⟩
      refine ⟨⟨?_, mem_insert_self _ _⟩, ?_⟩
      · simp
      · rw [erase_insert (fun h => h₂ (mem_of_mem_erase h)), insert_erase h₁]
  rw [show (univ : Finset Corner) = {.north, .south, .west, .east} from rfl]
  simp only [sum_insert, mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    sum_singleton, Corner.Fits, Corner.lowerState, cornerWeight]
  rw [crossingStep]
  simp only [hwest, heast]
  rcases eq_or_ne y x with rfl | hne
  · by_cases hy : i ∈ y <;> simp [hy]
  · by_cases hix : i ∈ x
    · by_cases hW : i - 1 ∉ x ∧ y = insert (i - 1) (x.erase i)
      · have hE : ¬(i + 1 ∉ x ∧ y = insert (i + 1) (x.erase i)) := fun ⟨h, e⟩ => by
          have hm : i - 1 ∈ insert (i + 1) (x.erase i) := e ▸ hW.2 ▸ mem_insert_self _ _
          rcases mem_insert.1 hm with h' | h'
          · omega
          · exact hW.1 (mem_of_mem_erase h')
        simp [hne, hix, hW.1, ← hW.2, hE]
      · simp [hne, hix, hW]
    · simp [hne, hix]

end BorderedKnot.StateSum

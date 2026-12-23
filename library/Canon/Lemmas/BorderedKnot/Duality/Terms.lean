/-
The terms of a lift.
-/
import Canon.Lemmas.BorderedKnot.Duality.Recursion
import Canon.Lemmas.BorderedKnot.CrossingGradings

/-!
# The terms of a lift

Every term of a lift comes from a value of `g` on the projection of its word, or from a term of
`c`, or from the product of a term of the operations and a term of the lift, at a list that the
homotopy gives.  So a property of terms that passes along these three steps holds for all.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.lift_induction`: induction on the terms of a lift.
-/

namespace BorderedKnot.Duality

open Coefficients SliceAlgebra Finsupp

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {G Ξ : Type*}

/-- A term of a linear combination is a term of one of the elements combined. -/
theorem exists_term_of_linearCombination {X : Type*} {f : X → SliceAlgebra m₂ k₂ S₂}
    {v : X →₀ ZMod 2} {b : PureElement m₂ k₂ S₂}
    (h : coeff (Finsupp.linearCombination (ZMod 2) f v) b ≠ 0) :
    ∃ a ∈ v.support, coeff (f a) b ≠ 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_eq, map_sum, Finsupp.finsetSum_apply]
    at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨a, ha, fun e => hne ?_⟩
  rw [coeff_eq] at e
  rw [map_smul, Finsupp.smul_apply, e, smul_zero]

/-- A term of a composite is a product of terms at a cut. -/
theorem exists_term_of_compose [Fintype G] {φ ψ : Family G m₂ k₂ S₂ m₁ k₁ S₁} {x y : G}
    {w : List (PureElement m₁ k₁ S₁)} {b : PureElement m₂ k₂ S₂}
    (h : coeff (compose φ ψ x w y) b ≠ 0) :
    ∃ u v z p q, u ++ v = w ∧ coeff (φ x u z) p ≠ 0 ∧ coeff (ψ z v y) q ≠ 0 ∧
      PureElement.mul p q = some b := by
  rw [compose, splitSum_eq_sum, coeff_eq, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_sum, Finsupp.finsetSum_apply] at hj
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_mul_of_coeff_ne_zero (r := b) hz
  exact ⟨_, _, z, p, q, List.take_append_drop j w, hp, hq, hpq⟩

variable [Fintype G] {R : Retraction m₁ k₁ S₁ Ξ} {st : G → IdemState m₁ k₁}
  {T c : Family G m₂ k₂ S₂ m₁ k₁ S₁} {g : G → Ξ → G → SliceAlgebra m₂ k₂ S₂}

/-- A property of terms that passes along the steps of the recursion holds for the lift. -/
theorem lift_induction
    (Good : G → List (PureElement m₁ k₁ S₁) → G → PureElement m₂ k₂ S₂ → Prop)
    (root : ∀ x w y ξ b, IsWord (st x) w (st y) → ξ ∈ (R.proj (st x) (st y) w).support →
      coeff (g x ξ y) b ≠ 0 → Good x w y b)
    (const : ∀ x w w' y b, IsWord (st x) w (st y) →
      w' ∈ (R.homotopy (st x) (st y) w).support → coeff (c x w' y) b ≠ 0 → Good x w y b)
    (left : ∀ x w y u v z p q b, IsWord (st x) w (st y) →
      u ++ v ∈ (R.homotopy (st x) (st y) w).support → coeff (T x u z) p ≠ 0 → Good z v y q →
      PureElement.mul p q = some b → Good x w y b)
    (right : ∀ x w y u v z p q b, IsWord (st x) w (st y) →
      u ++ v ∈ (R.homotopy (st x) (st y) w).support → Good x u z p → coeff (T z v y) q ≠ 0 →
      PureElement.mul p q = some b → Good x w y b)
    (x : G) (w : List (PureElement m₁ k₁ S₁)) (y : G) (b : PureElement m₂ k₂ S₂)
    (h : coeff (lift R st T c g x w y) b ≠ 0) : IsWord (st x) w (st y) ∧ Good x w y b := by
  induction hd : depth w using Nat.strong_induction_on generalizing x w y b with
  | _ n ih =>
    have hw : IsWord (st x) w (st y) := by
      by_contra hw
      exact h (by rw [lift_eq_zero hw]; simp [coeff_eq])
    refine ⟨hw, ?_⟩
    rw [lift_apply hw] at h
    rcases coeff_add_ne_zero h with h | h
    · obtain ⟨ξ, hξ, hb⟩ := exists_term_of_linearCombination h
      exact root x w y ξ b hw hξ hb
    obtain ⟨w', hw', hb⟩ := exists_term_of_linearCombination h
    rcases coeff_add_ne_zero hb with hb | hb
    · exact const x w w' y b hw hw' hb
    rcases coeff_add_ne_zero hb with hb | hb
    · obtain ⟨u, v, z, p, q, huv, hp, hq, hpq⟩ := exists_term_of_compose hb
      have := (depth_part_lt hw hw' huv).2
      exact left x w y u v z p q b hw (huv ▸ hw') hp
        (ih (depth v) (by omega) z v y q hq rfl).2 hpq
    · obtain ⟨u, v, z, p, q, huv, hp, hq, hpq⟩ := exists_term_of_compose hb
      have := (depth_part_lt hw hw' huv).1
      exact right x w y u v z p q b hw (huv ▸ hw')
        (ih (depth u) (by omega) x u z p hp rfl).2 hq hpq

end BorderedKnot.Duality

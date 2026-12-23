/-
The order of integration in a double integral of cochains.
-/
import Canon.Lemmas.SSet.Cochain
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Module

/-!
# The order of integration

A cochain of `(X ⊗ Δ[1]) ⊗ Δ[1]` is integrated along both intervals. Exchanging the intervals
changes the sign.

## Main statements

* `ComplementaryLemmas.StableCocycle.prismCochain_flip`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet

namespace ComplementaryLemmas.StableCocycle

variable {V : Type u} [AddCommGroup V] {X : SSet.{u}} {n : ℕ}

/-- The exchange of the two intervals. -/
def flip (p : ((X ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋n⦌) : ((X ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋n⦌ :=
  ((p.1.1, p.2), p.1.2)

/-- Exchanging twice does nothing. -/
theorem flip_flip (p : ((X ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋n⦌) : flip (flip p) = p :=
  rfl

/-- The simplices of a double prism come in pairs that are exchanged with the two intervals. -/
theorem prismSimplex_prismSimplex (x : X _⦋n⦌) {k l : Fin (n + 1)} (h : l ≤ k) :
    prismSimplex l.castSucc (prismSimplex k x) = flip (prismSimplex k.succ (prismSimplex l x)) :=
  Prod.ext (Prod.ext (σ_comp_σ_apply h x)
    (stdSimplex.σ_objMk₁_of_lt _ _ (show (l : ℕ) < k + 1 from Nat.lt_succ_of_le h)))
    (stdSimplex.σ_objMk₁_of_le _ _ (show (l : ℕ) + 1 ≤ k + 1 from Nat.succ_le_succ h)).symm

/-- A double sum over an index and one more index, sorted by their order. -/
theorem sum_sum_eq (f : Fin (n + 1) → Fin (n + 2) → V) : ∑ k, ∑ l, f k l =
    ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), if l ≤ k then f k l.castSucc + f l k.succ else 0 := by
  have h (k : Fin (n + 1)) : ∑ l, f k l = (∑ l : Fin (n + 1), if l ≤ k then f k l.castSucc else 0) +
      ∑ l : Fin (n + 1), if k ≤ l then f k l.succ else 0 := by
    have h₁ := Fin.sum_univ_castSucc fun l => if l ≤ k.castSucc then f k l else 0
    have h₂ := Fin.sum_univ_succ fun l => if k.castSucc < l then f k l else 0
    rw [if_neg (not_le.2 k.castSucc_lt_last), add_zero] at h₁
    rw [if_neg (Fin.not_lt_zero _), zero_add] at h₂
    simp only [Fin.castSucc_le_castSucc_iff, Fin.castSucc_lt_succ_iff] at h₁ h₂
    rw [← h₁, ← h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l ≤ k.castSucc
    · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
    · rw [if_neg h, if_pos (not_le.1 h), zero_add]
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => if k ≤ l then f k l.succ else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- Exchanging the two intervals changes the sign of a double integral. -/
theorem prismCochain_flip (ω : ((X ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋n + 2⦌ → V) :
    prismCochain (prismCochain (ω ∘ flip)) = -prismCochain (prismCochain ω) := by
  funext x
  simp only [prismCochain, Finset.smul_sum, Pi.neg_apply]
  rw [sum_sum_eq, sum_sum_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · have h' := prismSimplex_prismSimplex x h
    simp only [Function.comp_apply, h', flip_flip, Fin.val_castSucc, Fin.val_succ, pow_succ]
    module
  · simp

end ComplementaryLemmas.StableCocycle

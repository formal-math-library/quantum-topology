import Canon.Anyon.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The protected space of an even number of vortices

On the page a pair of vortices shares one fermionic mode, so that `2 n` vortices have a protected
space of dimension `2 ^ n`, one half of which has an even number of fermions. The basis vectors of
this space are the possible outcomes of fusing the vortices one after the other. We count them by
the fusion rules of the library.

* `card_outcomes`: there are `2 ^ n` sequences of outcomes for `2 n` vortices.
* `card_outcomes_one`: for `2 (n + 1)` vortices `2 ^ n` of them end in the vacuum.
-/

namespace Checks.VortexStates

open Anyon Anyon.Ising

/-- The outcomes of fusing `m` vortices one after the other to a particle of type `a`, so that the
last outcome is `c`. -/
def outcomes (m : ℕ) (a c : Ising) : Finset (Fin (m + 1) → Ising) :=
  Finset.univ.filter fun e => e 0 = a ∧ e (Fin.last m) = c ∧
    ∀ i : Fin m, fusion (e i.castSucc) σ (e i.succ)

/-- The outcomes are counted by the first of them. -/
theorem card_outcomes_succ (m : ℕ) (a c : Ising) :
    (outcomes (m + 1) a c).card = ∑ b, if fusion a σ b then (outcomes m b c).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e 1) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · refine Finset.card_bij' (fun e _ => Fin.tail e) (fun e _ => Fin.cons a e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨⟨-, h2, h3⟩, h4⟩ := he
      exact ⟨h4, h2, fun i => h3 i.succ⟩
    · intro e he
      simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨h1, h2, h3⟩ := he
      refine ⟨⟨rfl, h2, fun i => ?_⟩, h1⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h1]
        exact h
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact h3 j
    · intro e he
      simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [← he.1.1]
      exact Fin.cons_self_tail e
    · intro e _
      exact Fin.tail_cons _ _
  · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun e he => h ?_)
    simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨h1, -, h3⟩, h4⟩ := he
    have := h3 0
    rwa [Fin.castSucc_zero, h1, Fin.succ_zero_eq_one, h4] at this

/-- With two more vortices there are as many outcomes from the vacuum as from the fermion: those
from the vacuum and those from the fermion before. -/
theorem card_outcomes_add_two (m : ℕ) (c : Ising) :
    (outcomes (m + 2) one c).card = (outcomes m one c).card + (outcomes m ε c).card ∧
      (outcomes (m + 2) ε c).card = (outcomes m one c).card + (outcomes m ε c).card := by
  have hsum : ∀ f : Ising → ℕ, ∑ b, f b = f one + f ε + f σ := fun f => by
    rw [show (Finset.univ : Finset Ising) = {one, ε, σ} from rfl]
    simp [add_assoc]
  constructor <;> simp [card_outcomes_succ, hsum, fusion]

/-- Of the outcomes for an even number of vortices that start in the vacuum, one half end in the
vacuum: there are `2 ^ n` of them for `2 (n + 1)` vortices. As many end in the fermion, and none in
a vortex. -/
theorem card_outcomes_one (n : ℕ) :
    (outcomes (2 * (n + 1)) one one).card = 2 ^ n ∧
      (outcomes (2 * (n + 1)) one ε).card = 2 ^ n ∧ (outcomes (2 * (n + 1)) one σ).card = 0 := by
  have key : ∀ c, (c = one ∨ c = ε → (outcomes (2 * (n + 1)) one c).card = 2 ^ n ∧
      (outcomes (2 * (n + 1)) ε c).card = 2 ^ n) ∧ (c = σ →
        (outcomes (2 * (n + 1)) one c).card = 0 ∧ (outcomes (2 * (n + 1)) ε c).card = 0) := by
    intro c
    induction n with
    | zero => revert c; decide
    | succ n ih =>
      rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by ring]
      simp only [card_outcomes_add_two]
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [(ih.1 hc).1, (ih.1 hc).2, pow_succ]
        omega
      · rw [(ih.2 hc).1, (ih.2 hc).2]
        omega
  exact ⟨((key one).1 (by simp)).1, ((key ε).1 (by simp)).1, ((key σ).2 rfl).1⟩

/-- The protected space of `2 n` vortices has the dimension `2 ^ n`: this is the number of all
sequences of outcomes of fusing them one after the other, beginning with the vacuum. -/
theorem card_outcomes (n : ℕ) :
    (Finset.univ.filter fun e : Fin (2 * n + 1) → Ising =>
      e 0 = one ∧ ∀ i : Fin (2 * n), fusion (e i.castSucc) σ (e i.succ)).card = 2 ^ n := by
  cases n with
  | zero => decide
  | succ n =>
    have hall : ∀ a : Ising, a ∈ ({one, ε, σ} : Finset Ising) := by decide
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e (Fin.last _)) fun e _ => hall _]
    have h : ∀ c, ((Finset.univ.filter fun e : Fin (2 * (n + 1) + 1) → Ising =>
        e 0 = one ∧ ∀ i : Fin (2 * (n + 1)), fusion (e i.castSucc) σ (e i.succ)).filter
          fun e => e (Fin.last _) = c) = outcomes (2 * (n + 1)) one c := by
      intro c
      ext e
      simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    obtain ⟨h1, h2, h3⟩ := card_outcomes_one n
    simp only [h]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2,
      h3, pow_succ]
    ring

end Checks.VortexStates

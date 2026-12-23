/-
The product of the commutators of the pushes of all the handles.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.Central
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.EdgeMoves
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.HandlePushStep

/-!
# The product of the commutators of the pushes

Where the twists of blocks die, the push of the first handle over all the others is a power of the
twist of the first handle times the product of the commutators of the pushes of the handles along
it; the push realises a loop, so where the inner elements die as well, that product is a power of
the twist.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exchange_inv_conj_tail_mem`
* `FiniteTypeFoundations.JohnsonKernel.map_handlePush_eq`
* `FiniteTypeFoundations.JohnsonKernel.map_prod_pushCommutator`
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (blockTwist)

variable {n : ℕ}

/-- The first exchange carries the pushes of the handles behind to those of the next handles. -/
theorem exchange_inv_conj_tail_push : ∀ k ≤ n,
    (exchange (0 : Fin (n + 2)))⁻¹ * tail (n + 2) (push (handlePushA n) k) * exchange 0 =
        push (handlePushA (n + 1)) (k + 1) ∧
      (exchange (0 : Fin (n + 2)))⁻¹ * tail (n + 2) (push (handlePushB n) k) * exchange 0 =
        push (handlePushB (n + 1)) (k + 1)
  | 0, _ => by
    have h3 : 0 + 3 ≤ n + 1 + 2 := by omega
    obtain ⟨fA, fB⟩ := window_handlePushAB (k := 1) (n := n + 1) h3
    have e0 : window h3 (exchange (0 : Fin 2)) = exchange (0 : Fin (n + 2)) :=
      (window_exchange (m := 2) (n := n + 2) (q := 0) h3 0).trans
        (congrArg exchange (Fin.ext (by simp)))
    have e1 : window h3 (exchange (1 : Fin 2)) = shift (n + 1) 1 := by
      rw [window_exchange_eq_shift]; rfl
    have hg : window h3 (gamma (1 : Fin 2)) = gamma (0 : Fin (n + 1)).succ :=
      (window_gamma (m := 2) (n := n + 2) (q := 0) h3 1).trans
        (congrArg gamma (Fin.ext (by simp)))
    have ha : window h3 (alpha (2 : Fin 3)) = alpha (1 : Fin (n + 2)).succ ∧
        window h3 (beta (2 : Fin 3)) = beta (1 : Fin (n + 2)).succ := by
      have e : placeHandle h3 (2 : Fin 3) = (1 : Fin (n + 2)).succ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < n + 1 + 2 by omega)])
      exact e ▸ window_alpha_beta h3 2
    have g3 : tail 2 (gamma (0 : Fin 1)) = gamma (1 : Fin 2) := tail_gamma 0
    have a3 : tail 2 (alpha (1 : Fin 2)) = alpha (2 : Fin 3) ∧
        tail 2 (beta (1 : Fin 2)) = beta (2 : Fin 3) := tail_alpha_beta 1
    have hA : window h3 (tail 2 (handlePushA 0)) = tail (n + 2) (handlePushA n) := by
      simp only [handlePushA_eq, map_mul, g3, a3.1, hg, ha.1, tail_gamma, (tail_alpha_beta _).1]
    have hB : window h3 (tail 2 (handlePushB 0)) = tail (n + 2) (handlePushB n) := by
      simp only [handlePushB_eq, map_mul, map_inv, hA, a3.1, a3.2, ha.1, ha.2,
        (tail_alpha_beta _).1, (tail_alpha_beta _).2]
    have h1 := congrArg (window h3) exchange_inv_conj_tail.1
    have h2 := congrArg (window h3) exchange_inv_conj_tail.2
    simp only [handlePushA₂, handlePushB₂, map_mul, map_inv, e0, e1, hA, hB, fA, fB] at h1 h2
    exact ⟨h1, h2⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := exchange_inv_conj_tail_push k (by omega)
    have ht : tail (n + 2) (shift n (k + 1)) = shift (n + 1) (k + 1 + 1) := by
      rw [show k + 1 = ((⟨k + 1, by omega⟩ : Fin (n + 1)) : ℕ) from rfl, shift_eq,
        tail_exchange_blockTwist.1, ← shift_eq]
      rfl
    have hc : Commute (exchange (0 : Fin (n + 2))) (shift (n + 1) (k + 1 + 1)) := by
      have h2' : 0 + 2 ≤ n + 1 + 2 := by omega
      have h2'' : k + 1 + 1 + 2 ≤ n + 1 + 2 := by omega
      rw [show exchange (0 : Fin (n + 2)) = _ from
          ((window_exchange (m := 1) (n := n + 2) (q := 0) h2' 0).trans
            (congrArg exchange (Fin.ext (by simp)))).symm,
        show shift (n + 1) (k + 1 + 1) = _ from
          (window_exchange_eq_shift (q := k + 1 + 1) h2'' 0).symm]
      exact window_commute _ _ (by omega) _ _
    constructor
    · rw [push_succ (handlePushA n) k, map_mul, map_mul, map_inv, ht,
        push_succ (handlePushA (n + 1)) (k + 1), ← h1]
      simp only [mul_assoc, hc.inv_left.left_comm, hc.inv_right.eq.symm]
    · rw [push_succ (handlePushB n) k, map_mul, map_mul, map_inv, ht,
        push_succ (handlePushB (n + 1)) (k + 1), ← h2]
      simp only [mul_assoc, hc.inv_left.left_comm, hc.inv_right.eq.symm]

/-- The first exchange carries the twist of the second handle to that of the first. -/
theorem exchange_inv_conj_tail_alpha :
    (exchange (0 : Fin (n + 2)))⁻¹ * tail (n + 2) (alpha 0) * exchange 0 = alpha 0 := by
  rw [(tail_alpha_beta _).1, Fin.succ_zero_eq_one, mul_assoc, ← (exchange_mul_first (n + 1)).1,
    inv_mul_cancel_left]

/-- The first exchange carries the pushes along the second handle to pushes along the first. -/
theorem exchange_inv_conj_tail_mem {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) :
    (exchange (0 : Fin (n + 2)))⁻¹ * tail (n + 2) u * exchange 0 ∈ pushGroup (n + 1) := by
  have hc : pushGroup n ≤ (pushGroup (n + 1)).comap
      ((MulAut.conj (exchange (0 : Fin (n + 2)))⁻¹).toMonoidHom.comp (tail (n + 2))) := by
    obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n + 1)
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
      show (exchange (0 : Fin (n + 2)))⁻¹ * tail (n + 2) _ *
        (exchange (0 : Fin (n + 2)))⁻¹⁻¹ ∈ pushGroup (n + 1) <;> rw [inv_inv]
    · rw [exchange_inv_conj_tail_alpha]
      exact hx
    · rw [pushA, (exchange_inv_conj_tail_push k (Nat.le_of_lt_succ k.2)).1]
      exact (hm (k + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ k.2))).1
    · rw [pushB, (exchange_inv_conj_tail_push k (Nat.le_of_lt_succ k.2)).2]
      exact (hm (k + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ k.2))).2
  simpa using hc hu

/-- **The push of the first handle over all the others**, where the twists of blocks die. -/
theorem map_handlePush_eq {G : Type*} [Group G] : ∀ (n : ℕ) (π : wordStabilizer (n + 2) →* G),
    (∀ p h hph, π (blockTwist p h hph) = 1) →
      π (handlePush (n + 1)) = π (alpha 0) ^ (2 * n + 1) *
        π (List.ofFn fun k : Fin (n + 1) => pushCommutator (n := n) k).prod := by
  intro n
  induction n with
  | zero =>
    intro π hπ
    have h := congrArg π handlePushA_commutator
    simp only [map_mul, map_inv, hπ, inv_one, one_mul] at h
    simp [pushCommutator, push, h]
  | succ n ih =>
    intro π hπ
    have hstep := congrArg π (handlePush_step (n + 1))
    simp only [map_mul, map_inv, hπ, one_mul, mul_one] at hstep
    have h2 : 0 + 2 ≤ n + 1 + 2 := by omega
    obtain ⟨eA, eB⟩ := window_handlePushAB (k := 0) (n := n + 1) h2
    have ex := window_alpha_zero (m := 1) (n := n + 2) h2
    have hC : π (window h2 (handlePush 1)) =
        π (alpha 0) * π (pushCommutator (n := n + 1) 0) := by
      have h := congrArg (π.comp (window h2)) handlePushA_commutator
      simp only [MonoidHom.comp_apply, map_mul, map_inv, window_blockTwist, hπ, inv_one, one_mul,
        eA, eB, ex] at h
      simp only [pushCommutator, push, map_mul, map_inv, h, mul_inv_cancel_left]
    let π' := (MulAut.conj (π (exchange (0 : Fin (n + 2))))⁻¹).toMonoidHom.comp
      (π.comp (tail (n + 2)))
    have hπ' : ∀ p h hph, π' (blockTwist p h hph) = 1 := fun p h hph => by
      simp [π', tail_exchange_blockTwist.2, hπ]
    have hx : π' (alpha 0) = π (alpha 0) := by
      have h := congrArg (π.comp (window (p := 0) (g := n + 3) (k := 2) h2))
        exchange_mul_alpha_beta.1
      have e0 : window h2 (exchange (0 : Fin 1)) = exchange (0 : Fin (n + 2)) :=
        (window_exchange (m := 1) (n := n + 2) (q := 0) h2 0).trans
          (congrArg exchange (Fin.ext (by simp)))
      have a1 : window h2 (alpha (1 : Fin 2)) = alpha (0 : Fin (n + 2)).succ :=
        (window_alpha_beta h2 1).1.trans (congrArg alpha (Fin.ext (by simp)))
      simp only [MonoidHom.comp_apply, map_mul, e0, ex, a1] at h
      show (π (exchange (0 : Fin (n + 2))))⁻¹ * π (tail (n + 2) (alpha 0)) *
        (π (exchange (0 : Fin (n + 2))))⁻¹⁻¹ = _
      rw [inv_inv, (tail_alpha_beta _).1, mul_assoc, ← h, inv_mul_cancel_left]
    have hpush : ∀ k ≤ n,
        π' (pushCommutator (n := n) k) = π (pushCommutator (n := n + 1) (k + 1)) :=
      fun k hk => by
        obtain ⟨e1, e2⟩ := exchange_inv_conj_tail_push (n := n) k hk
        have h1 := congrArg π e1
        have h2 := congrArg π e2
        simp only [map_mul, map_inv] at h1 h2
        simp only [pushCommutator, map_mul, map_inv, ← h1, ← h2]
        simp [π', mul_assoc]
    have hprod : π' (List.ofFn fun k : Fin (n + 1) => pushCommutator (n := n) k).prod =
        π (List.ofFn fun k : Fin (n + 1) => pushCommutator (n := n + 1) (k + 1)).prod := by
      simp only [map_list_prod, List.map_ofFn]
      exact congrArg List.prod (List.ofFn_inj.2 (funext fun k => hpush k (by omega)))
    have hIH := ih π' hπ'
    rw [hx, hprod] at hIH
    have hcomm : Commute (π (alpha 0)) (π (pushCommutator (n := n + 1) 0)) := by
      obtain ⟨hA, hB⟩ := commute_alpha_push (0 : Fin (n + 2))
      exact (((hB.inv_right.mul_right hA.inv_right).mul_right hB).mul_right hA).map π
    rw [mul_inv_eq_iff_eq_mul] at hstep
    rw [hstep, hC, List.ofFn_succ, List.prod_cons, map_mul]
    have hconj : π' (handlePush (n + 1)) = (π (exchange (0 : Fin (n + 2))))⁻¹ *
        π (tail (n + 2) (handlePush (n + 1))) * π (exchange (0 : Fin (n + 2))) := by
      simp [π']
    rw [hconj] at hIH
    simp only [Fin.val_zero, Fin.val_succ]
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, pow_succ', pow_succ', mul_assoc,
      mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (π (exchange 0))⁻¹, hIH, mul_assoc,
      ← mul_assoc (π (pushCommutator 0)), ((hcomm.pow_left _).eq).symm]
    simp only [mul_assoc]

/-- **The product of the commutators of the pushes**, where the twists of blocks and the inner
elements die. -/
theorem map_prod_pushCommutator {G : Type*} [Group G] (π : wordStabilizer (n + 2) →* G)
    (hπ : ∀ p h hph, π (blockTwist p h hph) = 1) (hinner : ∀ θ w, Realises θ w → π θ = 1) :
    π (List.ofFn fun k : Fin (n + 1) => pushCommutator (n := n) k).prod =
      (π (alpha 0) ^ (2 * n + 2))⁻¹ := by
  have h := hinner _ _ (realises_handlePush (n + 1))
  rw [map_mul, map_handlePush_eq n π hπ, mul_eq_one_iff_eq_inv] at h
  rw [eq_inv_mul_of_mul_eq h, ← mul_inv_rev, ← pow_succ']

end FiniteTypeFoundations.JohnsonKernel

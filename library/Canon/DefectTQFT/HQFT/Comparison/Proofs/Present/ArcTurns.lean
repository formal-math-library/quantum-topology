/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxLoop

/-!
# Turns of the arcs on a drawn loop

A drawn loop passes the coupons at angles near full turns.  An angle that runs along a closed
curve made of pieces, and crosses the coupon of every piece at constant speed, counts the turns
of the arcs between the coupons.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_turn_of_drawn_eq`: the slot of a drawn loop near a full turn.
* `FieldTheoryResults.SurgeryHQFT.exists_turnCount`: the numbers of turns.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {N : ℕ} (w : List (Fin (N - 1) × Bool))

/-- Full turns of the angle move a drawn loop on to the slots of the permutation. -/
theorem spacePoint_drawnPoint_shift (k : Fin N) (q : ℤ) (θ : ℝ) :
    spacePoint N (drawnPoint w k (θ + q * (2 * Real.pi))) (θ + q * (2 * Real.pi)) =
      spacePoint N (drawnPoint w ((strandPerm w ^ q) k) θ) θ := by
  have h : pagePos N (drawnPoint w k (θ + q * (2 * Real.pi))) =
      pagePos N (drawnPoint w ((strandPerm w ^ q) k) θ) :=
    Prod.ext ((isConfLoop_drawnPoint w).shift_r_int q k θ)
      ((isConfLoop_drawnPoint w).shift_z_int q k θ)
  rw [spacePoint, spacePoint, h, cyl_add_int_mul_two_pi]

/-- A drawn loop at the place of a slot, at an angle within a quarter turn of the first page, has
made a whole number of turns that carries its slot to that one. -/
theorem exists_turn_of_drawn_eq {k s : Fin N} {θ θ₀ : ℝ} (hθ₀ : |θ₀| ≤ Real.pi / 2)
    (h : spacePoint N (drawnPoint w k θ) θ = cyl ((N : ℝ) - s.val, 0) θ₀) :
    ∃ q : ℤ, θ = θ₀ + q * (2 * Real.pi) ∧ (strandPerm w ^ q) k = s := by
  have hs : (s.val : ℝ) + 1 ≤ N := by exact_mod_cast s.isLt
  obtain ⟨hp, q, hq⟩ := cyl_eq_cyl
    (p := pagePos N (drawnPoint w k θ)) (p' := ((N : ℝ) - s.val, (0 : ℝ)))
    ((isConfLoop_drawnPoint w).pos k θ) (by dsimp only; linarith) h
  have hθ : θ = θ₀ + q * (2 * Real.pi) := by linarith
  refine ⟨q, hθ, ?_⟩
  have e := spacePoint_drawnPoint_shift w k q θ₀
  rw [← hθ, h] at e
  obtain ⟨hp', -⟩ := cyl_eq_cyl (p := ((N : ℝ) - s.val, (0 : ℝ)))
    (p' := pagePos N (drawnPoint w ((strandPerm w ^ q) k) θ₀))
    (by dsimp only; linarith) ((isConfLoop_drawnPoint w).pos _ θ₀) e
  rw [pagePos_drawnPoint_of_abs_le w _ hθ₀] at hp'
  simp only [Prod.mk.injEq, sub_right_inj, Nat.cast_inj, and_true] at hp'
  exact (Fin.ext hp').symm

/-- **Counting turns.**  An increasing continuous angle that runs over the last quarter of every
unit of time linearly from `-π/4` to `π/4` up to full turns has made `q j` turns at the time `j`,
and these numbers increase. -/
theorem exists_turnCount {Ψ : ℝ → ℝ} (hc : Continuous Ψ) (hm : StrictMono Ψ)
    (hline : ∀ (j : ℤ), ∀ v ∈ Icc (3 / 4 : ℝ) 1,
      ∃ n : ℤ, Ψ (j + v) = Real.pi / 4 * (8 * v - 7) + n * (2 * Real.pi)) :
    ∃ q : ℤ → ℤ, StrictMono q ∧ (∀ j : ℤ, Ψ j = Real.pi / 4 + q j * (2 * Real.pi)) ∧
      ∀ j : ℤ, Ψ (j + 3 / 4) = -(Real.pi / 4) + q (j + 1) * (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hstart : ∀ j : ℤ, ∃ q : ℤ, Ψ j = Real.pi / 4 + q * (2 * Real.pi) := fun j => by
    obtain ⟨n, hn⟩ := hline (j - 1) 1 ⟨by norm_num, le_rfl⟩
    push_cast at hn
    rw [sub_add_cancel] at hn
    exact ⟨n, by linarith⟩
  choose q hq using hstart
  have hend : ∀ j : ℤ, Ψ (j + 3 / 4) = -(Real.pi / 4) + q (j + 1) * (2 * Real.pi) := fun j => by
    obtain ⟨n, hn⟩ := hline j (3 / 4) ⟨le_rfl, by norm_num⟩
    set g : ℝ → ℝ := fun v => (Ψ (j + v) - Real.pi / 4 * (8 * v - 7)) / (2 * Real.pi) with hg
    have hint : ∀ v ∈ Icc (3 / 4 : ℝ) 1, ∃ m : ℤ, g v = m := fun v hv => by
      obtain ⟨m, hm⟩ := hline j v hv
      exact ⟨m, by simp only [hg, hm]; field_simp; ring⟩
    have hg0 : g (3 / 4) = n := by simp only [hg, hn]; field_simp; ring
    have h1 : Ψ (j + 1) = Real.pi / 4 + q (j + 1) * (2 * Real.pi) := by
      have := hq (j + 1)
      push_cast at this
      exact this
    have hg1 : g 1 = q (j + 1) := by simp only [hg, h1]; field_simp; ring
    have hgc : ContinuousOn g (Icc (3 / 4 : ℝ) 1) := by
      refine Continuous.continuousOn (Continuous.div_const ?_ _)
      exact (hc.comp (continuous_const.add continuous_id)).sub (by fun_prop)
    have heq : n = q (j + 1) := by
      by_contra hne
      have key : ∀ a b : ℤ, a < b → ((a : ℝ) + 1 / 2) ∈ Icc (a : ℝ) b := fun a b hab => by
        have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
        constructor <;> linarith
      have hnot : ∀ v ∈ Icc (3 / 4 : ℝ) 1, ∀ a : ℤ, g v ≠ (a : ℝ) + 1 / 2 := fun v hv a h => by
        obtain ⟨m, hm⟩ := hint v hv
        have h2 : ((2 * m : ℤ) : ℝ) = ((2 * a + 1 : ℤ) : ℝ) := by push_cast; linarith
        have h3 := Int.cast_inj.1 h2
        omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨v, hv, e⟩ := intermediate_value_Icc (by norm_num) hgc
          (show (n : ℝ) + 1 / 2 ∈ Icc (g (3 / 4)) (g 1) by rw [hg0, hg1]; exact key _ _ hlt)
        exact hnot v hv _ e
      · obtain ⟨v, hv, e⟩ := intermediate_value_Icc' (by norm_num) hgc
          (show (q (j + 1) : ℝ) + 1 / 2 ∈ Icc (g 1) (g (3 / 4)) by
            rw [hg0, hg1]; exact key _ _ hlt)
        exact hnot v hv _ e
    rw [hn, heq]
    ring
  refine ⟨q, strictMono_int_of_lt_succ ?_, hq, hend⟩
  intro j
  have h := hm (show (j : ℝ) < j + 3 / 4 by norm_num)
  rw [hq, hend] at h
  have : (q j : ℝ) < q (j + 1) := by nlinarith
  exact_mod_cast this

/-- A strictly increasing sequence of integers puts every integer between two neighbours. -/
theorem exists_between_turns {q : ℤ → ℤ} (hq : StrictMono q) (z : ℤ) :
    ∃ j, q j ≤ z ∧ z < q (j + 1) := by
  have hstep : Monotone fun j => q j - j := monotone_int_of_le_succ fun j => by
    have := hq (Int.lt_succ j)
    omega
  have hb : ∃ b, ∀ j, q j ≤ z → j ≤ b := ⟨max 0 (z - q 0), fun j hj => by
    rcases le_or_gt j 0 with h | h
    · omega
    · have := hstep h.le
      dsimp only at this
      omega⟩
  have hex : ∃ j, q j ≤ z := ⟨min 0 (z - q 0), by
    have := hstep (min_le_left 0 (z - q 0))
    dsimp only at this
    omega⟩
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd hb hex
  refine ⟨j, hj, lt_of_not_ge fun h => ?_⟩
  have := hmax (j + 1) h
  omega

end FieldTheoryResults.SurgeryHQFT

end

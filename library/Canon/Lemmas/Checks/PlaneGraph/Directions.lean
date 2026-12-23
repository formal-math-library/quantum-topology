/-
Finitely many directions at a point, in their counterclockwise order.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Directions in counterclockwise order

Finitely many different points of a circle about the origin are permuted in one cycle, each going
to the next one counterclockwise.

## Main results

* `Checks.PlaneGraph.exists_perm_next`
-/

open Set Complex

namespace Checks.PlaneGraph

/-- One point of a circle about the origin is another one turned by an angle. -/
theorem mul_exp_eq_exp_mul_iff {r : ℝ} (hr : r ≠ 0) {a b θ : ℝ} :
    (r * exp (b * I) : ℂ) = exp (θ * I) * (r * exp (a * I)) ↔
      ∃ k : ℤ, b = a + θ + k * (2 * Real.pi) := by
  rw [mul_left_comm, ← exp_add, mul_right_inj' (ofReal_ne_zero.2 hr), exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  have h1 : (θ * I + a * I + k * (2 * Real.pi * I) : ℂ) =
      ((a + θ + k * (2 * Real.pi) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h1, mul_left_inj' I_ne_zero, ofReal_inj]

/-- Finitely many different points of a circle about the origin, in counterclockwise order. -/
theorem exists_perm_next {X : Type*} [Finite X] {u : X → ℂ} (hu : Function.Injective u) {r : ℝ}
    (hr : 0 < r) (hur : ∀ x, ‖u x‖ = r) :
    ∃ σ : Equiv.Perm X, (∀ x y, σ.SameCycle x y) ∧
      ∀ x, ∃ τ : ℝ, 0 < τ ∧ u (σ x) = exp (τ * I) * u x ∧
        ∀ θ ∈ Ioo 0 τ, ∀ y, u y ≠ exp (θ * I) * u x := by
  have := Fintype.ofFinite X
  have hux : ∀ x, u x = r * exp (arg (u x) * I) := fun x => by
    rw [← hur x, norm_mul_exp_arg_mul_I]
  have hf : Function.Injective fun x => arg (u x) := fun x y h => hu <| by
    rw [hux x, hux y]
    simp only at h
    rw [h]
  let : LinearOrder X := LinearOrder.lift' (fun x => arg (u x)) hf
  have hlt : ∀ x y : X, x < y ↔ arg (u x) < arg (u y) := fun x y => Iff.rfl
  have hle : ∀ x y : X, x ≤ y ↔ arg (u x) ≤ arg (u y) := fun x y => Iff.rfl
  rcases hn : Fintype.card X with _ | n
  · have := Fintype.card_eq_zero_iff.1 hn
    exact ⟨Equiv.refl X, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have e : Fin (n + 1) ≃o X := Fintype.orderIsoFinOfCardEq X hn
  -- one point is the other one turned by an angle
  have hturn : ∀ (x y : X) (θ : ℝ), u y = exp (θ * I) * u x ↔
      ∃ k : ℤ, arg (u y) = arg (u x) + θ + k * (2 * Real.pi) := by
    intro x y θ
    rw [hux x, hux y, mul_exp_eq_exp_mul_iff hr.ne', ← hux x, ← hux y]
  have hσ : ∀ i, e.toEquiv.permCongr (finRotate (n + 1)) (e i) = e (i + 1) := fun i => by
    simp [Equiv.permCongr_apply]
  have hpi := Real.pi_pos
  refine ⟨e.toEquiv.permCongr (finRotate (n + 1)), ?_, fun x => ?_⟩
  · have h0 : ∀ i, (e.toEquiv.permCongr (finRotate (n + 1))).SameCycle (e 0) (e i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ i ih =>
        refine ih.trans ⟨1, ?_⟩
        rw [zpow_one, hσ, Fin.coeSucc_eq_succ]
    intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    exact (h0 i).symm.trans (h0 j)
  · obtain ⟨i, rfl⟩ := e.surjective x
    rw [hσ]
    by_cases hi : i = Fin.last n
    · subst hi
      rw [Fin.last_add_one]
      have h0 : ∀ y, arg (u (e 0)) ≤ arg (u y) := fun y => by
        obtain ⟨j, rfl⟩ := e.surjective y
        exact (hle _ _).1 (e.monotone (Fin.zero_le j))
      have h1 : ∀ y, arg (u y) ≤ arg (u (e (Fin.last n))) := fun y => by
        obtain ⟨j, rfl⟩ := e.surjective y
        exact (hle _ _).1 (e.monotone (Fin.le_last j))
      refine ⟨arg (u (e 0)) + 2 * Real.pi - arg (u (e (Fin.last n))), ?_,
        (hturn _ _ _).2 ⟨-1, ?_⟩, ?_⟩
      · linarith [neg_pi_lt_arg (u (e 0)), arg_le_pi (u (e (Fin.last n)))]
      · push_cast
        ring
      · intro θ hθ y hy
        obtain ⟨k, hk⟩ := (hturn _ _ _).1 hy
        rcases (by omega : 0 ≤ k ∨ k ≤ -1) with hk0 | hk0
        · have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
          nlinarith [h1 y, hθ.1]
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk0
          nlinarith [h0 y, hθ.2]
    · have hin : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
      have hi1 : i < i + 1 := Fin.lt_add_one_iff.2 hin
      have hstep : arg (u (e i)) < arg (u (e (i + 1))) := (hlt _ _).1 (e.strictMono hi1)
      refine ⟨arg (u (e (i + 1))) - arg (u (e i)), by linarith, (hturn _ _ _).2 ⟨0, ?_⟩, ?_⟩
      · push_cast
        ring
      · intro θ hθ y hy
        obtain ⟨k, hk⟩ := (hturn _ _ _).1 hy
        have h2 := arg_le_pi (u (e (i + 1)))
        have h3 := neg_pi_lt_arg (u (e i))
        have h4 := neg_pi_lt_arg (u y)
        have h5 := arg_le_pi (u y)
        have hk0 : k = 0 := by
          have h6 : (k : ℝ) < 1 := by nlinarith [hθ.1]
          have h7 : (-1 : ℝ) < k := by nlinarith [hθ.2]
          have h8 : k < 1 := by exact_mod_cast h6
          have h9 : -1 < k := by exact_mod_cast h7
          omega
        rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
        obtain ⟨j, rfl⟩ := e.surjective y
        have hij : i < j := e.lt_iff_lt.1 ((hlt _ _).2 (by linarith [hθ.1]))
        have hji : j < i + 1 := e.lt_iff_lt.1 ((hlt _ _).2 (by linarith [hθ.2]))
        rw [Fin.lt_def] at hij hji
        rw [Fin.val_add_one_of_lt hin] at hji
        omega

end Checks.PlaneGraph

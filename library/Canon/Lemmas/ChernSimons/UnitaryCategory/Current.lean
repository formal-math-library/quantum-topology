/-
The simple current on the weights of U(N).
-/
import Canon.Lemmas.ChernSimons.UnitaryCategory.HopfDet

/-!
# The phase of a weight under the simple current

* `ChernSimons.currentPhase`: the double braiding of a weight of `U(N)` with the simple current.
* `ChernSimons.hopfDet_unitaryPoint_next`, `ChernSimons.unitaryTwist_unitaryPoint_next`: the S-matrix
  and the twist at the product with powers of the simple current.

This file contains lemmas and auxiliary definitions only.
-/

open Finset
open scoped Real

namespace ChernSimons

variable {N k : ℕ}

/-- The double braiding of the weight with the partition `lam` and the charge `j` with the simple
current. -/
noncomputable def currentPhase (lam : SpecialUnitaryLabel N k) (j : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (((j - 2 * ∑ i, (lam.1 i : ℤ) : ℤ) : ℂ) / (2 * N)))

theorem unitaryPoint_zero_sub (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    unitaryPoint lam j ⟨0, hN⟩ - weylVector N ⟨0, hN⟩ =
      ((j - 2 * ∑ i, (lam.1 i : ℤ) : ℤ) : ℝ) / (2 * N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : (lam.1 ⟨0, hN⟩ : ℝ) = 0 := by rw [lam.2.2.1 ⟨0, hN⟩ rfl, Nat.cast_zero]
  unfold unitaryPoint SpecialUnitaryLabel.shifted
  rw [h1]
  push_cast
  field_simp
  ring

theorem currentPhase_eq (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    currentPhase lam j = Complex.exp (2 * π * Complex.I *
      ((unitaryPoint lam j ⟨0, hN⟩ : ℂ) - weylVector N ⟨0, hN⟩)) := by
  have h := congrArg Complex.ofReal (unitaryPoint_zero_sub hN lam j)
  rw [Complex.ofReal_sub] at h
  rw [h, currentPhase]
  push_cast
  rfl

theorem currentPhase_next (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    currentPhase lam.next (j + 2 * ((k + N : ℕ) : ℤ)) = currentPhase lam j := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h : ∑ i, (lam.next.1 i : ℂ) = ∑ i, (lam.1 i : ℂ) + k - N * lam.ext 1 := by
    exact_mod_cast congrArg Complex.ofReal (lam.sum_next hN)
  unfold currentPhase
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1 + lam.ext 1, ?_⟩
  push_cast
  rw [h]
  field_simp
  ring

theorem currentPhase_pow (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    currentPhase lam j ^ (2 * N) = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [currentPhase, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨j - 2 * ∑ i, (lam.1 i : ℤ), ?_⟩
  push_cast
  field_simp

theorem currentPhase_zero : currentPhase (0 : SpecialUnitaryLabel N k) 0 = 1 := by
  have h (i : Fin N) : (0 : SpecialUnitaryLabel N k).1 i = 0 := rfl
  simp [currentPhase, h]

theorem unitaryPoint_zero : unitaryPoint (0 : SpecialUnitaryLabel N k) 0 = weylVector N := by
  have h (i : Fin N) : (0 : SpecialUnitaryLabel N k).1 i = 0 := rfl
  funext i
  simp [unitaryPoint, SpecialUnitaryLabel.shifted, h]

theorem hopfDet_unitaryPoint_next (hN : 0 < N) (lam mu : SpecialUnitaryLabel N k) (j m : ℤ) (i : ℕ) :
    hopfDet k (unitaryPoint lam j)
      (unitaryPoint (SpecialUnitaryLabel.next^[i] mu) (m + 2 * ((k + N : ℕ) : ℤ) * i)) =
      currentPhase lam j ^ i * hopfDet k (unitaryPoint lam j) (unitaryPoint mu m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : m + 2 * ((k + N : ℕ) : ℤ) * (i + 1 : ℕ) =
        m + 2 * ((k + N : ℕ) : ℤ) * i + 2 * ((k + N : ℕ) : ℤ) := by
      push_cast
      ring
    rw [Function.iterate_succ_apply', h, unitaryPoint_next hN, hopfDet_comm, hopfDet_rotateUp hN _
      fun i => ⟨_, unitaryPoint_sub hN lam j i⟩, ← currentPhase_eq hN, hopfDet_comm, ih, pow_succ']
    ring

theorem currentPhase_next_iterate (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) (i : ℕ) :
    currentPhase (SpecialUnitaryLabel.next^[i] lam) (j + 2 * ((k + N : ℕ) : ℤ) * i) =
      currentPhase lam j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : j + 2 * ((k + N : ℕ) : ℤ) * (i + 1 : ℕ) =
        j + 2 * ((k + N : ℕ) : ℤ) * i + 2 * ((k + N : ℕ) : ℤ) := by
      push_cast
      ring
    rw [Function.iterate_succ_apply', h, currentPhase_next hN, ih]

theorem unitaryTwist_unitaryPoint_next (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) (i : ℕ) :
    unitaryTwist N k
      (unitaryPoint (SpecialUnitaryLabel.next^[i] lam) (j + 2 * ((k + N : ℕ) : ℤ) * i)) =
      ((-1) ^ (k + 1) * currentPhase lam j) ^ i * unitaryTwist N k (unitaryPoint lam j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : j + 2 * ((k + N : ℕ) : ℤ) * (i + 1 : ℕ) =
        j + 2 * ((k + N : ℕ) : ℤ) * i + 2 * ((k + N : ℕ) : ℤ) := by
      push_cast
      ring
    rw [Function.iterate_succ_apply', h, unitaryPoint_next hN, unitaryTwist_rotateUp hN,
      ← currentPhase_eq hN, currentPhase_next_iterate hN, ih, pow_succ']
    ring

end ChernSimons

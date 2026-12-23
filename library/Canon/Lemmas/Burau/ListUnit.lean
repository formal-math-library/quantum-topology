/-
Braids whose Alexander polynomial is a unit, from coefficient lists.
-/
import Canon.Lemmas.Burau.ListDeterminant
import Canon.Lemmas.Burau.Rep
import Mathlib.Algebra.Polynomial.Laurent

/-!
# A unit Alexander polynomial from coefficient lists

The determinant of `ρ̄(β) - 1` of a braid word, times a power of `t`, is computed on coefficient
lists.  If it is `± (1 + t + ⋯ + t ^ (m - 1))` times a power of `t`, the Alexander polynomial of
the braid is a unit.

## Main results

* `Burau.isUnit_alexander_of_polyEqv`.
-/

open LaurentPolynomial Finset

namespace Burau

/-- The value of a list with equal entries after some zeros. -/
theorem polyAt_replicate_append_replicate {R : Type*} [CommRing R] (x : R) (a m : ℕ) (s : ℤ) :
    polyAt x (List.replicate a 0 ++ List.replicate m s) =
      x ^ a * ((s : R) * ∑ j ∈ range m, x ^ j) := by
  induction a with
  | zero =>
    rw [List.replicate_zero, List.nil_append, pow_zero, one_mul]
    induction m with
    | zero => simp [polyAt]
    | succ m ih =>
      rw [List.replicate_succ, polyAt, ih, geom_sum_succ]
      ring
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, polyAt, ih, Int.cast_zero, pow_succ]
    ring

/-- **A unit Alexander polynomial**, checked on coefficient lists. -/
theorem isUnit_alexander_of_polyEqv {m : ℕ} (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) (a : ℕ)
    {s : ℤ} (hs : IsUnit s)
    (h : polyEqv (polyDet (m - 1) (subOneEntry (m - 1) (w.map fun l => (l.1.val, l.2))))
      (List.replicate a 0 ++ List.replicate m s) = true) :
    IsUnit (alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
  set β := Braid.BraidGroup.mk m (FreeGroup.mk w)
  have hpow := congrArg Matrix.det (pow_smul_sub_one_eq_of (T 1 : ℤ[T;T⁻¹]) (reducedBurau m)
    (fun i => reducedBurau_σ_val i) w)
  rw [Matrix.det_smul, Fintype.card_fin, det_of_polyAt, polyAt_eq_of_polyEqv _ _ _ h,
    polyAt_replicate_append_replicate, ← sum_range_T_mul_alex hm β] at hpow
  have hsum : (∑ j ∈ range m, (T 1 : ℤ[T;T⁻¹]) ^ j) = ∑ j ∈ range m, T (j : ℤ) := by
    simp [T_pow]
  rw [hsum] at hpow
  have key : ((T 1 : ℤ[T;T⁻¹]) ^ w.countP (fun a => !a.2)) ^ (m - 1) *
      ((-1) ^ (m - 1) * alex tUnit 1 β) = (T 1) ^ a * (s : ℤ[T;T⁻¹]) :=
    mul_left_cancel₀ (sum_range_T_ne_zero hm) (by linear_combination hpow)
  have hu : IsUnit ((T 1 : ℤ[T;T⁻¹]) ^ a * (s : ℤ[T;T⁻¹])) :=
    ((isUnit_T 1).pow a).mul (hs.map (Int.castRingHom ℤ[T;T⁻¹]))
  rw [← key] at hu
  rw [alexander_eq]
  exact (isUnit_T _).mul (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu))

end Burau

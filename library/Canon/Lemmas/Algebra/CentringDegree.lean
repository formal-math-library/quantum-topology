/-
A bound on the centre of a symmetric determinant from an invariant self-dual subspace.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The centre of a symmetric determinant

Let `T` be a square matrix and let the span of the columns of `K` be invariant under it, with
`T` self-dual there for a pairing `R = L K` that is not degenerate: `L T K - (L T K)ᵀ = R`.  Then
`det (1 + (t - 1) T)` is the product of a factor that is symmetric about half the number of
columns and a polynomial.  So if it is symmetric about `c`, half that number is at most `c`.

## Main results

* `Matrix.det_one_add_smul_eq_mul`: the factor of an invariant subspace.
* `Matrix.det_one_add_smul_selfDual`: the symmetry of the self-dual factor.
* `Matrix.card_le_two_mul_of_symmetric`: the bound on the centre.
-/

open Polynomial

namespace Matrix

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The factor of `det (1 + s T)` at an invariant subspace, which is the image of `K`, with the
restriction `Y` and a left inverse `L` of `K`. -/
theorem det_one_add_smul_eq_mul {R : Type*} [CommRing R] {T : Matrix κ κ R} {K : Matrix κ n R}
    {L : Matrix n κ R} {Y : Matrix n n R} (hTK : T * K = K * Y) (hLK : L * K = 1) (s : R) :
    (1 + s • T).det = (1 + s • Y).det * (1 + s • ((1 - K * L) * T)).det := by
  have h0 : (1 - K * L) * T * (K * L) = 0 := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc T K, hTK, ← Matrix.mul_assoc L K, Matrix.mul_assoc K Y, hLK,
      Matrix.one_mul, sub_self]
  have hsplit : 1 + s • T = (1 + s • ((1 - K * L) * T)) * (1 + s • (K * L * T)) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc _ (K * L) T, h0, Matrix.zero_mul, smul_zero, smul_zero,
      add_zero, add_assoc, ← smul_add, Matrix.sub_mul, Matrix.one_mul]
    simp
  rw [hsplit, det_mul, mul_comm, show s • (K * L * T) = K * (s • (L * T)) by
      rw [Matrix.mul_smul, Matrix.mul_assoc],
    det_one_add_mul_comm, Matrix.smul_mul, Matrix.mul_assoc, hTK, ← Matrix.mul_assoc, hLK,
    Matrix.one_mul]

variable {k : Type*} [Field k]

/-- The factor of a map that is self-dual for a non-degenerate pairing `Ω` is symmetric. -/
theorem det_one_add_smul_selfDual {Ω Y : Matrix n n k} (hY : Ω * Y - (Ω * Y)ᵀ = Ω)
    (hΩ : IsUnit Ω.det) {t : k} (ht : t ≠ 0) :
    (1 + (t - 1) • Y).det = t ^ Fintype.card n * (1 + (t⁻¹ - 1) • Y).det := by
  have hanti : Ωᵀ = -Ω := by rw [← hY, transpose_sub, transpose_transpose, neg_sub]
  have hdual : Ω * (1 - Y) = Yᵀ * Ω := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    rw [transpose_mul, hanti, Matrix.mul_neg, sub_neg_eq_add] at hY
    linear_combination (norm := abel) (-1 : ℤ) • hY
  have h1 : Ω * (1 + (t - 1) • (1 - Y)) = (1 + (t - 1) • Yᵀ) * Ω := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hdual, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul]
  have h2 : (1 + (t - 1) • Yᵀ).det = (1 + (t - 1) • Y).det := by
    rw [← det_transpose, transpose_add, transpose_one, transpose_smul, transpose_transpose]
  have h3 := congrArg det h1
  rw [det_mul, det_mul, h2, mul_comm] at h3
  rw [← hΩ.mul_right_cancel h3, ← det_smul]
  congr 1
  rw [smul_add, smul_smul, mul_sub, mul_inv_cancel₀ ht, mul_one]
  module

/-- **The bound on the centre.** If the span of the columns of `K` is invariant under `T` and `T`
is self-dual there for the non-degenerate pairing `L K`, and `det (1 + (t - 1) T)` is symmetric
about `c`, then twice `c` is at least the number of columns. -/
theorem card_le_two_mul_of_symmetric [Infinite k] {T : Matrix κ κ k} {K : Matrix κ n k}
    {L : Matrix n κ k} (hTK : ∃ Y, T * K = K * Y)
    (hdual : L * T * K - (L * T * K)ᵀ = L * K) (hΩ : IsUnit (L * K).det) {c : ℤ}
    (hsymm : ∀ t : k, t ≠ 0 →
      (1 + (t⁻¹ - 1) • T).det = t ^ (-(2 * c)) * (1 + (t - 1) • T).det) :
    (Fintype.card n : ℤ) ≤ 2 * c := by
  classical
  obtain ⟨Y, hTK⟩ := hTK
  set N := Fintype.card n
  have hY : L * K * Y - (L * K * Y)ᵀ = L * K := by
    rwa [Matrix.mul_assoc L K, ← hTK, ← Matrix.mul_assoc]
  set L' := (L * K)⁻¹ * L
  have hLK : L' * K = 1 := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hΩ]
  -- the two factors as polynomials in `t`
  set p : k[X] := (1 + (X - 1 : k[X]) • Y.map Polynomial.C).det
  set H : Matrix κ κ k := (1 - K * L') * T
  set q : k[X] := (1 + (X - 1 : k[X]) • H.map Polynomial.C).det
  have hp : ∀ t, p.eval t = (1 + (t - 1) • Y).det := fun t => by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.eval t)]
  have hq : ∀ t, q.eval t = (1 + (t - 1) • H).det := fun t => by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.eval t)]
  have hq0 : q ≠ 0 := fun h => by simpa [h] using hq 1
  by_contra! hlt
  set r : ℕ := (N - 2 * c).toNat
  have hr : ((r : ℤ)) = N - 2 * c := Int.toNat_of_nonneg (by omega)
  have hr0 : r ≠ 0 := by omega
  -- away from the roots of the symmetric factor the cofactor is symmetric about `-r / 2`
  have hp0 : p ≠ 0 := fun h => by simpa [h] using hp 1
  have key : ∀ t ∈ {t : k | t ≠ 0 ∧ p.eval t ≠ 0},
      q.eval t⁻¹ = t ^ r * q.eval t := by
    rintro t ⟨ht, hpt⟩
    have h1 : p.eval t = t ^ N * p.eval t⁻¹ := by
      rw [hp, hp]
      exact det_one_add_smul_selfDual hY hΩ ht
    have h2 := hsymm t ht
    rw [det_one_add_smul_eq_mul hTK hLK, det_one_add_smul_eq_mul hTK hLK, ← hp, ← hp, ← hq, ← hq,
      h1] at h2
    have hpi : p.eval t⁻¹ ≠ 0 := fun h => hpt (by rw [h1, h, mul_zero])
    refine mul_left_cancel₀ hpi (h2.trans ?_)
    rw [← zpow_natCast t r, hr, sub_eq_neg_add, zpow_add₀ ht, zpow_natCast]
    ring
  have hinf : {t : k | t ≠ 0 ∧ p.eval t ≠ 0}.Infinite := by
    refine (((Set.finite_singleton (0 : k)).union
      (p.finite_setOfPred_isRoot hp0)).infinite_compl).mono
      fun t ht => ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or] at ht
    exact ht
  have heq : q.reverse = X ^ (q.natDegree + r) * q := by
    refine eq_of_infinite_eval_eq _ _ (hinf.mono fun t ht => ?_)
    let := invertibleOfNonzero (inv_ne_zero ht.1)
    have h3 := eval₂_reverse_mul_pow (RingHom.id k) t⁻¹ q
    rw [invOf_eq_inv, inv_inv] at h3
    simp only [eval₂_id, inv_pow] at h3
    show q.reverse.eval t = _
    rw [eval_mul, eval_pow, eval_X, pow_add, mul_assoc, ← key t ht, ← h3,
      mul_comm (q.reverse.eval t),
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.1), one_mul]
  have h4 := congrArg natDegree heq
  rw [natDegree_X_pow_mul (hp := hq0)] at h4
  have := reverse_natDegree_le q
  omega

end Matrix

import Canon.Lemmas.ComplementaryLemmas.ReductiveEnvelope.Weights
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The pairing of equivariant maps between tensor powers

Over a field of characteristic zero, let `F` be a map between tensor powers of the plane that is
equivariant for the upper unitriangular matrices. Its components of nonzero weight pair to zero with
all such maps in the other direction. If `F` is equivariant for all matrices of determinant one and
pairs to zero with all those maps, then `F` vanishes.
-/

open Matrix

namespace ComplementaryLemmas.ReductiveEnvelope

variable {k : Type*} [Field k]

/-- Equivariance for a product. -/
theorem Commutes.mul {R : Type*} [CommRing R] {m n : ℕ}
    {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) R} {g h : Matrix (Fin 2) (Fin 2) R}
    (hg : Commutes F g) (hh : Commutes F h) : Commutes F (g * h) := by
  rw [Commutes, power_mul, power_mul, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hh,
    Matrix.mul_assoc]

/-- The unitriangular matrices generate the matrices of determinant one. -/
theorem commutes_of_det_eq_one {m n : ℕ} {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (hu : ∀ t : k, Commutes F (upper t)) (hl : ∀ t : k, Commutes F (lower t))
    (g : Matrix (Fin 2) (Fin 2) k) (hg : g.det = 1) : Commutes F g := by
  have key (g : Matrix (Fin 2) (Fin 2) k) (hg : g.det = 1) (hc : g 1 0 ≠ 0) : Commutes F g := by
    have h1 : g = upper ((g 0 0 - 1) / g 1 0) * lower (g 1 0) * upper ((g 1 1 - 1) / g 1 0) := by
      rw [Matrix.det_fin_two] at hg
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upper, lower] <;> field_simp <;>
        first | ring1 | linear_combination -hg
    rw [h1]
    exact ((hu _).mul (hl _)).mul (hu _)
  by_cases hc : g 1 0 = 0
  · have h0 : g 1 1 ≠ 0 := by
      intro h1
      rw [Matrix.det_fin_two, hc, h1] at hg
      simp at hg
    have h1 : g = g * lower 1 * lower (-1) := by
      rw [Matrix.mul_assoc, lower_mul, add_neg_cancel, lower_zero, Matrix.mul_one]
    rw [h1]
    refine Commutes.mul (key _ ?_ ?_) (hl _)
    · rw [Matrix.det_mul, hg]
      simp [lower]
    · simpa [lower, Matrix.mul_apply, Fin.sum_univ_two, hc] using h0
  · exact key g hg hc

/-- The components of nonzero weight are negligible. -/
theorem trace_mul_sub_component [CharZero k] {m n : ℕ}
    {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k} {H : Matrix (Fin m → Fin 2) (Fin n → Fin 2) k}
    (hF : ∀ t : k, Commutes F (upper t)) (hH : ∀ t : k, Commutes H (upper t)) :
    Matrix.trace (H * (F - component 0 F)) = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s' _ => ?_
  rw [Matrix.sub_apply]
  rcases lt_trichotomy (weight s') (weight s) with h | h | h
  · have h1 : component 0 F s' s = 0 := if_neg (by omega)
    rw [eq_zero_of_weight_lt hF h, h1, sub_zero, mul_zero]
  · have h1 : component 0 F s' s = F s' s := if_pos (by omega)
    rw [h1, sub_self, mul_zero]
  · rw [eq_zero_of_weight_lt hH h, zero_mul]

open Polynomial in
/-- A map that is equivariant for one upper unitriangular matrix is equivariant for all of them. -/
theorem commutes_upper_of_one [CharZero k] {m n : ℕ}
    {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k} (h : Commutes F (upper 1)) (t : k) :
    Commutes F (upper t) := by
  have h1 (N : ℕ) : Commutes F (upper (N : k)) := by
    induction N with
    | zero => rw [Nat.cast_zero, upper_zero, Commutes, power_one, power_one, Matrix.mul_one,
        Matrix.one_mul]
    | succ N ih =>
      rw [Nat.cast_succ, ← upper_mul]
      exact ih.mul h
  have h2 (t : k) (s' : Fin n → Fin 2) (s : Fin m → Fin 2) :
      ((power (1 : Matrix _ _ k[X]) n * F.map C * power (upper (X : k[X])) m) s' s).eval t =
        (F * power (upper t) m) s' s := by
    rw [eval_conj, map_upper, Matrix.map_one _ (map_zero _) (map_one _), power_one, Matrix.one_mul]
    simp
  have h3 (t : k) (s' : Fin n → Fin 2) (s : Fin m → Fin 2) :
      ((power (upper (X : k[X])) n * F.map C * power (1 : Matrix _ _ k[X]) m) s' s).eval t =
        (power (upper t) n * F) s' s := by
    rw [eval_conj, map_upper, Matrix.map_one _ (map_zero _) (map_one _), power_one, Matrix.mul_one]
    simp
  rw [Commutes]
  ext s' s
  rw [← h2, ← h3]
  refine congrArg (eval t) (eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono ?_))
  rintro _ ⟨N, rfl⟩
  change eval _ _ = eval _ _
  rw [h2, h3, h1]

/-- The image of an equivariant map under an additive map of the coefficients. -/
theorem Commutes.map_intCast {R S : Type*} [CommRing R] [CommRing S] (l : R →+ S) {m n : ℕ}
    {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) R} {g : Matrix (Fin 2) (Fin 2) ℤ}
    (h : Commutes F (g.map (Int.castRingHom R))) :
    Commutes (F.map l) (g.map (Int.castRingHom S)) := by
  rw [Commutes, ← power_map, ← power_map] at h ⊢
  ext s' s
  have h1 := congrArg l (congrFun (congrFun h s') s)
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun r _ => ?_).trans (h1.trans (Finset.sum_congr rfl fun r _ => ?_))
  · simp only [Matrix.map_apply, Int.coe_castRingHom]
    rw [mul_comm, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul, mul_comm]
  · simp only [Matrix.map_apply, Int.coe_castRingHom]
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

/-- A map that is equivariant for a lower unitriangular matrix and pairs to zero with all maps that
are equivariant for the upper ones vanishes. -/
theorem eq_zero_of_trace_eq_zero [CharZero k] {m n : ℕ}
    {F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) k}
    (hl : Commutes F (lower 1))
    (h : ∀ H : Matrix (Fin m → Fin 2) (Fin n → Fin 2) k, (∀ t : k, Commutes H (upper t)) →
      Matrix.trace (H * F) = 0) : F = 0 := by
  ext s' s
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_
  have hX : Commutes (F.map l) (lower (1 : ℚ)) := by
    have h1 := Commutes.map_intCast (l : k →+ ℚ) (F := F) (g := lower 1)
      (by rwa [map_lower, map_one])
    rwa [map_lower, map_one] at h1
  have hT : Commutes ((F.map l)ᵀ.map (algebraMap ℚ k)) (upper 1) := by
    have h1 : Commutes (F.map l)ᵀ (upper (1 : ℚ)) := by
      have h2 := congrArg Matrix.transpose hX
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← power_transpose, ← power_transpose,
        ← upper_transpose, Matrix.transpose_transpose] at h2
      exact h2.symm
    have h3 := congrArg (fun M => M.map (algebraMap ℚ k)) h1
    simp only [Matrix.map_mul, power_map, map_upper, map_one] at h3
    exact h3
  have h1 := congrArg l (h _ (commutes_upper_of_one hT))
  rw [map_zero, Matrix.trace, map_sum] at h1
  have h2 (i : Fin m → Fin 2) :
      l (Matrix.diag ((F.map l)ᵀ.map (algebraMap ℚ k) * F) i) = ∑ j, l (F j i) * l (F j i) := by
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, Matrix.transpose_apply]
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simp only [h2] at h1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_self_nonneg _] at h1
  have h3 := h1 s (Finset.mem_univ s)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _] at h3
  exact mul_self_eq_zero.1 (h3 s' (Finset.mem_univ s'))

end ComplementaryLemmas.ReductiveEnvelope

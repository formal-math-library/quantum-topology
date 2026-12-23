/-
Compact groups of two by two matrices.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-!
# Compact groups of two by two matrices

The traces of a compact group of matrices over a nonarchimedean field are integral, and those of a
compact group of real matrices of determinant one lie between `-2` and `2`.  It follows that a
compact group that contains the integral matrices of determinant one consists of integral matrices,
and that a compact group that contains the rotations consists of orthogonal matrices.

## Main results

* `ComplementaryLemmas.GLTwoIwasawa.norm_apply_le_one`
* `ComplementaryLemmas.GLTwoIwasawa.transpose_mul_self_eq_one_of_mem`
-/

open Matrix

namespace ComplementaryLemmas.GLTwoIwasawa

/-- The square of the trace is the trace of the square and twice the determinant. -/
theorem trace_sq_fin_two {R : Type*} [CommRing R] (m : Matrix (Fin 2) (Fin 2) R) :
    m.trace ^ 2 = (m ^ 2).trace + 2 * m.det := by
  rw [pow_two m, trace_fin_two, trace_fin_two, det_fin_two, mul_apply, mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  ring

section Norm

variable {F : Type*} [NormedField F] {L : Subgroup (GL (Fin 2) F)}

/-- The determinants of a compact group of matrices have norm one. -/
theorem norm_det_eq_one (hL : IsCompact (L : Set (GL (Fin 2) F))) {g : GL (Fin 2) F} (hg : g ∈ L) :
    ‖(g : Matrix (Fin 2) (Fin 2) F).det‖ = 1 := by
  obtain ⟨C, hC⟩ := (hL.image (Units.continuous_val.matrix_det)).isBounded.exists_norm_le
  have h {x : GL (Fin 2) F} (hx : x ∈ L) : ‖(x : Matrix (Fin 2) (Fin 2) F).det‖ ≤ 1 := by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 h)
    have : ‖((x ^ n : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det‖ ≤ C :=
      hC _ ⟨x ^ n, L.pow_mem hx n, rfl⟩
    rw [Units.val_pow_eq_pow_val, det_pow, norm_pow] at this
    exact absurd hn this.not_gt
  refine (h hg).antisymm ?_
  have h1 := h (L.inv_mem hg)
  have h2 : ‖(g : Matrix (Fin 2) (Fin 2) F).det‖ *
      ‖((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Units.mul_inv, det_one, norm_one]
  nlinarith [norm_nonneg (g : Matrix (Fin 2) (Fin 2) F).det,
    norm_nonneg ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det]

/-- The traces of a compact group of matrices over a nonarchimedean field are integral. -/
theorem norm_trace_le_one [IsUltrametricDist F] (hL : IsCompact (L : Set (GL (Fin 2) F)))
    {g : GL (Fin 2) F} (hg : g ∈ L) : ‖(g : Matrix (Fin 2) (Fin 2) F).trace‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (hL.image (Units.continuous_val.matrix_trace)).isBounded.exists_norm_le
  by_contra h
  rw [not_le] at h
  have key (n : ℕ) : ‖(g : Matrix (Fin 2) (Fin 2) F).trace‖ ^ 2 ^ n ≤
      ‖((g ^ 2 ^ n : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      set x := g ^ 2 ^ n
      have hx : x ∈ L := L.pow_mem hg _
      have h1 : 1 < ‖(x : Matrix (Fin 2) (Fin 2) F).trace‖ :=
        (one_lt_pow₀ h (by positivity)).trans_le ih
      have h2 : ‖2 * (x : Matrix (Fin 2) (Fin 2) F).det‖ ≤ 1 := by
        rw [norm_mul, norm_det_eq_one hL hx, mul_one]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one F 2
      have h3 := IsUltrametricDist.norm_add_le_max ((x : Matrix (Fin 2) (Fin 2) F) ^ 2).trace
        (2 * (x : Matrix (Fin 2) (Fin 2) F).det)
      rw [← trace_sq_fin_two, norm_pow, le_max_iff] at h3
      rw [pow_succ 2 n, pow_mul, pow_mul, Units.val_pow_eq_pow_val]
      refine (pow_le_pow_left₀ (by positivity) ih 2).trans (h3.resolve_right fun h4 => ?_)
      exact absurd (h4.trans h2) (one_lt_pow₀ h1 two_ne_zero).not_ge
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
  have h1 := (key n).trans (hC _ ⟨g ^ 2 ^ n, L.pow_mem hg _, rfl⟩)
  exact absurd (hn.trans_le (pow_le_pow_right₀ h.le n.lt_two_pow_self.le)) h1.not_gt

/-- Over a nonarchimedean field a compact group that contains `(1 1; 0 1)`, `(1 0; 1 1)` and
`(1 -1; 1 0)` consists of matrices with integral entries. -/
theorem norm_apply_le_one [IsUltrametricDist F] (hL : IsCompact (L : Set (GL (Fin 2) F)))
    (h1 : ∃ k ∈ L, (k : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1])
    (h2 : ∃ k ∈ L, (k : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 1, 1])
    (h3 : ∃ k ∈ L, (k : Matrix (Fin 2) (Fin 2) F) = !![1, -1; 1, 0]) {g : GL (Fin 2) F}
    (hg : g ∈ L) (i j : Fin 2) : ‖g i j‖ ≤ 1 := by
  have key {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
  have tr {m : Matrix (Fin 2) (Fin 2) F} (hm : ∃ k ∈ L, (k : Matrix (Fin 2) (Fin 2) F) = m) :
      ‖((g : Matrix (Fin 2) (Fin 2) F) * m).trace‖ ≤ 1 := by
    obtain ⟨k, hk, rfl⟩ := hm
    exact norm_trace_le_one hL (L.mul_mem hg hk)
  have t0 := tr ⟨1, L.one_mem, rfl⟩
  have t1 := tr h1
  have t2 := tr h2
  have t3 := tr h3
  rw [Units.val_one, Matrix.mul_one] at t0
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, mul_one, mul_zero, add_zero, mul_neg] at t0 t1 t2 t3
  have e10 : ‖g 1 0‖ ≤ 1 := by simpa using key t1 t0
  have e01 : ‖g 0 1‖ ≤ 1 := by simpa [add_sub_add_right_eq_sub] using key t2 t0
  have e00 : ‖g 0 0‖ ≤ 1 := by
    have := key (key t3 e01) (norm_neg (g 1 0) ▸ e10)
    rwa [show g 0 0 + g 0 1 + -g 1 0 - g 0 1 - -g 1 0 = g 0 0 by ring] at this
  have e11 : ‖g 1 1‖ ≤ 1 := by simpa using key t0 e00
  fin_cases i <;> fin_cases j
  exacts [e00, e01, e10, e11]

end Norm

/-- The traces of the matrices of determinant one in a compact group of real matrices are at most
two in absolute value. -/
theorem abs_trace_le_two {L : Subgroup (GL (Fin 2) ℝ)} (hL : IsCompact (L : Set (GL (Fin 2) ℝ)))
    {g : GL (Fin 2) ℝ} (hg : g ∈ L) (hd : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) :
    |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
  obtain ⟨C, hC⟩ := (hL.image (Units.continuous_val.matrix_trace)).isBounded.exists_norm_le
  by_contra h
  rw [not_le, ← sub_pos] at h
  have key (n : ℕ) : 2 ^ n * (|(g : Matrix (Fin 2) (Fin 2) ℝ).trace| - 2) ≤
      |((g ^ 2 ^ n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).trace| - 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := trace_sq_fin_two ((g ^ 2 ^ n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_succ, Units.val_pow_eq_pow_val g (2 ^ n),
        det_pow, hd, one_pow, ← Units.val_pow_eq_pow_val, ← sq_abs] at h1
      have h2 := le_abs_self ((g ^ 2 ^ (n + 1) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).trace
      have h3 : 0 < (2 : ℝ) ^ n * (|(g : Matrix (Fin 2) (Fin 2) ℝ).trace| - 2) := by positivity
      rw [pow_succ]
      nlinarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / (|(g : Matrix (Fin 2) (Fin 2) ℝ).trace| - 2))
    one_lt_two
  have h1 : |((g ^ 2 ^ n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ C :=
    hC _ ⟨g ^ 2 ^ n, L.pow_mem hg _, rfl⟩
  rw [div_lt_iff₀ h] at hn
  linarith [key n]

/-- A real matrix of determinant one whose products with all rotations have trace at most
two is a rotation. -/
theorem transpose_mul_self_eq_one {m : Matrix (Fin 2) (Fin 2) ℝ} (hd : m.det = 1)
    (h : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → |(m * !![x, -y; y, x]).trace| ≤ 2) : mᵀ * m = 1 := by
  rw [det_fin_two] at hd
  have hr : 0 < (m 0 0 + m 1 1) ^ 2 + (m 0 1 - m 1 0) ^ 2 := by
    nlinarith [sq_nonneg (m 0 0), sq_nonneg (m 1 1), sq_nonneg (m 0 1), sq_nonneg (m 1 0)]
  set r := √((m 0 0 + m 1 1) ^ 2 + (m 0 1 - m 1 0) ^ 2)
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hr2 : r ^ 2 = (m 0 0 + m 1 1) ^ 2 + (m 0 1 - m 1 0) ^ 2 := Real.sq_sqrt hr.le
  have ht : (m * !![(m 0 0 + m 1 1) / r, -((m 0 1 - m 1 0) / r); (m 0 1 - m 1 0) / r,
      (m 0 0 + m 1 1) / r]).trace = r := by
    simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    field_simp
    linarith
  have h1 := h ((m 0 0 + m 1 1) / r) ((m 0 1 - m 1 0) / r) (by field_simp; linarith)
  rw [ht, abs_of_pos hr0] at h1
  have h2 : (m 0 0 - m 1 1) ^ 2 + (m 0 1 + m 1 0) ^ 2 ≤ 0 := by nlinarith
  have h3 : m 0 0 = m 1 1 := by nlinarith [sq_nonneg (m 0 0 - m 1 1), sq_nonneg (m 0 1 + m 1 0)]
  have h4 : m 0 1 = -m 1 0 := by nlinarith [sq_nonneg (m 0 0 - m 1 1), sq_nonneg (m 0 1 + m 1 0)]
  rw [h3, h4] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, h3, h4] <;> first | linear_combination hd | ring

/-- A compact group of real matrices that contains the rotations consists of orthogonal matrices. -/
theorem transpose_mul_self_eq_one_of_mem {L : Subgroup (GL (Fin 2) ℝ)}
    (hL : IsCompact (L : Set (GL (Fin 2) ℝ))) (hR : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      ∃ k ∈ L, (k : Matrix (Fin 2) (Fin 2) ℝ) = !![x, -y; y, x]) {g : GL (Fin 2) ℝ} (hg : g ∈ L) :
    (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hn := norm_det_eq_one hL hg
  rw [Real.norm_eq_abs, abs_eq zero_le_one] at hn
  obtain hd | hd := hn
  · refine transpose_mul_self_eq_one hd fun x y hxy => ?_
    obtain ⟨k, hk, e⟩ := hR x y hxy
    rw [← e]
    refine abs_trace_le_two hL (L.mul_mem hg hk) ?_
    rw [Units.val_mul, det_mul, hd, e, det_fin_two_of]
    linarith
  · have h (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * !![x, -y; y, x]).trace = 0 := by
      obtain ⟨k, hk, e⟩ := hR x y hxy
      rw [← e, ← Units.val_mul]
      have h1 : ((g * k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
        rw [Units.val_mul, det_mul, hd, e, det_fin_two_of]
        linarith
      have h2 := trace_sq_fin_two ((g * k : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      have h3 := abs_trace_le_two hL (L.pow_mem (L.mul_mem hg hk) 2) (by
        rw [Units.val_pow_eq_pow_val, det_pow, h1]
        norm_num)
      rw [h1, ← Units.val_pow_eq_pow_val] at h2
      have h4 := (le_abs_self _).trans h3
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have h1 := h 1 0 (by norm_num)
    have h2 := h 0 1 (by norm_num)
    simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] at h1 h2
    rw [det_fin_two] at hd
    have h3 : g 1 1 = -g 0 0 := by linarith
    have h4 : g 0 1 = g 1 0 := by linarith
    rw [h3, h4] at hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, h3, h4] <;>
      first | linear_combination -hd | ring

end ComplementaryLemmas.GLTwoIwasawa

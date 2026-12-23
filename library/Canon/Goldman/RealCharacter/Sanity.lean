import Canon.Goldman.RealCharacter
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis

/-!
# The real character and the real trace form: tests

The values `tr`, `2 Re tr` and `4 Re tr` over `ℝ`, `ℂ` and the quaternions; conjugation
invariance; the trace form is symmetric, invariant under conjugation and nondegenerate.
-/

noncomputable section

open scoped Quaternion

namespace Goldman

namespace RealCharacterSanity

variable {K : Type*} [Ring K] [Algebra ℝ K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The real character is the sum over the diagonal of the traces of left multiplications. -/
theorem realCharacter_eq_sum [Module.Free ℝ K] [Module.Finite ℝ K] (A : Matrix n n K) :
    realCharacter A = ∑ i, LinearMap.trace ℝ K (LinearMap.mulLeft ℝ (A i i)) := by
  classical
  let b := Module.Free.chooseBasis ℝ K
  rw [realCharacter, LinearMap.trace_eq_matrix_trace ℝ (Pi.basis fun _ : n => b)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [realLinearAction, Pi.basis_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Value over the reals: the trace. -/
theorem realCharacter_real (A : Matrix n n ℝ) : realCharacter A = A.trace := by
  rw [realCharacter_eq_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.singleton Unit ℝ)]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

/-- Value over the complex numbers: twice the real part of the trace. -/
theorem realCharacter_complex (A : Matrix n n ℂ) : realCharacter A = 2 * A.trace.re := by
  rw [realCharacter_eq_sum, Matrix.trace, ← Complex.reLm_coe, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, Fin.sum_univ_two, two_mul]

/-- Value over the quaternions: four times the real part of the trace. -/
theorem realCharacter_quaternion (A : Matrix n n ℍ[ℝ]) :
    realCharacter A = 4 * ∑ i, (A i i).re := by
  rw [realCharacter_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let b : Module.Basis (Fin 4) ℝ ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)
  have hb : ∀ (q : ℍ[ℝ]) (j : Fin 4), b.repr q j = ![q.re, q.imI, q.imJ, q.imK] j :=
    fun _ _ => rfl
  have hv : ∀ (q : ℍ[ℝ]) (j : Fin 4),
      (∀ k, ![q.re, q.imI, q.imJ, q.imK] k = if j = k then 1 else 0) → b j = q := by
    intro q j h
    refine b.ext_elem fun k => ?_
    rw [hb q k, h k, b.repr_self_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hb]
  rw [hv ⟨1, 0, 0, 0⟩ 0 (by intro k; fin_cases k <;> simp),
    hv ⟨0, 1, 0, 0⟩ 1 (by intro k; fin_cases k <;> simp),
    hv ⟨0, 0, 1, 0⟩ 2 (by intro k; fin_cases k <;> simp),
    hv ⟨0, 0, 0, 1⟩ 3 (by intro k; fin_cases k <;> simp)]
  simp only [Matrix.cons_val]
  erw [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

/-- At the identity the real character is the real dimension of `Kⁿ`. -/
theorem realCharacter_one [Module.Free ℝ K] [Module.Finite ℝ K] :
    realCharacter (1 : Matrix n n K) = (Fintype.card n * Module.finrank ℝ K : ℕ) := by
  simp [realCharacter_eq_sum]

/-- Value: the diagonal matrix of `i` over `ℂ` has real character `0`, that of `3` has `6`. -/
theorem realCharacter_complex_values :
    realCharacter (Matrix.scalar (Fin 1) Complex.I) = 0 ∧
      realCharacter (Matrix.scalar (Fin 1) (3 : ℂ)) = 6 := by
  refine ⟨by simp [realCharacter_complex], ?_⟩
  simp [realCharacter_complex]
  norm_num

omit [DecidableEq n] in
/-- The real character of a product does not depend on the order of the factors. -/
theorem realCharacter_mul_comm [Module.Free ℝ K] [Module.Finite ℝ K] (A B : Matrix n n K) :
    realCharacter (A * B) = realCharacter (B * A) := by
  have h : ∀ C D : Matrix n n K,
      realLinearAction (C * D) = realLinearAction C * realLinearAction D :=
    fun C D => LinearMap.ext fun v => (Matrix.mulVec_mulVec v C D).symm
  rw [realCharacter, realCharacter, h, h, LinearMap.trace_mul_comm]

/-- The trace form pairs two matrices by the real character of their product. -/
theorem realTraceForm_complex (X Y : Matrix n n ℂ) :
    realTraceForm ℂ n X Y = 2 * (X * Y).trace.re :=
  realCharacter_complex (X * Y)

omit [DecidableEq n] in
/-- The trace form is symmetric. -/
theorem realTraceForm_comm [Module.Free ℝ K] [Module.Finite ℝ K] (X Y : Matrix n n K) :
    realTraceForm K n X Y = realTraceForm K n Y X :=
  realCharacter_mul_comm X Y

/-- The trace form is invariant under conjugation by invertible matrices. -/
theorem realTraceForm_conj [Module.Free ℝ K] [Module.Finite ℝ K] (g : (Matrix n n K)ˣ)
    (X Y : Matrix n n K) :
    realTraceForm K n (g.1 * X * (g⁻¹).1) (g.1 * Y * (g⁻¹).1) = realTraceForm K n X Y := by
  show realCharacter (g.1 * X * (g⁻¹).1 * (g.1 * Y * (g⁻¹).1)) = realCharacter (X * Y)
  rw [show g.1 * X * (g⁻¹).1 * (g.1 * Y * (g⁻¹).1) = g.1 * (X * Y * (g⁻¹).1) by
    simp [mul_assoc], realCharacter_mul_comm]
  simp [mul_assoc]

/-- The trace form of the real matrices is nondegenerate. -/
theorem realTraceForm_real_nondegenerate (X : Matrix n n ℝ)
    (h : ∀ Y, realTraceForm ℝ n X Y = 0) : X = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  rw [show realTraceForm ℝ n X (Matrix.single j i 1) =
      realCharacter (X * Matrix.single j i 1) from rfl, realCharacter_real,
    Matrix.trace_mul_comm, Matrix.trace_single_mul] at this
  simpa using this

/-- On real one-by-one matrices the form is the product of the entries. -/
theorem realTraceForm_one_by_one (a b : ℝ) :
    realTraceForm ℝ (Fin 1) !![a] !![b] = a * b := by
  show realCharacter (!![a] * !![b]) = a * b
  simp [realCharacter_real]

/-- A nilpotent matrix is orthogonal to itself and pairs to `2` with its transpose. -/
theorem realTraceForm_nilpotent :
    realTraceForm ℂ (Fin 2) !![0, 1; 0, 0] !![0, 1; 0, 0] = 0 ∧
      realTraceForm ℂ (Fin 2) !![0, 1; 0, 0] !![0, 0; 1, 0] = 2 := by
  constructor <;> simp [realTraceForm_complex, Matrix.trace_fin_two]

end RealCharacterSanity

end Goldman

end

/-
The orthogonal projection onto the row space of a complex matrix.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The projection of a matrix with independent rows

For a complex matrix `R` with independent rows `Rᴴ (R Rᴴ)⁻¹` solves `R e = u` in the orthogonal
complement of the kernel, and `Rᴴ (R Rᴴ)⁻¹ R` is the projection onto it.  The projection depends
on the kernel alone, and both depend smoothly on the matrix.

## Main definitions and results

* `RowProjection.rowSolve`, `RowProjection.rowProj`.
* `RowProjection.rowProj_eq_rowProj`: the projection is determined by the kernel.
* `RowProjection.contDiffOn_rowSolve`, `RowProjection.contDiffOn_rowProj`: smoothness.
-/

open scoped ComplexConjugate ContDiff Matrix

noncomputable section

namespace RowProjection

variable {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n] [DecidableEq m] [DecidableEq m']
  [DecidableEq n]

/-- The right inverse with values orthogonal to the kernel. -/
def rowSolve (R : Matrix m n ℂ) : Matrix n m ℂ := Rᴴ * (R * Rᴴ)⁻¹

/-- The projection onto the orthogonal complement of the kernel. -/
def rowProj (R : Matrix m n ℂ) : Matrix n n ℂ := rowSolve R * R

omit [DecidableEq n] in
/-- Independent rows have an invertible Gram matrix. -/
theorem det_gram_ne_zero {R : Matrix m n ℂ}
    (h : ∀ y : m → ℂ, y ᵥ* R = 0 → y = 0) : (R * Rᴴ).det ≠ 0 := fun hdet => by
  obtain ⟨u, hu, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  open scoped ComplexOrder in
  have hz : Rᴴ *ᵥ u = 0 := dotProduct_star_self_eq_zero.1 (by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h0, dotProduct_zero])
  refine hu (star_eq_zero.1 (h (star u) ?_))
  rw [← Matrix.conjTranspose_conjTranspose R, ← Matrix.star_mulVec, hz, star_zero]

variable {R : Matrix m n ℂ}

omit [DecidableEq n] in
/-- It is a right inverse. -/
theorem mul_rowSolve (h : (R * Rᴴ).det ≠ 0) : R * rowSolve R = 1 := by
  rw [rowSolve, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.isUnit]

omit [DecidableEq n] in
/-- The projection has the kernel and the rows of the matrix. -/
theorem mul_rowProj (h : (R * Rᴴ).det ≠ 0) : R * rowProj R = R := by
  rw [rowProj, ← Matrix.mul_assoc, mul_rowSolve h, Matrix.one_mul]

omit [DecidableEq n] in
/-- The projection fixes the solutions. -/
theorem rowProj_mul_rowSolve (h : (R * Rᴴ).det ≠ 0) : rowProj R * rowSolve R = rowSolve R := by
  rw [rowProj, Matrix.mul_assoc, mul_rowSolve h, Matrix.mul_one]

omit [DecidableEq n] in
/-- It is idempotent. -/
theorem rowProj_mul_self (h : (R * Rᴴ).det ≠ 0) : rowProj R * rowProj R = rowProj R := by
  nth_rw 2 [rowProj]
  rw [← Matrix.mul_assoc, rowProj_mul_rowSolve h, rowProj]

omit [DecidableEq n] in
/-- Its trace is the number of rows. -/
theorem trace_rowProj (h : (R * Rᴴ).det ≠ 0) : (rowProj R).trace = Fintype.card m := by
  rw [rowProj, Matrix.trace_mul_comm, mul_rowSolve h, Matrix.trace_one]

omit [DecidableEq n] in
/-- It is self-adjoint. -/
theorem conjTranspose_rowProj (R : Matrix m n ℂ) : (rowProj R)ᴴ = rowProj R := by
  simp only [rowProj, rowSolve, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- It commutes with conjugation. -/
theorem map_conj_rowProj {R : Matrix m n ℂ} (h : (R * Rᴴ).det ≠ 0) :
    (rowProj R).map conj = rowProj (R.map conj) := by
  have hinv : (R * Rᴴ)⁻¹.map conj = (R.map conj * (R.map conj)ᴴ)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← Matrix.conjTranspose_map conj fun z => (Complex.conj_conj z).trans
      (Complex.conj_conj z).symm, ← Matrix.map_mul, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ h.isUnit, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [rowProj, rowProj, rowSolve, rowSolve, Matrix.map_mul, Matrix.map_mul, hinv,
    Matrix.conjTranspose_map conj fun z => rfl]

omit [Fintype m'] [DecidableEq m'] in
/-- A matrix vanishing on the kernel is unchanged by the projection. -/
theorem mul_rowProj_of_ker {R' : Matrix m' n ℂ} (h : (R * Rᴴ).det ≠ 0)
    (hker : ∀ v, R *ᵥ v = 0 → R' *ᵥ v = 0) : R' * rowProj R = R' := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have h0 := hker (rowProj R *ᵥ Pi.single j 1 - Pi.single j 1)
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_rowProj h, sub_self])
  rwa [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h0

/-- **The projection depends on the kernel alone.** -/
theorem rowProj_eq_rowProj {R' : Matrix m' n ℂ} (h : (R * Rᴴ).det ≠ 0)
    (h' : (R' * R'ᴴ).det ≠ 0) (hker : ∀ v, R *ᵥ v = 0 ↔ R' *ᵥ v = 0) :
    rowProj R = rowProj R' := by
  have e1 : rowProj R' * rowProj R = rowProj R' := by
    rw [show rowProj R' = rowSolve R' * R' from rfl, Matrix.mul_assoc,
      mul_rowProj_of_ker h fun v => (hker v).1]
  have e2 : rowProj R * rowProj R' = rowProj R := by
    rw [show rowProj R = rowSolve R * R from rfl, Matrix.mul_assoc,
      mul_rowProj_of_ker h' fun v => (hker v).2]
  have e3 := congrArg Matrix.conjTranspose e1
  rw [Matrix.conjTranspose_mul, conjTranspose_rowProj, conjTranspose_rowProj] at e3
  rw [← e2, e3]

/-- The left inverse of a matrix with independent columns, zero off their span. -/
def colSolve (F : Matrix n m ℂ) : Matrix m n ℂ := (rowSolve Fᴴ)ᴴ

omit [DecidableEq n] in
/-- Independent columns give independent rows of the adjoint. -/
theorem det_gram_conjTranspose_ne_zero {F : Matrix n m ℂ} (h : ∀ v, F *ᵥ v = 0 → v = 0) :
    (Fᴴ * Fᴴᴴ).det ≠ 0 :=
  det_gram_ne_zero fun y hy => star_eq_zero.1 (h (star y) (by
    rw [← Matrix.conjTranspose_conjTranspose F, Matrix.mulVec_conjTranspose, star_star, hy,
      star_zero]))

omit [DecidableEq n] in
/-- It is a left inverse. -/
theorem colSolve_mul {F : Matrix n m ℂ} (h : ∀ v, F *ᵥ v = 0 → v = 0) : colSolve F * F = 1 := by
  have := congrArg Matrix.conjTranspose (mul_rowSolve (det_gram_conjTranspose_ne_zero h))
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one] at this

omit [DecidableEq n] in
/-- As many independent columns as the trace of a projection fixing them give the projection. -/
theorem mul_colSolve_eq {F : Matrix n m ℂ} {P : Matrix n n ℂ} (h : ∀ v, F *ᵥ v = 0 → v = 0)
    (hP : P * P = P) (hPh : Pᴴ = P) (htr : P.trace = Fintype.card m) (hPF : P * F = F) :
    F * colSolve F = P := by
  have hd := det_gram_conjTranspose_ne_zero h
  have hFE : F * colSolve F = rowProj Fᴴ := by
    rw [← conjTranspose_rowProj Fᴴ, rowProj, colSolve, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [hFE]
  have h1 : P * rowProj Fᴴ = rowProj Fᴴ := by rw [← hFE, ← Matrix.mul_assoc, hPF]
  have h2 : rowProj Fᴴ * P = rowProj Fᴴ := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, hPh, conjTranspose_rowProj] at this
  have h3 : (P - rowProj Fᴴ)ᴴ * (P - rowProj Fᴴ) = P - rowProj Fᴴ := by
    rw [Matrix.conjTranspose_sub, hPh, conjTranspose_rowProj, sub_mul, mul_sub, mul_sub, hP, h1,
      h2, rowProj_mul_self hd]
    abel
  open scoped ComplexOrder in
  have h4 : P - rowProj Fᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [h3, Matrix.trace_sub, htr, trace_rowProj hd, sub_self])
  exact (sub_eq_zero.1 h4).symm

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
  {A : E → Matrix m n ℂ} {r : WithTop ℕ∞}

omit [DecidableEq n] in
/-- Products of smooth families are smooth. -/
theorem contDiffOn_mul {l o : Type*} {B : E → Matrix l n ℂ} {C : E → Matrix n o ℂ}
    (hB : ∀ i j, ContDiffOn ℝ r (fun x => B x i j) s)
    (hC : ∀ i j, ContDiffOn ℝ r (fun x => C x i j) s) (i : l) (j : o) :
    ContDiffOn ℝ r (fun x => (B x * C x) i j) s :=
  ContDiffOn.sum fun k _ => (hB i k).mul (hC k j)

omit [Fintype m'] [DecidableEq m'] [DecidableEq n] [Fintype n] in
/-- The inverses of a smooth family of invertible matrices are smooth. -/
theorem contDiffOn_inv {B : E → Matrix m m ℂ} (hB : ∀ i j, ContDiffOn ℝ r (fun x => B x i j) s)
    (hd : ∀ x ∈ s, (B x).det ≠ 0) (i j : m) : ContDiffOn ℝ r (fun x => (B x)⁻¹ i j) s := by
  have hdet : ∀ {C : E → Matrix m m ℂ}, (∀ i j, ContDiffOn ℝ r (fun x => C x i j) s) →
      ContDiffOn ℝ r (fun x => (C x).det) s := fun hC => by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hC _ _)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((hdet hB).inv hd).mul (hdet fun k l => ?_)
  by_cases h : k = j
  · simp only [h, Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne h]
    exact hB k l

omit [DecidableEq n] in
/-- The solutions depend smoothly on the matrix. -/
theorem contDiffOn_rowSolve (hA : ∀ i j, ContDiffOn ℝ r (fun x => A x i j) s)
    (hd : ∀ x ∈ s, (A x * (A x)ᴴ).det ≠ 0) (i : n) (j : m) :
    ContDiffOn ℝ r (fun x => rowSolve (A x) i j) s := by
  have hH : ∀ i j, ContDiffOn ℝ r (fun x => (A x)ᴴ i j) s := fun i j =>
    Complex.conjCLE.contDiff.comp_contDiffOn (hA j i)
  exact ContDiffOn.sum fun k _ => (hH i k).mul
    (contDiffOn_inv (contDiffOn_mul hA hH) hd k j)

omit [DecidableEq n] in
/-- So does the projection. -/
theorem contDiffOn_rowProj (hA : ∀ i j, ContDiffOn ℝ r (fun x => A x i j) s)
    (hd : ∀ x ∈ s, (A x * (A x)ᴴ).det ≠ 0) (i j : n) :
    ContDiffOn ℝ r (fun x => rowProj (A x) i j) s :=
  ContDiffOn.sum fun k _ => (contDiffOn_rowSolve hA hd i k).mul (hA k j)

omit [DecidableEq n] in
/-- So do the left inverses. -/
theorem contDiffOn_colSolve {F : E → Matrix n m ℂ}
    (hF : ∀ i j, ContDiffOn ℝ r (fun x => F x i j) s)
    (h : ∀ x ∈ s, ∀ v, F x *ᵥ v = 0 → v = 0) (i : m) (j : n) :
    ContDiffOn ℝ r (fun x => colSolve (F x) i j) s :=
  Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_rowSolve (A := fun x => (F x)ᴴ)
    (fun a b => Complex.conjCLE.contDiff.comp_contDiffOn (hF b a))
    (fun x hx => det_gram_conjTranspose_ne_zero (h x hx)) j i)

end Smooth

end RowProjection

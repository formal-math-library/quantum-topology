import Canon.Algebra.Algebra.Subalgebra.ConditionalExpectation
import Canon.CategoryTheory.Monoidal.Frobenius.Canonical
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

namespace ConditionalExpectationTests

open Matrix

/-- The diagonal subalgebra of `M₂(ℚ)`: the range of `Matrix.diagonal`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
noncomputable def diagSub : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  (Matrix.diagonalAlgHom ℚ : (Fin 2 → ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).range

/-- A diagonal matrix lies in the diagonal subalgebra.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem diagonal_mem_diagSub (d : Fin 2 → ℚ) : Matrix.diagonal d ∈ diagSub :=
  ⟨d, rfl⟩

/-- Every element of the diagonal subalgebra is a diagonal matrix.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem exists_diagonal_eq (b : diagSub) :
    ∃ d : Fin 2 → ℚ, Matrix.diagonal d = (b : Matrix (Fin 2) (Fin 2) ℚ) := by
  obtain ⟨d, hd⟩ := b.2
  exact ⟨d, hd⟩

/-- The expectation onto the diagonal: `E(a) = diag(a₀₀, a₁₁)`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
noncomputable def diagExp : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] diagSub where
  toFun a := ⟨Matrix.diagonal fun i => a i i, diagonal_mem_diagSub _⟩
  map_add' a a' := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h]
  map_smul' c a := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h]

/-- The value of the diagonal expectation, as a matrix.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem coe_diagExp (a : Matrix (Fin 2) (Fin 2) ℚ) :
    (diagExp a : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal fun i => a i i :=
  rfl

/-- The diagonal expectation obeys `E(b a b') = b E(a) b'` for diagonal `b, b'`: a conditional
expectation of `M₂(ℚ)` onto its diagonal subalgebra.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem isConditionalExpectation_diagExp : diagSub.IsConditionalExpectation diagExp := by
  refine ⟨fun a b b' => ?_⟩
  obtain ⟨d, hd⟩ := exists_diagonal_eq b
  obtain ⟨d', hd'⟩ := exists_diagonal_eq b'
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, coe_diagExp]
  rw [← hd, ← hd']
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The zero map is a conditional expectation onto the diagonal: a degenerate example (every
side of the law is zero).
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem isConditionalExpectation_zero :
    diagSub.IsConditionalExpectation (0 : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] diagSub) :=
  Subalgebra.IsConditionalExpectation.zero

/-- A computed value: `E [[1, 2], [3, 4]] = diag(1, 4)`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem diagExp_value :
    (diagExp !![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, 4] := by
  rw [coe_diagExp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A conditional expectation need not be multiplicative: for the matrix units `e₀₁, e₁₀`,
`E(e₀₁ e₁₀) = diag(1, 0)` while `E(e₀₁) E(e₁₀) = 0`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem diagExp_not_multiplicative :
    diagExp (!![0, 1; 0, 0] * !![0, 0; 1, 0]) ≠
      diagExp !![0, 1; 0, 0] * diagExp !![0, 0; 1, 0] := by
  intro h
  have h' := congrArg (fun x : diagSub => (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  simp [coe_diagExp, Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- The law does not force `E(1) = 1`: `2 • E` is a conditional expectation onto the diagonal,
and it does not send `1` to `1`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem two_smul_diagExp :
    diagSub.IsConditionalExpectation ((2 : ℚ) • diagExp) ∧ ((2 : ℚ) • diagExp) 1 ≠ 1 := by
  refine ⟨isConditionalExpectation_diagExp.smul 2, fun h => ?_⟩
  have h' := congrArg (fun x : diagSub => (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  norm_num [coe_diagExp] at h'

/-- The map keeping the first column on the diagonal: `a ↦ diag(a₀₀, a₁₀)`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
noncomputable def colExp : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] diagSub where
  toFun a := ⟨Matrix.diagonal fun i => a i 0, diagonal_mem_diagSub _⟩
  map_add' a a' := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h]
  map_smul' c a := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h]

/-- The value of the first-column map, as a matrix.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.

Catalogue: qt-def-conditional-expectation. -/
theorem coe_colExp (a : Matrix (Fin 2) (Fin 2) ℚ) :
    (colExp a : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal fun i => a i 0 :=
  rfl

/-- The first-column map is left `B`-linear: `colExp(b a) = b colExp(a)` for diagonal `b`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem colExp_map_mul_left (a : Matrix (Fin 2) (Fin 2) ℚ) (b : diagSub) :
    colExp (b * a) = b * colExp a := by
  obtain ⟨d, hd⟩ := exists_diagonal_eq b
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, coe_colExp]
  rw [← hd]
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.diagonal_mul]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_mul]

/-- A non-example: the first-column map is left `B`-linear but not a conditional expectation,
since `colExp(e₁₀ · diag(1, 0)) = diag(0, 1)` while `colExp(e₁₀) · diag(1, 0) = 0`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem not_isConditionalExpectation_colExp : ¬ diagSub.IsConditionalExpectation colExp := by
  intro hE
  have h := hE.map_mul_mul !![0, 0; 1, 0] 1 ⟨Matrix.diagonal ![1, 0], diagonal_mem_diagSub _⟩
  have h' := congrArg (fun x : diagSub => (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1) h
  simp [coe_colExp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] at h'

/-- The step of the print's proof of Lemma 3.14: if `tr ∘ E = tr`, then for `x ∈ B` and `y ∈ A`,
`tr(xy) = tr ∘ E(xy) = tr(x E(y))`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (proof), pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem trace_mul_eq_trace_mul_expectation {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] {B : Subalgebra F A} {E : A →ₗ[F] B}
    (hE : B.IsConditionalExpectation E) (tr : A →ₗ[F] F) (htr : ∀ a, tr (E a) = tr a)
    (x : B) (y : A) : tr (x * y) = tr (x * E y) := by
  rw [← htr (x * y), hE.map_mul_left x y]
  rfl

/-- The matrix trace is a trace on `M₂(ℚ)` and the diagonal expectation preserves it:
`tr ∘ E = tr`, the print's hypothesis on `E`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (hypothesis),
pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem trace_diagExp :
    (Matrix.traceLinearMap (Fin 2) ℚ ℚ).IsAlgebraTrace ∧
      ∀ a : Matrix (Fin 2) (Fin 2) ℚ, Matrix.trace (diagExp a : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.trace a := by
  refine ⟨fun a b => Matrix.trace_mul_comm a b, fun a => ?_⟩
  simp [coe_diagExp, Matrix.trace, Fin.sum_univ_two]

/-- The print's step at the model: `tr(x y) = tr(x E(y))` for `x = diag(1, 2)` and
`y = [[1, 2], [3, 4]]`, both sides being `9`.
See more: Müger, From subfactors to categories and topology II, Lemma 3.14 (proof), pdf p. 16.
Catalogue: qt-def-conditional-expectation. -/
theorem trace_step_value :
    Matrix.trace (Matrix.diagonal ![1, 2] * !![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) = 9 ∧
      Matrix.trace (Matrix.diagonal ![1, 2] *
        (diagExp !![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ)) = 9 := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    norm_num
  · simp [coe_diagExp, Matrix.trace, Fin.sum_univ_two]
    norm_num

end ConditionalExpectationTests

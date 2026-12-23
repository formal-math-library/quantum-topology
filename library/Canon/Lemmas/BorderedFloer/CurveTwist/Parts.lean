/-
Matrices over the torus algebra by their coefficient matrices.
-/
import Canon.BorderedFloer.TypeD
import Canon.Lemmas.BorderedFloer.CurveClassification.Corners
import Mathlib.Data.Matrix.Block

/-!
# Coefficient matrices

A matrix over the torus algebra is the same as eight matrices over the field, one for each of its
two idempotents and six Reeb elements, and they multiply by the rules of the algebra.  For a
matrix compatible with type D structures each of them lives between generators in fixed
idempotents.

## Main definitions

* `BorderedFloer.CurveTwist.block`: the coefficient matrix between two sides.
* `BorderedFloer.CurveTwist.ofParts`: the matrix with given coefficient matrices.
* `BorderedFloer.CurveTwist.incl`: the inclusion of the generators in `ι₀`.
-/

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification

variable {G G' G'' : Type*}

/-- The matrix of coefficients between the sides `k` and `l`. -/
def block (f : Matrix G G' TorusAlgebra) (k l : Fin 4) : Matrix G G' (ZMod 2) :=
  f.map fun a => a.1 k l

/-- The matrix with the given coefficient matrices at `ι₀, ι₁, ρ₁, ρ₂, ρ₃, ρ₁₂, ρ₂₃, ρ₁₂₃`. -/
def ofParts (E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ : Matrix G G' (ZMod 2)) : Matrix G G' TorusAlgebra :=
  fun x y => ofCoeffs (E₀ x y) (E₁ x y) (A₁ x y) (A₂ x y) (A₃ x y) (A₁₂ x y) (A₂₃ x y) (A₁₂₃ x y)

section Apply

variable (E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ : Matrix G G' (ZMod 2))

@[simp] theorem block_ofParts_00 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 0 0 = E₀ := rfl

@[simp] theorem block_ofParts_11 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 1 1 = E₁ := rfl

@[simp] theorem block_ofParts_22 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 2 2 = E₀ := rfl

@[simp] theorem block_ofParts_33 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 3 3 = E₁ := rfl

@[simp] theorem block_ofParts_01 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 0 1 = A₁ := rfl

@[simp] theorem block_ofParts_12 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 1 2 = A₂ := rfl

@[simp] theorem block_ofParts_23 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 2 3 = A₃ := rfl

@[simp] theorem block_ofParts_02 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 0 2 = A₁₂ := rfl

@[simp] theorem block_ofParts_13 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 1 3 = A₂₃ := rfl

@[simp] theorem block_ofParts_03 :
    block (ofParts E₀ E₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) 0 3 = A₁₂₃ := rfl

end Apply

/-- There are no coefficients from a higher side to a lower one. -/
theorem block_eq_zero_of_lt (f : Matrix G G' TorusAlgebra) {k l : Fin 4} (h : l < k) :
    block f k l = 0 :=
  Matrix.ext fun x y => (f x y).2.1 k l h

/-- Opposite idempotent coefficients agree. -/
theorem block_22 (f : Matrix G G' TorusAlgebra) : block f 2 2 = block f 0 0 :=
  Matrix.ext fun x y => (f x y).2.2.1.symm

/-- Opposite idempotent coefficients agree. -/
theorem block_33 (f : Matrix G G' TorusAlgebra) : block f 3 3 = block f 1 1 :=
  Matrix.ext fun x y => (f x y).2.2.2.symm

/-- Matrices with the same eight coefficient matrices are equal. -/
theorem matrix_ext {f g : Matrix G G' TorusAlgebra} (h₀ : block f 0 0 = block g 0 0)
    (h₁ : block f 1 1 = block g 1 1) (k₁ : block f 0 1 = block g 0 1)
    (k₂ : block f 1 2 = block g 1 2) (k₃ : block f 2 3 = block g 2 3)
    (k₁₂ : block f 0 2 = block g 0 2) (k₂₃ : block f 1 3 = block g 1 3)
    (k₁₂₃ : block f 0 3 = block g 0 3) : f = g :=
  Matrix.ext fun x y => TorusAlgebra.ext (congrFun (congrFun h₀ x) y) (congrFun (congrFun h₁ x) y)
    (congrFun (congrFun k₁ x) y) (congrFun (congrFun k₂ x) y) (congrFun (congrFun k₃ x) y)
    (congrFun (congrFun k₁₂ x) y) (congrFun (congrFun k₂₃ x) y) (congrFun (congrFun k₁₂₃ x) y)

@[simp] theorem block_add (f g : Matrix G G' TorusAlgebra) (k l : Fin 4) :
    block (f + g) k l = block f k l + block g k l := rfl

@[simp] theorem block_zero (k l : Fin 4) : block (0 : Matrix G G' TorusAlgebra) k l = 0 := rfl

/-- Coefficient matrices multiply as matrices indexed by the sides. -/
theorem block_mul [Fintype G'] (f : Matrix G G' TorusAlgebra) (g : Matrix G' G'' TorusAlgebra)
    (k l : Fin 4) : block (f * g) k l = ∑ m, block f k m * block g m l := by
  ext x z
  simp only [block, Matrix.map_apply, Matrix.mul_apply, Matrix.sum_apply,
    AddSubmonoidClass.coe_finsetSum, coe_mul_apply]
  exact Finset.sum_comm

section Product

variable [Fintype G'] (f : Matrix G G' TorusAlgebra) (g : Matrix G' G'' TorusAlgebra)

theorem block_mul_00 : block (f * g) 0 0 = block f 0 0 * block g 0 0 := by
  simp [block_mul, Fin.sum_univ_four, block_eq_zero_of_lt]

theorem block_mul_11 : block (f * g) 1 1 = block f 1 1 * block g 1 1 := by
  simp [block_mul, Fin.sum_univ_four, block_eq_zero_of_lt]

theorem block_mul_01 :
    block (f * g) 0 1 = block f 0 0 * block g 0 1 + block f 0 1 * block g 1 1 := by
  simp [block_mul, Fin.sum_univ_four, block_eq_zero_of_lt]

theorem block_mul_12 :
    block (f * g) 1 2 = block f 1 1 * block g 1 2 + block f 1 2 * block g 0 0 := by
  simp [block_mul, Fin.sum_univ_four, block_eq_zero_of_lt, block_22]

theorem block_mul_23 :
    block (f * g) 2 3 = block f 0 0 * block g 2 3 + block f 2 3 * block g 1 1 := by
  simp [block_mul, Fin.sum_univ_four, block_eq_zero_of_lt, block_22, block_33]

theorem block_mul_02 :
    block (f * g) 0 2 =
      block f 0 0 * block g 0 2 + block f 0 1 * block g 1 2 + block f 0 2 * block g 0 0 := by
  simp [block_mul, Fin.sum_univ_four, block_eq_zero_of_lt, block_22]

theorem block_mul_13 :
    block (f * g) 1 3 =
      block f 1 1 * block g 1 3 + block f 1 2 * block g 2 3 + block f 1 3 * block g 1 1 := by
  simp [block_mul, Fin.sum_univ_four, block_eq_zero_of_lt, block_33]

theorem block_mul_03 :
    block (f * g) 0 3 = block f 0 0 * block g 0 3 + block f 0 1 * block g 1 3 +
      block f 0 2 * block g 2 3 + block f 0 3 * block g 1 1 := by
  simp [block_mul, Fin.sum_univ_four, block_33]

end Product

/-- The inclusion of the generators in `ι₀`. -/
def incl [DecidableEq G] (i : G → ZMod 2) : Matrix {x // i x = 0} G (ZMod 2) :=
  fun r y => if r.1 = y then 1 else 0

variable [DecidableEq G] [DecidableEq G'] {i : G → ZMod 2} {i' : G' → ZMod 2}

omit [DecidableEq G] in
/-- A matrix supported on columns in `ι₀` factors through the inclusion. -/
theorem mul_transpose_mul_incl [Fintype G'] {M : Matrix G G' (ZMod 2)}
    (h : ∀ x y, M x y ≠ 0 → i' y = 0) : M * (incl i')ᵀ * incl i' = M := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hy : i' y = 0
  · rw [Finset.sum_eq_single ⟨y, hy⟩ (fun r _ hr => by
      simp [incl, show r.1 ≠ y from fun e => hr (Subtype.ext e)]) (by simp)]
    simp [incl, Matrix.mul_apply]
  · rw [not_not.1 fun hM => hy (h x y hM)]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [incl, show r.1 ≠ y from fun e => hy (e ▸ r.2)]

omit [DecidableEq G'] in
/-- A matrix supported on rows in `ι₀` factors through the inclusion. -/
theorem transpose_incl_mul_incl_mul [Fintype G] {M : Matrix G G' (ZMod 2)}
    (h : ∀ x y, M x y ≠ 0 → i x = 0) : (incl i)ᵀ * (incl i * M) = M := by
  have := congrArg Matrix.transpose
    (mul_transpose_mul_incl (G := G') (G' := G) (i' := i) (M := Mᵀ) fun y x hy => h x y hy)
  simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this

variable [Fintype G] [Fintype G'] {N : TypeD G} {N' : TypeD G'}

/-- A coefficient of a compatible matrix joins generators of the idempotents of its sides. -/
theorem idem_of_block_ne_zero {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) {k l : Fin 4}
    {x : G} {y : G'} (h : block f k l x y ≠ 0) :
    N.idem x = sideIdem k ∧ N'.idem y = sideIdem l :=
  not_not.1 fun hn => h (coe_apply_eq_zero_of_isCompatible hf hn)

end BorderedFloer.CurveTwist

import Canon.CharacterVariety.TraceMatrix
import Canon.CharacterVariety.Character.Sanity
import Canon.Lemmas.CharacterVariety.TracePolynomial
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tests for the trace-coordinate matrix of González-Acuña and Montesinos

The entries as the source gives them; symmetry; one formula `2 * t_ij - t_i * t_j` for all
entries, and the form `t (a i * a j) - t (a i * (a j)⁻¹)`; the value at the character of a
representation, half the trace of `(A_i - A_i⁻¹) * (A_j - A_j⁻¹)`; the values at the trivial
character and at the characters of diagonal representations of the free abelian group of rank
two; the determinant of the two-by-two matrix, which is `-4` times the trace function of the
commutator minus `2`, so that it vanishes on the characters of a commutative group; the source's
case of the free group on two generators, where the matrix takes every value
`[x² - 4, 2 z - x y; 2 z - x y, y² - 4]` and its determinant is not the zero function.
-/

namespace CharacterVariety.TraceCoordinateMatrixSanity

open Matrix

variable {G : Type*} [Group G] {ι : Type*} [LinearOrder ι] (a : ι → G)

/-! ### The entries -/

/-- The diagonal entries are `t_i ^ 2 - 4`. -/
theorem apply_self (i : ι) :
    traceCoordinateMatrix a i i = traceFunction (a i) ^ 2 - 4 := by
  simp [traceCoordinateMatrix]

/-- The entries above the diagonal are `2 * t_ij - t_i * t_j`. -/
theorem apply_of_lt {i j : ι} (h : i < j) :
    traceCoordinateMatrix a i j =
      2 * traceFunction (a i * a j) - traceFunction (a i) * traceFunction (a j) := by
  simp [traceCoordinateMatrix, h.ne, min_eq_left h.le, max_eq_right h.le]

/-- The entries below the diagonal are those above it: `M i j = M j i`. -/
theorem apply_of_gt {i j : ι} (h : j < i) :
    traceCoordinateMatrix a i j = traceCoordinateMatrix a j i := by
  simp [traceCoordinateMatrix, h.ne, h.ne', min_comm i j, max_comm i j]

/-- The matrix is symmetric. -/
theorem isSymm : (traceCoordinateMatrix a).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · exact apply_of_gt a h
  · rfl
  · exact (apply_of_gt a h).symm

/-- The trace functions of `g * h` and of `h * g` coincide. -/
theorem traceFunction_mul_comm (g h : G) : traceFunction (g * h) = traceFunction (h * g) := by
  have := traceFunction_conj (h * g) g
  rw [mul_assoc, mul_inv_cancel_right] at this
  exact this

/-- The trace function of a square: `t (g * g) = t g ^ 2 - 2`. -/
theorem traceFunction_mul_self (g : G) : traceFunction (g * g) = traceFunction g ^ 2 - 2 := by
  have h := traceFunction_mul_add g g
  rw [mul_inv_cancel, traceFunction_one] at h
  rw [pow_two, ← h]
  ring

/-- One formula for all entries, on and off the diagonal and on both sides of it:
`M i j = 2 * t (a i * a j) - t_i * t_j`. -/
theorem apply_eq (i j : ι) :
    traceCoordinateMatrix a i j =
      2 * traceFunction (a i * a j) - traceFunction (a i) * traceFunction (a j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact apply_of_lt a h
  · rw [apply_self, traceFunction_mul_self]
    ring
  · rw [apply_of_gt a h, apply_of_lt a h, traceFunction_mul_comm (a j) (a i)]
    ring

/-- Every entry is a difference of two trace functions:
`M i j = t (a i * a j) - t (a i * (a j)⁻¹)`. -/
theorem apply_eq_sub (i j : ι) :
    traceCoordinateMatrix a i j =
      traceFunction (a i * a j) - traceFunction (a i * (a j)⁻¹) := by
  rw [apply_eq, ← traceFunction_mul_add (a i) (a j)]
  ring

/-! ### Values -/

/-- At the character of a representation `ρ`, with `A_i = ρ (a i)`, the entry `M i j` is half
the trace of `(A_i - A_i⁻¹) * (A_j - A_j⁻¹)`: the matrix is the Gram matrix of the trace form on
the matrices `(A_i - A_i⁻¹) / 2`, which have trace zero. -/
theorem apply_characterMap (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : ι) :
    traceCoordinateMatrix a i j (characterMapB ρ) =
      Matrix.trace (((ρ (a i)).1 - (ρ (a i))⁻¹.1) * ((ρ (a j)).1 - (ρ (a j))⁻¹.1)) / 2 := by
  rw [apply_eq_sub]
  show Matrix.trace (ρ (a i * a j)).1 - Matrix.trace (ρ (a i * (a j)⁻¹)).1 = _
  rw [map_mul, map_mul, map_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  generalize (ρ (a i)).1 = A
  generalize (ρ (a j)).1 = B
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.sub_apply, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- At the character of the trivial representation the matrix is zero. -/
theorem apply_trivial (i j : ι) :
    traceCoordinateMatrix a i j (characterMapB (1 : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ)) =
      0 := by
  rw [apply_characterMap]
  simp

/-- At the character of a representation of the free abelian group of rank two that sends the
two standard generators to `diag(l, l⁻¹)` and `diag(m, m⁻¹)`, the matrix of the two generators
is `[(l - l⁻¹)², (l - l⁻¹) (m - m⁻¹); (l - l⁻¹) (m - m⁻¹), (m - m⁻¹)²]`. -/
theorem map_torus_diagonal {l m : ℂ}
    {ρ : Multiplicative ℤ × Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h1 : (ρ (Multiplicative.ofAdd 1, 1)).1 = !![l, 0; 0, l⁻¹])
    (h2 : (ρ (1, Multiplicative.ofAdd 1)).1 = !![m, 0; 0, m⁻¹]) :
    (traceCoordinateMatrix
        ![((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ),
          (1, Multiplicative.ofAdd 1)]).map (fun f => f (characterMapB ρ)) =
      !![(l - l⁻¹) ^ 2, (l - l⁻¹) * (m - m⁻¹); (l - l⁻¹) * (m - m⁻¹), (m - m⁻¹) ^ 2] := by
  ext i j
  rw [Matrix.map_apply, apply_characterMap]
  fin_cases i <;> fin_cases j <;>
    simp [h1, h2, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two] <;> ring

/-! ### The determinant for two elements -/

/-- For two elements `g`, `h` the determinant of the matrix is `-4` times the trace function of
the commutator of `g` and `h` minus `2`. -/
theorem det_fin_two (g h : G) :
    (traceCoordinateMatrix ![g, h]).det = -4 * (traceFunction (g * h * g⁻¹ * h⁻¹) - 2) := by
  rw [Matrix.det_fin_two, apply_eq, apply_eq, apply_eq, apply_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [traceFunction_mul_self, traceFunction_mul_self, traceFunction_mul_comm h g]
  funext χ
  obtain ⟨ρ, rfl⟩ := characterMap_surjective χ
  have hF := trace_commutator_eq (ρ g) (ρ h)
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at hF
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, Pi.ofNat_apply,
    traceFunction_apply_characterMap]
  rw [hF]
  ring

/-- For two commuting elements the determinant of the matrix is zero. -/
theorem det_fin_two_of_commute {g h : G} (hc : Commute g h) :
    (traceCoordinateMatrix ![g, h]).det = 0 := by
  rw [det_fin_two, hc.eq, mul_inv_cancel_right, mul_inv_cancel, traceFunction_one]
  ring

/-! ### The free group on two generators -/

/-- The source's case, in rank two: for the free generators `a`, `b` of the free group on two
generators and complex numbers `x`, `y`, `z` there is a character at which the matrix is
`[x² - 4, 2 z - x y; 2 z - x y, y² - 4]`; there `x`, `y`, `z` are the values of the trace
functions of `a`, `b` and `a b`. -/
theorem exists_map_freeGroup_two_eq (x y z : ℂ) :
    ∃ χ : characterSet (FreeGroup (Fin 2)),
      traceFunction (FreeGroup.of 0) χ = x ∧ traceFunction (FreeGroup.of 1) χ = y ∧
      traceFunction (FreeGroup.of 0 * FreeGroup.of 1) χ = z ∧
      (traceCoordinateMatrix (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))).map (fun f => f χ) =
        !![x ^ 2 - 4, 2 * z - x * y; 2 * z - x * y, y ^ 2 - 4] := by
  obtain ⟨ρ, hx, hy, hz⟩ := exists_character_freeGroup_two_eq x y z
  refine ⟨characterMapB ρ, hx, hy, hz, ?_⟩
  ext i j
  rw [Matrix.map_apply, apply_eq]
  have hz' : character ρ (FreeGroup.of 1 * FreeGroup.of 0) = z := by
    rw [character_mul_comm]
    exact hz
  have hxx : character ρ (FreeGroup.of 0 * FreeGroup.of 0) = x ^ 2 - 2 := by
    have := congrFun (traceFunction_mul_self (FreeGroup.of (0 : Fin 2))) (characterMapB ρ)
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.ofNat_apply, traceFunction_apply_characterMap] at this
    rw [← hx]
    exact this
  have hyy : character ρ (FreeGroup.of 1 * FreeGroup.of 1) = y ^ 2 - 2 := by
    have := congrFun (traceFunction_mul_self (FreeGroup.of (1 : Fin 2))) (characterMapB ρ)
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.ofNat_apply, traceFunction_apply_characterMap] at this
    rw [← hy]
    exact this
  fin_cases i <;> fin_cases j <;>
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply, traceFunction_apply_characterMap,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
    first
    | (have e : Matrix.trace (ρ (FreeGroup.of 0 * FreeGroup.of 0)).1 = x ^ 2 - 2 := hxx
       have e0 : Matrix.trace (ρ (FreeGroup.of 0)).1 = x := hx
       rw [e, e0]; ring)
    | (have e : Matrix.trace (ρ (FreeGroup.of 0 * FreeGroup.of 1)).1 = z := hz
       have e0 : Matrix.trace (ρ (FreeGroup.of 0)).1 = x := hx
       have e1 : Matrix.trace (ρ (FreeGroup.of 1)).1 = y := hy
       rw [e, e0, e1])
    | (have e : Matrix.trace (ρ (FreeGroup.of 1 * FreeGroup.of 0)).1 = z := hz'
       have e0 : Matrix.trace (ρ (FreeGroup.of 0)).1 = x := hx
       have e1 : Matrix.trace (ρ (FreeGroup.of 1)).1 = y := hy
       rw [e, e0, e1]; ring)
    | (have e : Matrix.trace (ρ (FreeGroup.of 1 * FreeGroup.of 1)).1 = y ^ 2 - 2 := hyy
       have e1 : Matrix.trace (ρ (FreeGroup.of 1)).1 = y := hy
       rw [e, e1]; ring)

/-- For the free generators of the free group on two generators the determinant of the matrix
is not the zero function: it takes the value `16` at a character with `x = y = z = 0`. -/
theorem det_freeGroup_two_ne_zero :
    (traceCoordinateMatrix (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))).det ≠ 0 := by
  obtain ⟨χ, -, -, -, h⟩ := exists_map_freeGroup_two_eq 0 0 0
  intro h0
  have h1 : ((traceCoordinateMatrix (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))).map
      (fun f => f χ)).det = 0 := by
    have := congrFun h0 χ
    rw [Matrix.det_fin_two] at this
    rw [Matrix.det_fin_two]
    simpa using this
  rw [h, Matrix.det_fin_two_of] at h1
  norm_num at h1

end CharacterVariety.TraceCoordinateMatrixSanity

import Canon.CharacterVariety.LowTraceCoordinateSet
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relations among the traces of two-by-two matrices

The identities behind the equations of González-Acuña and Montesinos for the character variety
of a free group.

* `CharacterVariety.fricke_relation`: the relation of Fricke among the traces of three
  matrices, of their products in pairs and of their triple product, in the form that holds for
  all two-by-two matrices; for matrices of determinant one it is the cubic relation.
* `CharacterVariety.det_submatrix_mul_eq_zero`: a square submatrix of size four of a product
  of a matrix with three columns and a matrix with three rows is singular.  It applies to the
  matrix `(2 tr (A_i A_j) - tr A_i tr A_j)`, which is the Gram matrix of the trace-free parts
  of the `A_i`, see `CharacterVariety.two_mul_trace_mul_sub`.
* `CharacterVariety.tripleProduct_mul_eq_det`: the product formula for
  `tr (A B C) - tr (A C B)` and the corresponding expression in three other matrices.
* `CharacterVariety.traceCoordinate_characterMap`: the value of a trace coordinate at the
  character of a representation, and its special cases for the sorted lists of one, two and
  three indices.
-/

namespace CharacterVariety

open Matrix

/-! ### Identities for two-by-two matrices -/

/-- The relation of Fricke for three two-by-two matrices, homogeneous in each of them. -/
theorem fricke_relation (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    A.trace ^ 2 * B.det * C.det + B.trace ^ 2 * A.det * C.det + C.trace ^ 2 * A.det * B.det
      + (A * B).trace ^ 2 * C.det + (A * C).trace ^ 2 * B.det + (B * C).trace ^ 2 * A.det
      + (A * B * C).trace ^ 2 + (A * B).trace * (A * C).trace * (B * C).trace
      + (A * B * C).trace * A.trace * B.trace * C.trace
      - (A * B * C).trace * A.trace * (B * C).trace - (A * B * C).trace * B.trace * (A * C).trace
      - (A * B * C).trace * C.trace * (A * B).trace
      - A.trace * B.trace * (A * B).trace * C.det - A.trace * C.trace * (A * C).trace * B.det
      - B.trace * C.trace * (B * C).trace * A.det - 4 * A.det * B.det * C.det = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The trace of a square: `tr (A * A) = (tr A) ^ 2 - 2 det A`. -/
theorem trace_mul_self_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The number `2 tr (A B) - tr A tr B` is a bilinear form in the coordinates
`(A 0 0 - A 1 1, A 0 1, A 1 0)` of the trace-free parts of `A` and of `B`. -/
theorem two_mul_trace_mul_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * (A * B).trace - A.trace * B.trace =
      (A 0 0 - A 1 1) * (B 0 0 - B 1 1) + 2 * A 0 1 * B 1 0 + 2 * A 1 0 * B 0 1 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The value of the same bilinear form on the diagonal is `(tr A) ^ 2 - 4 det A`. -/
theorem trace_sq_sub_four_mul_det (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.trace ^ 2 - 4 * A.det =
      (A 0 0 - A 1 1) * (A 0 0 - A 1 1) + 2 * A 0 1 * A 1 0 + 2 * A 1 0 * A 0 1 := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- The determinant of a matrix of size four, expanded along the first row. -/
theorem det_fin_four_of {R : Type*} [CommRing R]
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : R) :
    !![a₁, a₂, a₃, a₄; b₁, b₂, b₃, b₄; c₁, c₂, c₃, c₄; d₁, d₂, d₃, d₄].det =
      a₁ * (b₂ * (c₃ * d₄ - c₄ * d₃) - b₃ * (c₂ * d₄ - c₄ * d₂) + b₄ * (c₂ * d₃ - c₃ * d₂))
        - a₂ * (b₁ * (c₃ * d₄ - c₄ * d₃) - b₃ * (c₁ * d₄ - c₄ * d₁) + b₄ * (c₁ * d₃ - c₃ * d₁))
        + a₃ * (b₁ * (c₂ * d₄ - c₄ * d₂) - b₂ * (c₁ * d₄ - c₄ * d₁) + b₄ * (c₁ * d₂ - c₂ * d₁))
        - a₄ * (b₁ * (c₂ * d₃ - c₃ * d₂) - b₂ * (c₁ * d₃ - c₃ * d₁) +
          b₃ * (c₁ * d₂ - c₂ * d₁)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  simp
  ring

/-- A ring homomorphism maps the determinant of a matrix of size four to the determinant of the
matrix of the images of the entries. -/
theorem map_det_fin_four {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : R) :
    f !![a₁, a₂, a₃, a₄; b₁, b₂, b₃, b₄; c₁, c₂, c₃, c₄; d₁, d₂, d₃, d₄].det =
      !![f a₁, f a₂, f a₃, f a₄; f b₁, f b₂, f b₃, f b₄; f c₁, f c₂, f c₃, f c₄;
        f d₁, f d₂, f d₃, f d₄].det := by
  simp only [det_fin_four_of, map_sub, map_add, map_mul]

/-- A ring homomorphism maps a minor of size four to the determinant of the matrix of the images
of its entries. -/
theorem map_det_submatrix_fin_four {R S F m : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (N : Matrix m m R) (r c : Fin 4 → m) :
    f (N.submatrix r c).det =
      !![f (N (r 0) (c 0)), f (N (r 0) (c 1)), f (N (r 0) (c 2)), f (N (r 0) (c 3));
         f (N (r 1) (c 0)), f (N (r 1) (c 1)), f (N (r 1) (c 2)), f (N (r 1) (c 3));
         f (N (r 2) (c 0)), f (N (r 2) (c 1)), f (N (r 2) (c 2)), f (N (r 2) (c 3));
         f (N (r 3) (c 0)), f (N (r 3) (c 1)), f (N (r 3) (c 2)), f (N (r 3) (c 3))].det := by
  have h : N.submatrix r c =
      !![N (r 0) (c 0), N (r 0) (c 1), N (r 0) (c 2), N (r 0) (c 3);
         N (r 1) (c 0), N (r 1) (c 1), N (r 1) (c 2), N (r 1) (c 3);
         N (r 2) (c 0), N (r 2) (c 1), N (r 2) (c 2), N (r 2) (c 3);
         N (r 3) (c 0), N (r 3) (c 1), N (r 3) (c 2), N (r 3) (c 3)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, map_det_fin_four]

/-- The product formula for the alternating parts of two triple products of two-by-two matrices:
with `tr (A C B) = tr A tr (B C) + tr B tr (A C) + tr C tr (A B) - tr A tr B tr C - tr (A B C)`,
the product of `tr (A B C) - tr (A C B)` and of the same expression in `I`, `J`, `K` is the
determinant of the matrix of traces of the products of one of `A`, `B`, `C` and one of `I`, `J`,
`K`, bordered by the traces of the six matrices and by `2`. -/
theorem tripleProduct_mul_eq_det (A B C I J K : Matrix (Fin 2) (Fin 2) ℂ) :
    ((A * B * C).trace - (A.trace * (B * C).trace + B.trace * (A * C).trace +
        C.trace * (A * B).trace - A.trace * B.trace * C.trace - (A * B * C).trace)) *
      (2 * (I * J * K).trace + I.trace * J.trace * K.trace - I.trace * (J * K).trace -
        J.trace * (I * K).trace - K.trace * (I * J).trace) =
    !![A.trace, (A * I).trace, (A * J).trace, (A * K).trace;
       B.trace, (B * I).trace, (B * J).trace, (B * K).trace;
       C.trace, (C * I).trace, (C * J).trace, (C * K).trace;
       2, I.trace, J.trace, K.trace].det := by
  simp only [det_fin_four_of, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- A square submatrix of size four of the product of a matrix with three columns and a matrix
with three rows has determinant zero. -/
theorem det_submatrix_mul_eq_zero {n : ℕ} (U : Matrix (Fin n) (Fin 3) ℂ)
    (V : Matrix (Fin 3) (Fin n) ℂ) (r c : Fin 4 → Fin n) : ((U * V).submatrix r c).det = 0 := by
  have h : (U * V).submatrix r c = U.submatrix r id * V.submatrix id c := by
    ext x y
    simp [Matrix.mul_apply]
  rw [h]
  by_contra hdet
  have hu : IsUnit (U.submatrix r id * V.submatrix id c) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have h1 := Matrix.rank_of_isUnit _ hu
  have h2 := (Matrix.rank_mul_le_left (U.submatrix r id) (V.submatrix id c)).trans
    (Matrix.rank_le_width _)
  rw [h1, Fintype.card_fin] at h2
  omega

/-! ### Trace coordinates at the character of a representation -/

section TraceCoordinate

variable {G ι : Type*} [Group G]

/-- The value of a trace coordinate at the character of a representation `ρ` is the trace of the
product of the matrices `ρ (a i)`. -/
theorem traceCoordinate_characterMap (a : ι → G) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ)
    (l : List ι) :
    traceCoordinate a l (characterMapB ρ) =
      ((l.map fun i =>
        ((ρ (a i) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).prod).trace := by
  have key : ((ρ (l.map a).prod : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (l.map fun i =>
        ((ρ (a i) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, SpecialLinearGroup.coe_mul, ih, List.map_cons,
        List.prod_cons]
  rw [← key]
  rfl

/-- Every trace coordinate takes the value `2` at the character of the trivial
representation. -/
theorem traceCoordinate_characterMap_one (a : ι → G) (l : List ι) :
    traceCoordinate a l (characterMapB 1) = 2 := by
  rw [traceCoordinate_characterMap]
  have h : (l.map fun i => (((1 : G →* SpecialLinearGroup (Fin 2) ℂ) (a i) :
      SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) = l.map fun _ => 1 := by
    simp
  rw [h]
  simp

variable [LinearOrder ι]

/-- The increasing list of the elements of a pair. -/
theorem sort_pair_of_lt {i j : ι} (h : i < j) : ({i, j} : Finset ι).sort = [i, j] := by
  rw [Finset.sort_insert _ (by simpa using h.le) (by simpa using h.ne), Finset.sort_singleton]

/-- The increasing list of the elements of a triple. -/
theorem sort_triple_of_lt {i j k : ι} (hij : i < j) (hjk : j < k) :
    ({i, j, k} : Finset ι).sort = [i, j, k] := by
  rw [Finset.sort_insert _ (by simpa using ⟨hij.le, (hij.trans hjk).le⟩)
    (by simpa using ⟨hij.ne, (hij.trans hjk).ne⟩), sort_pair_of_lt hjk]

variable (a : ι → G) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ)

/-- The trace coordinate of a single index at the character of `ρ`. -/
theorem traceCoordinate_sort_singleton (i : ι) :
    traceCoordinate a ({i} : Finset ι).sort (characterMapB ρ) =
      ((ρ (a i) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [traceCoordinate_characterMap, Finset.sort_singleton, List.map_singleton, List.prod_singleton]

/-- The trace coordinate of two distinct indices at the character of `ρ`: the trace of the
product of the two matrices, in either order. -/
theorem traceCoordinate_sort_pair {i j : ι} (h : i ≠ j) :
    traceCoordinate a ({i, j} : Finset ι).sort (characterMapB ρ) =
      (((ρ (a i) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((ρ (a j) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [traceCoordinate_characterMap, sort_pair_of_lt h]
    simp
  · rw [Finset.pair_comm, traceCoordinate_characterMap, sort_pair_of_lt h, Matrix.trace_mul_comm]
    simp

/-- The trace coordinate of three increasing indices at the character of `ρ`. -/
theorem traceCoordinate_sort_triple_of_lt {i j k : ι} (hij : i < j) (hjk : j < k) :
    traceCoordinate a ({i, j, k} : Finset ι).sort (characterMapB ρ) =
      (((ρ (a i) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((ρ (a j) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((ρ (a k) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
  rw [traceCoordinate_characterMap, sort_triple_of_lt hij hjk]
  simp [mul_assoc]

end TraceCoordinate

end CharacterVariety

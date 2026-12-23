import Canon.Knot.Determinant
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Burau.ColouringGroupCard
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.EmptyLinkDeterminant
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixSymmetry
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the determinant of a link

The determinant of a link is read off a Seifert matrix `A` as `|det (A + Aᵀ)|`.  The tests compute
this number on the usual Seifert matrices of small knots and links and prove that it behaves as
the determinant of the literature:

* it does not change under the moves that relate the Seifert matrices of one link: a change of
  basis `A ↦ P A Pᵀ` with `det P = ± 1`, and the enlargement of `A` by a handle;
* it does not change when `A` is transposed or negated, the effect on Seifert matrices of
  reversing the link and of taking its mirror image;
* it is multiplicative on block sums;
* it is the absolute value at `t = -1` of the polynomial `det (A - t Aᵀ)`, and the absolute value
  of `det (s A - s⁻¹ Aᵀ)` at a square root `s` of `-1`;
* it is odd when `det (A - Aᵀ) = ± 1`, as for the Seifert matrices of knots.

The last tests pass from a Seifert matrix of a link to a determinant of the link: the standard
unknot has determinant `1`, through the flat disc, and this disc gives no other number, nor does
the Seifert matrix of size two that the unknot gets from a torus with one hole; two concentric
circles run in opposite directions have determinant `0`, through the flat annulus; the Hopf link
of the two boundary circles of a band with one full twist has determinant `2`.  The determinants
of a link are those of every link isotopic to it, so these values hold for all the links isotopic
to the three examples, and the determinants of a link are those of its reverse and those of its
mirror image.  On one Seifert surface the determinant does not depend on the basis of the first
homology nor on the normal field: a number is a determinant of a link exactly when some Seifert
surface of the link gives it through all its Seifert matrices.

For knots the choice of the Seifert surface does not matter either: isotopic knots have the same
determinant, a knot has exactly one, given by any one of its Seifert matrices, and it is odd.  A
knot isotopic to the standard unknot has the determinant `1` and no other, and the two trefoil
knots have the determinant `3` and no other, so neither of them is isotopic to the unknot.

The same holds for links with any positive number of components.  A link is isotopic to a closed
braid, and every Seifert matrix of the link, from any Seifert surface, gives the absolute value of
the Alexander determinant of the Burau matrix of the braid at `t = -1`.  So isotopic links have
the same determinant and a link has exactly one, given by any one of its Seifert matrices: the
links isotopic to the two concentric circles have the determinant `0` and no other, those
isotopic to the Hopf link the determinant `2` and no other, and the two links are not isotopic.
The determinant is the order of the first homology of a double covering of the 3-sphere branched
along the link, the value `0` standing for an infinite group.  Every link with at least one
component has a Seifert matrix, and the two example links themselves and the mirror image of the
Hopf link have the determinants `0`, `2` and `2` and no others.

The link without components has the determinant `1` and no other.  Its Seifert surfaces are the
closed connected surfaces of `ℝ³`: the round sphere gives the empty matrix, and every Seifert
matrix `A` of a closed surface, of even size, has `det (A + Aᵀ) = ± 1`.  So every link, with any
number of components, has exactly one determinant, and isotopic links have the same one.
-/

namespace Knot

namespace DeterminantSanity

open scoped Manifold

open Matrix IsDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Values on Seifert matrices -/

/-- The empty matrix, the Seifert matrix of a disc bounded by an unknot: determinant `1`. -/
theorem seifertMatrixDeterminant_empty :
    seifertMatrixDeterminant (0 : Matrix (Fin 0) (Fin 0) ℤ) = 1 := by
  simp [seifertMatrixDeterminant]

/-- The Seifert matrix `[[-1, 1], [0, -1]]` of a trefoil: determinant `3`. -/
theorem seifertMatrixDeterminant_trefoil :
    seifertMatrixDeterminant (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) = 3 := by
  simp [seifertMatrixDeterminant, Matrix.det_fin_two]

/-- The Seifert matrix `[[1, -1], [0, -1]]` of the figure-eight knot: determinant `5`. -/
theorem seifertMatrixDeterminant_figureEight :
    seifertMatrixDeterminant (!![1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) = 5 := by
  simp [seifertMatrixDeterminant, Matrix.det_fin_two]

/-- The Seifert matrix `[[1, 1], [0, -2]]` of the knot `6₁`: determinant `9`. -/
theorem seifertMatrixDeterminant_stevedore :
    seifertMatrixDeterminant (!![1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℤ) = 9 := by
  simp [seifertMatrixDeterminant, Matrix.det_fin_two]

/-- The Seifert matrix `[[-1]]` of a Hopf link, from an annulus with one full twist:
determinant `2`. -/
theorem seifertMatrixDeterminant_hopfLink :
    seifertMatrixDeterminant (!![-1] : Matrix (Fin 1) (Fin 1) ℤ) = 2 := by
  simp [seifertMatrixDeterminant]

/-- The Seifert matrix `[[0]]` of an unlink of two components, from an untwisted annulus:
determinant `0`. -/
theorem seifertMatrixDeterminant_unlink :
    seifertMatrixDeterminant (!![0] : Matrix (Fin 1) (Fin 1) ℤ) = 0 := by
  simp [seifertMatrixDeterminant]

/-- A Seifert matrix of the torus link `T(2,4)` with parallel strands: determinant `4`. -/
theorem seifertMatrixDeterminant_torusLinkTwoFour :
    seifertMatrixDeterminant (!![-1, 1, 0; 0, -1, 1; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℤ) = 4 := by
  simp [seifertMatrixDeterminant, Matrix.det_fin_three]

/-- The Seifert matrix `[[-2]]` of the torus link `T(2,4)` with one component reversed, from an
annulus with two full twists: the determinant is `4` again, it does not depend on the orientation
of the link. -/
theorem seifertMatrixDeterminant_torusLinkTwoFour_reversed :
    seifertMatrixDeterminant (!![-2] : Matrix (Fin 1) (Fin 1) ℤ) = 4 := by
  simp [seifertMatrixDeterminant]

/-! ### The number of a matrix -/

/-- The number of `A`, as an integer, is the absolute value of `det (A + Aᵀ)`. -/
theorem seifertMatrixDeterminant_cast (A : Matrix ι ι ℤ) :
    ((seifertMatrixDeterminant A : ℕ) : ℤ) = |(A + Aᵀ).det| := by
  simp [seifertMatrixDeterminant]

/-- The number of `A` vanishes exactly when `A + Aᵀ` is singular. -/
theorem seifertMatrixDeterminant_eq_zero_iff (A : Matrix ι ι ℤ) :
    seifertMatrixDeterminant A = 0 ↔ (A + Aᵀ).det = 0 :=
  Int.natAbs_eq_zero

/-- The number of `A` is the absolute value at `t = -1` of the polynomial `det (A - t Aᵀ)`, the
Alexander polynomial attached to the Seifert matrix `A`. -/
theorem seifertMatrixDeterminant_eq_natAbs_eval (A : Matrix ι ι ℤ) :
    seifertMatrixDeterminant A =
      (Polynomial.eval (-1)
        (A.map Polynomial.C - (Polynomial.X : Polynomial ℤ) • Aᵀ.map Polynomial.C).det).natAbs := by
  have h : Polynomial.eval (-1)
      (A.map Polynomial.C - (Polynomial.X : Polynomial ℤ) • Aᵀ.map Polynomial.C).det
      = (A + Aᵀ).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  rw [h]
  rfl

/-- The number of `A` is the absolute value of `det (s A - s⁻¹ Aᵀ)` at either complex square root
`s` of `-1`: the value at `t = -1` of the Alexander polynomial in its symmetric normalisation,
where `s` stands for `t ^ (1 / 2)`. -/
theorem norm_eval₂_det_seifert (A : Matrix ι ι ℤ) (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • A.map LaurentPolynomial.C
          - (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • Aᵀ.map LaurentPolynomial.C).det‖
      = seifertMatrixDeterminant A := by
  have hinv : ((x⁻¹ : ℂˣ) : ℂ) = -(x : ℂ) := by
    have h1 : (x : ℂ) * (-(x : ℂ)) = 1 := by rw [mul_neg, ← sq, hx, neg_neg]
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right h1
  have hnorm : ‖(x : ℂ)‖ = 1 := by
    have h2 : ‖(x : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, hx, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have hmat : (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x).mapMatrix
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • A.map LaurentPolynomial.C
        - (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • Aᵀ.map LaurentPolynomial.C)
      = (x : ℂ) • (A + Aᵀ).map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, map_sub, map_mul,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, zpow_one]
    rw [_root_.zpow_neg_one, hinv]
    simp only [eq_intCast, Int.cast_add]
    ring
  rw [RingHom.map_det, hmat, Matrix.det_smul, norm_mul, norm_pow, hnorm, one_pow, one_mul]
  have hdet : ((A + Aᵀ).map (Int.cast : ℤ → ℂ)).det = (((A + Aᵀ).det : ℤ) : ℂ) := by
    have e := RingHom.map_det (Int.castRingHom ℂ) (A + Aᵀ)
    simp only [eq_intCast] at e
    rw [e]
    rfl
  rw [hdet, Complex.norm_intCast, seifertMatrixDeterminant, Nat.cast_natAbs, Int.cast_abs]

/-! ### Invariance under the moves between Seifert matrices of one link -/

/-- Transposing a Seifert matrix, the effect of reversing the link, does not change the
number. -/
theorem seifertMatrixDeterminant_transpose (A : Matrix ι ι ℤ) :
    seifertMatrixDeterminant Aᵀ = seifertMatrixDeterminant A := by
  simp only [seifertMatrixDeterminant, transpose_transpose]
  rw [add_comm]

/-- Negating a Seifert matrix, the effect of taking the mirror image of the link, does not change
the number. -/
theorem seifertMatrixDeterminant_neg (A : Matrix ι ι ℤ) :
    seifertMatrixDeterminant (-A) = seifertMatrixDeterminant A := by
  simp only [seifertMatrixDeterminant, transpose_neg]
  rw [← neg_add, det_neg, Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- A change of basis of the first homology of the surface, `A ↦ P A Pᵀ` with `det P = ± 1`, does
not change the number. -/
theorem seifertMatrixDeterminant_congr (A P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    seifertMatrixDeterminant (P * A * Pᵀ) = seifertMatrixDeterminant A := by
  have h : P * A * Pᵀ + (P * A * Pᵀ)ᵀ = P * (A + Aᵀ) * Pᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  simp only [seifertMatrixDeterminant]
  rw [h, det_mul, det_mul, det_transpose, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_of_isUnit hP]
  simp

/-- Relabelling the basis does not change the number. -/
theorem seifertMatrixDeterminant_reindex (A : Matrix ι ι ℤ) (e : ι ≃ κ) :
    seifertMatrixDeterminant (A.reindex e e) = seifertMatrixDeterminant A := by
  have h : A.reindex e e + (A.reindex e e)ᵀ = (A + Aᵀ).reindex e e := by
    ext i j
    simp
  simp only [seifertMatrixDeterminant]
  rw [h, det_reindex_self]

/-- The enlargement of a Seifert matrix `A` with blocks `A`, a column `ξ` followed by a zero
column, zero, and `[[0, 1], [0, 0]]`, which is a Seifert matrix of the same link on a surface
with one more handle, has the same number.  Together with `seifertMatrixDeterminant_congr` and
`seifertMatrixDeterminant_transpose` this covers the moves that generate the equivalence between
the Seifert matrices of isotopic links. -/
theorem seifertMatrixDeterminant_enlargement (A : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    seifertMatrixDeterminant (fromBlocks A (Matrix.of fun i => ![ξ i, 0]) 0 !![0, 1; 0, 0]) =
      seifertMatrixDeterminant A := by
  have hJ : (!![0, 1; 0, 0] + !![0, 1; 0, 0]ᵀ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  let _ : Invertible (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) :=
    ⟨!![0, 1; 1, 0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hB : (Matrix.of fun i => ![ξ i, 0]) * ⅟(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      * (Matrix.of fun i => ![ξ i, 0])ᵀ = 0 := by
    show (Matrix.of fun i => ![ξ i, 0]) * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      * (Matrix.of fun i => ![ξ i, 0])ᵀ = 0
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [seifertMatrixDeterminant, fromBlocks_transpose, fromBlocks_add, transpose_zero,
    zero_add, add_zero, hJ]
  rw [det_fromBlocks₂₂, hB, sub_zero, Int.natAbs_mul]
  simp [Matrix.det_fin_two]

/-- The number is multiplicative on block sums, the Seifert matrices of connected sums. -/
theorem seifertMatrixDeterminant_fromBlocks (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    seifertMatrixDeterminant (fromBlocks A 0 0 B) =
      seifertMatrixDeterminant A * seifertMatrixDeterminant B := by
  simp only [seifertMatrixDeterminant, fromBlocks_transpose, transpose_zero, fromBlocks_add,
    add_zero]
  rw [det_fromBlocks_zero₂₁, Int.natAbs_mul]

/-- When `det (A - Aᵀ) = ± 1`, as for a Seifert matrix of a knot, where `A - Aᵀ` is the matrix of
the intersection form of the surface, the number of `A` is odd. -/
theorem odd_seifertMatrixDeterminant (A : Matrix ι ι ℤ) (h : IsUnit (A - Aᵀ).det) :
    Odd (seifertMatrixDeterminant A) := by
  have key : ((A + Aᵀ).det : ZMod 2) = ((A - Aᵀ).det : ZMod 2) := by
    have e := RingHom.map_det (Int.castRingHom (ZMod 2)) (A + Aᵀ)
    have e' := RingHom.map_det (Int.castRingHom (ZMod 2)) (A - Aᵀ)
    simp only [eq_intCast] at e e'
    rw [e, e']
    congr 1
    ext i j
    simp [sub_eq_add_neg, CharTwo.neg_eq]
  have h1 : ((A - Aᵀ).det : ZMod 2) = 1 := by
    rcases Int.isUnit_iff.mp h with h | h
    · rw [h]; simp
    · rw [h]; decide
  rw [seifertMatrixDeterminant, Int.natAbs_odd, ← ZMod.intCast_eq_one_iff_odd, key, h1]

/-! ### From Seifert matrices to determinants of a link -/

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {d : ℕ}

/-- A Seifert matrix `A` of a link gives the determinant `|det (A + Aᵀ)|` of the link. -/
theorem isDeterminant_natAbs_det {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSeifertMatrix L A) : IsDeterminant L (A + Aᵀ).det.natAbs :=
  ⟨r, A, h, rfl⟩

/-- A determinant of a link is, up to sign, the integer `det (A + Aᵀ)` of some Seifert matrix `A`
of the link. -/
theorem exists_isSeifertMatrix_of_isDeterminant (h : IsDeterminant L d) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ),
      IsSeifertMatrix L A ∧ ((A + Aᵀ).det = d ∨ (A + Aᵀ).det = -d) := by
  obtain ⟨r, A, hA, rfl⟩ := h
  exact ⟨r, A, hA, Int.natAbs_eq _⟩

/-- A link with the empty Seifert matrix, that of a disc, has determinant `1`. -/
theorem isDeterminant_one_of_empty (h : IsSeifertMatrix L (0 : Matrix (Fin 0) (Fin 0) ℤ)) :
    IsDeterminant L 1 :=
  ⟨0, 0, h, seifertMatrixDeterminant_empty⟩

/-- The standard unknot, the unit circle `t ↦ (cos t, sin t, 0)`, has determinant `1`: the flat
disc that it bounds is a Seifert surface with the empty Seifert matrix. -/
theorem isDeterminant_unknot :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧ IsDeterminant L 1 :=
  ⟨unknot, fun _ => rfl, isDeterminant_one_of_empty (isSeifertMatrix_unknot 0)⟩

/-- The flat unit disc of the plane `z = 0` gives the standard unknot no determinant but `1`:
every matrix of the Seifert form of the disc, pushed off along any vector field, is empty. -/
theorem seifertMatrixDeterminant_of_isSeifertMatrixOn_planeDisc
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℤ)
    (h : IsSeifertMatrix.OnSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ν A) :
    seifertMatrixDeterminant A = 1 := by
  have h' : IsSeifertMatrix.OnSurface planeDisc ν A := h
  obtain rfl := (isSeifertMatrixOn_planeDisc_iff ν A).1 h'
  simp [seifertMatrixDeterminant]

/-- **Two Seifert surfaces, one determinant.**  The standard unknot also bounds a torus with one
hole.  This second Seifert surface gives it the Seifert matrix with rows `0, 0` and `-1, 0`, of
size two, in the basis of a longitude and a meridian, and the number of this matrix is again `1`,
the number read off the empty matrix of the disc. -/
theorem isDeterminant_unknot_genus_one :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      IsSeifertMatrix L (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ∧
      seifertMatrixDeterminant (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∧
      IsDeterminant L 1 :=
  ⟨unknot, fun _ => rfl, isSeifertMatrix_unknot_genus_one, by decide,
    2, _, isSeifertMatrix_unknot_genus_one, by decide⟩

/-- The link of two concentric circles of the plane `z = 0` that run in opposite directions,
`t ↦ (2 cos t, 2 sin t, 0)` and `t ↦ (cos t / 2, -sin t / 2, 0)`, a trivial link, has
determinant `0`: the flat annulus between them is a Seifert surface with Seifert matrix `[[0]]`. -/
theorem isDeterminant_annulusLink :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, L 0 t = !₂[2 * Real.cos t, 2 * Real.sin t, 0]) ∧
      (∀ t, L 1 t = !₂[Real.cos t / 2, -(Real.sin t / 2), 0]) ∧ IsDeterminant L 0 :=
  ⟨annulusLink, annulusCurve_zero, annulusCurve_one, 1, 0, isSeifertMatrix_annulusLink,
    by simp [seifertMatrixDeterminant]⟩

/-- The flat annulus of the plane `z = 0` between the circles of radius `1/2` and `2`, pushed off
upwards, gives the link of its boundary circles no determinant but `0`: its Seifert form has the
`1 × 1` zero matrix only. -/
theorem seifertMatrixDeterminant_of_isSeifertMatrixOn_planeAnnulus {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℤ)
    (h : IsSeifertMatrix.OnSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4}
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) A) :
    seifertMatrixDeterminant A = 0 := by
  have h' : IsSeifertMatrix.OnSurface planeAnnulus
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) A := h
  obtain ⟨rfl, hA⟩ := (isSeifertMatrixOn_planeAnnulus_iff A).1 h'
  have h0 : A = 0 := by
    ext i j
    exact hA i j
  subst h0
  simp [seifertMatrixDeterminant]

/-- A link with the Seifert matrix `[[-1]]`, that of an annulus with one full twist, has
determinant `2`. -/
theorem isDeterminant_two_of_hopfBand
    (h : IsSeifertMatrix L (!![-1] : Matrix (Fin 1) (Fin 1) ℤ)) : IsDeterminant L 2 :=
  ⟨1, _, h, seifertMatrixDeterminant_hopfLink⟩

/-- A Hopf link has determinant `2`.  The two curves
`t ↦ ((1 + sin t / 2) cos t, ∓ (1 + sin t / 2) sin t, ± cos t / 2)` are the edges, run in
opposite directions, of a band with one full twist around the unit circle of the plane `z = 0`;
the band is a Seifert surface of their link with Seifert matrix `[[-1]]`. -/
theorem isDeterminant_bandLink :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, L 0 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        -((1 + Real.sin t / 2) * Real.sin t), Real.cos t / 2]) ∧
      (∀ t, L 1 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        (1 + Real.sin t / 2) * Real.sin t, -(Real.cos t / 2)]) ∧ IsDeterminant L 2 :=
  ⟨bandLink, bandCurve_zero, bandCurve_one, isDeterminant_two_of_hopfBand isSeifertMatrix_bandLink⟩

/-- **The determinant is an isotopy invariant.**  The numbers that are determinants of a link in
`ℝ³` are those of every link isotopic to it: the ambient isotopy that extends the isotopy carries
the Seifert surfaces of the first link, with their normal fields and the curves of a basis of
their first homology, to Seifert surfaces of the second with the same Seifert matrices. -/
theorem isDeterminant_iff_of_isotopic {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.IsotopicB K') (d : ℕ) : IsDeterminant K d ↔ IsDeterminant K' d := by
  have key : ∀ {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}, K.IsotopicB K' →
      IsDeterminant K d → IsDeterminant K' d := by
    rintro K K' hK ⟨r, A, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, hd⟩
    exact ⟨r, A, exists_seifertSurface_of_isotopic hK hF hint hedge hν h1 ho hon, hd⟩
  exact ⟨key h, key h.symm⟩

/-- Every knot isotopic to the standard unknot `t ↦ (cos t, sin t, 0)` has determinant `1`. -/
theorem isDeterminant_of_isotopic_unknot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∃ U : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, U 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧ U.IsotopicB K) : IsDeterminant K 1 := by
  obtain ⟨U, hU, hUK⟩ := h
  obtain ⟨U', hU', hd⟩ := isDeterminant_unknot
  have e : U = U' := Link.ext fun i t => by
    rw [Subsingleton.elim i 0, hU, hU']
  exact (isDeterminant_iff_of_isotopic hUK 1).1 (e ▸ hd)

/-- Every link isotopic to the Hopf link of the two edges of the band with one full twist,
`t ↦ ((1 + sin t / 2) cos t, ∓ (1 + sin t / 2) sin t, ± cos t / 2)`, has determinant `2`. -/
theorem isDeterminant_of_isotopic_bandLink (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (h : ∃ H : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, H 0 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        -((1 + Real.sin t / 2) * Real.sin t), Real.cos t / 2]) ∧
      (∀ t, H 1 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        (1 + Real.sin t / 2) * Real.sin t, -(Real.cos t / 2)]) ∧ H.IsotopicB K) :
    IsDeterminant K 2 := by
  obtain ⟨H, h0, h1, hHK⟩ := h
  obtain ⟨H', h0', h1', hd⟩ := isDeterminant_bandLink
  have e : H = H' := Link.ext fun i t => by
    fin_cases i
    · exact (h0 t).trans (h0' t).symm
    · exact (h1 t).trans (h1' t).symm
  exact (isDeterminant_iff_of_isotopic hHK 2).1 (e ▸ hd)

/-- **One surface, one determinant.**  All the matrices of the Seifert form of one oriented
Seifert surface give the same number `|det (A + Aᵀ)|`: the matrices in two bases of the first
homology are congruent by an invertible integer matrix. -/
theorem seifertMatrixDeterminant_eq_of_onSurface {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {r r' : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    {A' : Matrix (Fin r') (Fin r') ℤ} (hA : IsSeifertMatrix.OnSurface F ν A)
    (hA' : IsSeifertMatrix.OnSurface F ν A') :
    seifertMatrixDeterminant A' = seifertMatrixDeterminant A := by
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := IsSeifertMatrix.OnSurface.exists_congruent h hA hA'
  have hr : r = r' := by
    simpa using Matrix.square_of_invertible P Q hPQ hQP
  subst hr
  have hP : IsUnit Pᵀ.det := by
    rw [det_transpose]
    exact Matrix.isUnit_det_of_right_inverse hPQ
  have key := seifertMatrixDeterminant_congr A Pᵀ hP
  rwa [transpose_transpose] at key

/-- **The basis is no choice.**  A number is a determinant of a link with at least one component
exactly when the link has an oriented Seifert surface all of whose Seifert matrices, in all bases
of its first homology and for every positive normal field, give that number. -/
theorem isDeterminant_iff_forall_onSurface (hn : n ≠ 0) :
    IsDeterminant L d ↔ ∃ F : Set (EuclideanSpace ℝ (Fin 3)),
      (∃ (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℕ)
        (A : Matrix (Fin r) (Fin r) ℤ),
        IsSeifertMatrix.IsOrientedSurface L F ν ∧ IsSeifertMatrix.OnSurface F ν A) ∧
      ∀ (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℕ)
        (A : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix.IsOrientedSurface L F ν →
        IsSeifertMatrix.OnSurface F ν A → (A + Aᵀ).det.natAbs = d := by
  constructor
  · rintro ⟨r, A, ⟨F, ν, hF, hA⟩, rfl⟩
    refine ⟨F, ⟨ν, r, A, hF, hA⟩, fun ν' r' A' hF' hA' => ?_⟩
    have hA'' : IsSeifertMatrix.OnSurface F ν A' :=
      (IsSeifertMatrix.onSurface_congr_normal (fun p hp => hF'.normal_eq hn hF hp) A').1 hA'
    exact seifertMatrixDeterminant_eq_of_onSurface hF hA hA''
  · rintro ⟨F, ⟨ν, r, A, hF, hA⟩, hall⟩
    exact ⟨r, A, ⟨F, ν, hF, hA⟩, hall ν r A hF hA⟩

/-- A link with the Seifert matrix `[[0]]`, that of an untwisted annulus, has determinant `0`. -/
theorem isDeterminant_zero_of_annulus
    (h : IsSeifertMatrix L (!![0] : Matrix (Fin 1) (Fin 1) ℤ)) : IsDeterminant L 0 :=
  ⟨1, _, h, seifertMatrixDeterminant_unlink⟩

/-- A link with the Seifert matrix `[[-1, 1], [0, -1]]` has determinant `3`. -/
theorem isDeterminant_three_of_trefoil
    (h : IsSeifertMatrix L (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) : IsDeterminant L 3 :=
  ⟨2, _, h, seifertMatrixDeterminant_trefoil⟩

/-- **The determinant does not see the direction of the link as a whole.**  The numbers that are
determinants of a link in `ℝ³` are those of its reverse, the link with every component run
backwards: a Seifert surface of the link, with the opposite orientation, is a Seifert surface of
the reverse, and its Seifert matrices are the transposes. -/
theorem isDeterminant_reverse_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ) :
    IsDeterminant K.reverse d ↔ IsDeterminant K d := by
  have key : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      IsDeterminant K d → IsDeterminant K.reverse d := by
    rintro K ⟨r, A, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, rfl⟩
    exact ⟨r, Aᵀ, ⟨F, fun p => -ν p, exists_seifertSurface_reverse hF hint hedge hν h1 ho hon⟩,
      seifertMatrixDeterminant_transpose A⟩
  refine ⟨fun h => ?_, key K⟩
  have h' := key _ h
  rwa [Link.reverse_reverse] at h'

/-- **The determinant does not tell a link from its mirror image.**  The numbers that are
determinants of a link in `ℝ³` are those of its image under the reflection
`(x, y, z) ↦ (x, y, -z)`: the reflection carries a Seifert surface of the link to a Seifert
surface of the mirror image, and a Seifert matrix `A` to `-Aᵀ`. -/
theorem isDeterminant_mirror_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ) :
    IsDeterminant K.mirror d ↔ IsDeterminant K d := by
  have key : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      IsDeterminant K d → IsDeterminant K.mirror d := by
    rintro K ⟨r, A, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, rfl⟩
    refine ⟨r, -Aᵀ, ⟨mirrorMap '' F, fun q => -mirrorMap (ν (mirrorMap q)),
      exists_seifertSurface_mirror hF hint hedge hν h1 ho hon⟩, ?_⟩
    rw [seifertMatrixDeterminant_neg, seifertMatrixDeterminant_transpose]
  refine ⟨fun h => ?_, key K⟩
  have hmm : K.mirror.mirror = K := Link.ext fun i t => by
    change mirrorMap (mirrorMap (K i t)) = K i t
    ext k
    fin_cases k <;> simp [mirrorMap_apply]
  have h' := key _ h
  rwa [hmm] at h'

/-- The mirror image `t ↦ ((1 + sin t / 2) cos t, ∓ (1 + sin t / 2) sin t, ∓ cos t / 2)` of the
Hopf link of the two edges of the band with one full twist has determinant `2`, like the link
itself. -/
theorem isDeterminant_mirror_bandLink :
    ∃ H : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, H 0 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        -((1 + Real.sin t / 2) * Real.sin t), -(Real.cos t / 2)]) ∧
      (∀ t, H 1 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
        (1 + Real.sin t / 2) * Real.sin t, Real.cos t / 2]) ∧ IsDeterminant H 2 := by
  obtain ⟨H, h0, h1, hd⟩ := isDeterminant_bandLink
  refine ⟨H.mirror, fun t => ?_, fun t => ?_, (isDeterminant_mirror_iff H 2).2 hd⟩
  · change mirrorMap (H 0 t) = _
    rw [h0, mirrorMap_apply]
    simp
  · change mirrorMap (H 1 t) = _
    rw [h1, mirrorMap_apply]
    simp

/-- If `det (A - Aᵀ) = ± 1` for all Seifert matrices `A` of a link, as for a knot, then every
determinant of the link is odd; in particular `0` and `2` are not determinants of it. -/
theorem odd_of_isDeterminant
    (hL : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L A → IsUnit (A - Aᵀ).det)
    (h : IsDeterminant L d) : Odd d := by
  obtain ⟨r, A, hA, rfl⟩ := h
  exact odd_seifertMatrixDeterminant A (hL r A hA)

/-! ### The determinant of a knot -/

/-- **Isotopic knots have the same determinant.**  For knots of `ℝ³` the number
`|det (A + Aᵀ)|` depends neither on the Seifert surface, nor on the basis of its first homology,
nor on the knot within its isotopy class: the Seifert matrices of isotopic knots have the same
polynomial `det (t^{1/2} A - t^{-1/2} Aᵀ)`, and the number is its absolute value at `t = -1`. -/
theorem isDeterminant_unique_of_isotopic {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') {d d' : ℕ} (hd : IsDeterminant K d) (hd' : IsDeterminant K' d') :
    d = d' := by
  obtain ⟨r, A, hA, rfl⟩ := hd
  obtain ⟨r', A', hA', rfl⟩ := hd'
  have hx : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, Complex.I_sq]
  have h1 := norm_eval₂_det_seifert A _ hx
  rw [IsSeifertMatrix.det_seifert_eq_of_isotopic h hA hA', norm_eval₂_det_seifert A' _ hx] at h1
  exact (Nat.cast_injective (R := ℝ) h1).symm

/-- **A knot has at most one determinant.** -/
theorem isDeterminant_unique_knot {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {d d' : ℕ}
    (hd : IsDeterminant K d) (hd' : IsDeterminant K d') : d = d' :=
  isDeterminant_unique_of_isotopic (Link.IsotopicB.refl K) hd hd'

/-- The determinants of a knot are the number of any one of its Seifert matrices. -/
theorem isDeterminant_iff_of_isSeifertMatrix {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsSeifertMatrix K A) (d : ℕ) :
    IsDeterminant K d ↔ d = seifertMatrixDeterminant A :=
  ⟨fun hd => isDeterminant_unique_knot hd ⟨r, A, hA, rfl⟩, fun hd => ⟨r, A, hA, hd.symm⟩⟩

/-- **The determinant of a knot is odd**: for a Seifert matrix `A` of a knot `det (A - Aᵀ) = 1`.
In particular `0` and `2`, the determinants of the two links above, are not determinants of a
knot. -/
theorem odd_of_isDeterminant_knot {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {d : ℕ}
    (h : IsDeterminant K d) : Odd d :=
  odd_of_isDeterminant (fun _ _ hA => by rw [hA.det_sub_transpose]; exact isUnit_one) h

/-- A knot isotopic to the standard unknot has the determinant `1` and no other. -/
theorem isDeterminant_iff_of_isotopic_unknot {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Link.IsotopicB unknot K) (d : ℕ) : IsDeterminant K d ↔ d = 1 := by
  have h1 : IsDeterminant K 1 :=
    (isDeterminant_iff_of_isotopic h 1).1 (isDeterminant_one_of_empty (isSeifertMatrix_unknot 0))
  exact ⟨fun hd => isDeterminant_unique_knot hd h1, fun hd => hd ▸ h1⟩

/-- A Seifert matrix `A` with `det (t^{1/2} A - t^{-1/2} Aᵀ) = t - 1 + t⁻¹`, written
`T² - 1 + T⁻²` in the variable `T = t^{1/2}`, has the number `3`, the absolute value of the
polynomial at `t = -1`. -/
theorem seifertMatrixDeterminant_eq_three_of_det_seifert (A : Matrix ι ι ℤ)
    (h : ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • A.map LaurentPolynomial.C
        - (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • Aᵀ.map LaurentPolynomial.C).det
      = LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2)) :
    seifertMatrixDeterminant A = 3 := by
  have hx : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, Complex.I_sq]
  have h1 := norm_eval₂_det_seifert A _ hx
  have h2 : LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 Complex.I Complex.I_ne_zero)
      (LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) = -3 := by
    have e2 : ((Units.mk0 Complex.I Complex.I_ne_zero ^ (2 : ℤ) : ℂˣ) : ℂ) = -1 := by
      rw [zpow_ofNat, Units.val_pow_eq_pow_val, hx]
    have e2' : ((Units.mk0 Complex.I Complex.I_ne_zero ^ (-2 : ℤ) : ℂˣ) : ℂ) = -1 := by
      rw [_root_.zpow_neg, Units.val_inv_eq_inv_val, e2, inv_neg_one]
    rw [map_add, map_sub, map_one, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, e2, e2']
    norm_num
  rw [h, h2, norm_neg] at h1
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  rw [h3] at h1
  exact_mod_cast h1.symm

/-- **The trefoil knots have no determinant but `3`.**  Every Seifert matrix of the left or of
the right trefoil knot, from any Seifert surface, gives the number `3`. -/
theorem eq_three_of_isDeterminant_trefoil {d : ℕ} :
    (IsDeterminant leftTrefoil d → d = 3) ∧ (IsDeterminant rightTrefoil d → d = 3) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, A, hA, rfl⟩
    exact seifertMatrixDeterminant_eq_three_of_det_seifert A hA.det_seifert_leftTrefoil
  · rintro ⟨r, A, hA, rfl⟩
    exact seifertMatrixDeterminant_eq_three_of_det_seifert A hA.det_seifert_rightTrefoil

/-- **The determinant tells the trefoil from the unknot.**  No number is a determinant both of a
knot isotopic to the standard unknot and of the left trefoil knot. -/
theorem not_isDeterminant_unknot_and_leftTrefoil {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Link.IsotopicB unknot K) {d : ℕ} (hd : IsDeterminant K d) :
    ¬ IsDeterminant leftTrefoil d := fun h3 => by
  have e1 := (isDeterminant_iff_of_isotopic_unknot h d).1 hd
  have e3 := eq_three_of_isDeterminant_trefoil.1 h3
  omega

/-- **Every knot has exactly one determinant.**  A knot of `ℝ³` bounds a Seifert surface, which
carries a Seifert matrix, and all the Seifert matrices of the knot give the same number. -/
theorem existsUnique_isDeterminant_knot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! d : ℕ, IsDeterminant K d := by
  obtain ⟨r, A, hA⟩ := IsSeifertMatrix.exists_of_knot K
  exact ⟨seifertMatrixDeterminant A, ⟨r, A, hA, rfl⟩,
    fun d hd => isDeterminant_unique_knot hd ⟨r, A, hA, rfl⟩⟩

/-- **The trefoil knots have determinant `3`.** -/
theorem isDeterminant_trefoil :
    IsDeterminant leftTrefoil 3 ∧ IsDeterminant rightTrefoil 3 := by
  obtain ⟨d, hd, -⟩ := existsUnique_isDeterminant_knot leftTrefoil
  obtain ⟨d', hd', -⟩ := existsUnique_isDeterminant_knot rightTrefoil
  exact ⟨eq_three_of_isDeterminant_trefoil.1 hd ▸ hd,
    eq_three_of_isDeterminant_trefoil.2 hd' ▸ hd'⟩

/-- The numbers that are determinants of a trefoil knot: `3` alone. -/
theorem isDeterminant_trefoil_iff (d : ℕ) :
    (IsDeterminant leftTrefoil d ↔ d = 3) ∧ (IsDeterminant rightTrefoil d ↔ d = 3) :=
  ⟨⟨eq_three_of_isDeterminant_trefoil.1, fun h => h ▸ isDeterminant_trefoil.1⟩,
    ⟨eq_three_of_isDeterminant_trefoil.2, fun h => h ▸ isDeterminant_trefoil.2⟩⟩

/-- **The trefoil knots are knotted**: neither is isotopic to the standard unknot, whose
determinant is `1`. -/
theorem not_isotopic_unknot_trefoil :
    ¬ Link.IsotopicB unknot leftTrefoil ∧ ¬ Link.IsotopicB unknot rightTrefoil := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (isDeterminant_iff_of_isotopic_unknot h 3).1 isDeterminant_trefoil.1
    omega
  · have := (isDeterminant_iff_of_isotopic_unknot h 3).1 isDeterminant_trefoil.2
    omega

/-! ### The determinant of a link with any number of components -/

/-- **Alexander's theorem for the Seifert matrices of a link.**  A link `K` of `ℝ³` with at least
one component is isotopic to the closed braid `C` of a non-empty word `w` on `N + 1` strands, and
for every Seifert matrix `A` of `K`, from any Seifert surface and any basis of its first
homology, the number `|det (A + Aᵀ)|` is the absolute value of the Alexander determinant at
`t = -1` of the Burau matrix of the braid of `w`. -/
theorem exists_isClosedBraid_natAbs_det_eq {n : ℕ} (hn : 0 < n)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (N : ℕ) (w : List (Fin (N + 1 - 1) × Bool))
      (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      w ≠ [] ∧ Braid.IsClosedBraid w C ∧ K.IsotopicB C ∧
        ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K A →
          seifertMatrixDeterminant A =
            (Burau.alex (-1 : ℤˣ) 1 (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))).natAbs := by
  obtain ⟨L₁, h01, hbr⟩ := K.exists_isotopic_braided
  obtain ⟨N, β, w₀, L₀, -, hL₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hN : 0 < N := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f ⟨0, hn⟩).elim0
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1 + 1 - 1), i = Fin.last N := ⟨_, rfl⟩
  obtain ⟨L₂, ⟨f, hf⟩, hiso₂⟩ := hL₀.exists_isotopic_stabilised i (by simp [hi]) true
  have hiso : K.IsotopicB L₂ := h01.trans (hiso₀.symm.trans hiso₂)
  refine ⟨N + 1, _, L₂, by simp, ⟨f, hf⟩, hiso, fun r A hA => ?_⟩
  obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hA
  exact hf.natAbs_det_add_transpose_eq_natAbs_alex (by simp)
    (exists_seifertSurface_of_isotopic hiso hF hint hedge hν h1 ho hon)

/-- **Seifert matrices of isotopic links give one number.**  Let `K` and `K'` be isotopic links
of `ℝ³` with at least one component, `A` a Seifert matrix of `K` and `A'` a Seifert matrix of
`K'`, from any Seifert surfaces and any bases of their first homology.  Then
`|det (A + Aᵀ)| = |det (A' + A'ᵀ)|`. -/
theorem natAbs_det_eq_of_isSeifertMatrix_of_isotopic {n : ℕ} (hn : 0 < n)
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K') {r r' : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} {A' : Matrix (Fin r') (Fin r') ℤ}
    (hA : IsSeifertMatrix K A) (hA' : IsSeifertMatrix K' A') :
    (A + Aᵀ).det.natAbs = (A' + A'ᵀ).det.natAbs := by
  obtain ⟨N, w, C, -, -, -, hC⟩ := exists_isClosedBraid_natAbs_det_eq hn K
  obtain ⟨F', ν', ⟨hF', hint', hedge', hν', h1', ho'⟩, hon'⟩ := hA'
  exact (hC r A hA).trans (hC r' A'
    (exists_seifertSurface_of_isotopic h.symm hF' hint' hedge' hν' h1' ho' hon')).symm

/-- **Isotopic links have the same determinant**, whatever the number of their components: the
number `|det (A + Aᵀ)|` depends neither on the Seifert surface, nor on the basis of its first
homology, nor on the link within its isotopy class. -/
theorem isDeterminant_unique_of_isotopic_link {n : ℕ} (hn : 0 < n)
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K') {d d' : ℕ}
    (hd : IsDeterminant K d) (hd' : IsDeterminant K' d') : d = d' := by
  obtain ⟨r, A, hA, rfl⟩ := hd
  obtain ⟨r', A', hA', rfl⟩ := hd'
  exact natAbs_det_eq_of_isSeifertMatrix_of_isotopic hn h hA hA'

/-- **A link has at most one determinant.** -/
theorem isDeterminant_unique_link {n : ℕ} (hn : 0 < n)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {d d' : ℕ}
    (hd : IsDeterminant K d) (hd' : IsDeterminant K d') : d = d' :=
  isDeterminant_unique_of_isotopic_link hn (Link.IsotopicB.refl K) hd hd'

/-- **Every link with at least one component has exactly one determinant.**  A link of `ℝ³` is
isotopic to a closed braid, which bounds a Seifert surface, and all the Seifert matrices of the
link give the same number. -/
theorem existsUnique_isDeterminant_link {n : ℕ} (hn : 0 < n)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ∃! d : ℕ, IsDeterminant K d := by
  obtain ⟨N, w, C, -, hC, hiso, -⟩ := exists_isClosedBraid_natAbs_det_eq hn K
  obtain ⟨r, A, hA⟩ := Braid.IsClosedBraid.exists_isSeifertMatrix_of_word N.succ_pos hC
  have hd : IsDeterminant K (seifertMatrixDeterminant A) :=
    (isDeterminant_iff_of_isotopic hiso _).2 ⟨r, A, hA, rfl⟩
  exact ⟨_, hd, fun d' hd' => isDeterminant_unique_link hn hd' hd⟩

/-- The determinants of a link with at least one component are the number of any one of its
Seifert matrices. -/
theorem isDeterminant_iff_of_isSeifertMatrix_link {n : ℕ} (hn : 0 < n)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix K A) (d : ℕ) : IsDeterminant K d ↔ d = (A + Aᵀ).det.natAbs :=
  ⟨fun hd => isDeterminant_unique_link hn hd ⟨r, A, hA, rfl⟩, fun hd => ⟨r, A, hA, hd.symm⟩⟩

/-- **The trivial link of two components has determinant `0` and no other.**  Every link isotopic
to the link of the two concentric circles `t ↦ (2 cos t, 2 sin t, 0)` and
`t ↦ (cos t / 2, -sin t / 2, 0)` has the determinant `0` alone: no Seifert surface of it, of any
genus, gives another number. -/
theorem isDeterminant_iff_of_isotopic_annulusLink
    {U K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h0 : ∀ t, U 0 t = !₂[2 * Real.cos t, 2 * Real.sin t, 0])
    (h1 : ∀ t, U 1 t = !₂[Real.cos t / 2, -(Real.sin t / 2), 0]) (h : U.IsotopicB K) (d : ℕ) :
    IsDeterminant K d ↔ d = 0 := by
  have e : U = annulusLink := Link.ext fun i t => by
    fin_cases i
    · exact (h0 t).trans (annulusCurve_zero t).symm
    · exact (h1 t).trans (annulusCurve_one t).symm
  subst e
  have hd : IsDeterminant K 0 :=
    (isDeterminant_iff_of_isotopic h 0).1
      ⟨1, 0, isSeifertMatrix_annulusLink, by simp [seifertMatrixDeterminant]⟩
  exact ⟨fun h' => isDeterminant_unique_link two_pos h' hd, fun h' => h' ▸ hd⟩

/-- **The Hopf link has determinant `2` and no other.**  Every link isotopic to the link of the
two edges `t ↦ ((1 + sin t / 2) cos t, ∓ (1 + sin t / 2) sin t, ± cos t / 2)` of the band with
one full twist has the determinant `2` alone. -/
theorem isDeterminant_iff_of_isotopic_bandLink
    {H K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h0 : ∀ t, H 0 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
      -((1 + Real.sin t / 2) * Real.sin t), Real.cos t / 2])
    (h1 : ∀ t, H 1 t = !₂[(1 + Real.sin t / 2) * Real.cos t,
      (1 + Real.sin t / 2) * Real.sin t, -(Real.cos t / 2)]) (h : H.IsotopicB K) (d : ℕ) :
    IsDeterminant K d ↔ d = 2 := by
  have hd : IsDeterminant K 2 := isDeterminant_of_isotopic_bandLink K ⟨H, h0, h1, h⟩
  exact ⟨fun h' => isDeterminant_unique_link two_pos h' hd, fun h' => h' ▸ hd⟩

/-- **The determinant tells the Hopf link from the trivial link.**  The Hopf link of the two edges
of the band with one full twist is not isotopic to the link of two concentric circles run in
opposite directions: the determinants are `2` and `0`. -/
theorem not_isotopic_annulusLink_bandLink : ¬ Link.IsotopicB annulusLink bandLink := fun h => by
  have h2 := (isDeterminant_iff_of_isotopic_annulusLink annulusCurve_zero annulusCurve_one h 2).1
    (isDeterminant_two_of_hopfBand isSeifertMatrix_bandLink)
  omega

/-- **The determinant is the order of the first homology of the double branched cover.**  Let
`K` be a link of `ℝ³` with at least one component, `d` a determinant of `K` and `p : M → S³` a
double covering of the 3-sphere branched along the image of `K`.  If `d ≠ 0` the abelianised
fundamental group of `M` is finite of order `d`; if `d = 0` it is infinite. -/
theorem natCard_abelianization_of_isDoubleBranchedCover {n : ℕ} (hn : 0 < n)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {d : ℕ} (hd : IsDeterminant K d)
    {M : Type*} [TopologicalSpace M] {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Manifold3.IsDoubleBranchedCover p K.toSphere.carrier) (m₀ : M) :
    (d ≠ 0 → Finite (Abelianization (FundamentalGroup M m₀)) ∧
        Nat.card (Abelianization (FundamentalGroup M m₀)) = d) ∧
      (d = 0 → Infinite (Abelianization (FundamentalGroup M m₀))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨N, w, C, hw, hC, hiso, hdet⟩ := exists_isClosedBraid_natAbs_det_eq hn K
  obtain ⟨r, A, hA, rfl⟩ := hd
  rw [hdet r A hA]
  have hsph : K.toSphere.IsotopicB C.toSphere := Knot.Link.isotopic_toSphere_iff.2 hiso
  obtain ⟨Φ, hΦ⟩ := hsph.exists_homeomorph_sphere
  have hΦ' : Knot.stereoInv '' C.carrier = Φ '' K.toSphere.carrier := by
    rw [Knot.Link.image_carrier_eq_of_forall hΦ, Knot.Link.carrier_toSphere]
  have hp' : Manifold3.IsDoubleBranchedCover (Φ ∘ p) (Knot.stereoInv '' C.carrier) := by
    rw [hΦ']
    exact BranchedCover.isDoubleBranchedCover_homeomorph_comp hp Φ
  obtain ⟨-, hE⟩ := hC.nonempty_addEquiv_abelianization_of_isDoubleBranchedCover hw hp'
  obtain ⟨E⟩ := hE m₀
  obtain ⟨h1, h2⟩ :=
    Burau.natCard_quotient_colouringRelations (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))
  have e : Abelianization (FundamentalGroup M m₀) ≃ (Fin (N + 1) → ℤ) ⧸
      Burau.colouringRelations (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w)) :=
    Additive.ofMul.trans E.toEquiv
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hfin, hcard⟩ := h1 (by simpa using h)
    exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hcard⟩
  · have := h2 (by simpa using h)
    exact Infinite.of_injective e.symm e.symm.injective

/-- **Every link has a Seifert matrix.**  A link of `ℝ³` with at least one component is isotopic
to a closed braid, which bounds a connected oriented surface, and a Seifert matrix of the closed
braid is carried back along the isotopy.  So the determinant of such a link is never undefined
for want of a Seifert surface. -/
theorem exists_isSeifertMatrix_link {n : ℕ} (hn : 0 < n)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K A := by
  obtain ⟨N, w, C, -, hC, hiso, -⟩ := exists_isClosedBraid_natAbs_det_eq hn K
  obtain ⟨r, A, F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ :=
    Braid.IsClosedBraid.exists_isSeifertMatrix_of_word N.succ_pos hC
  exact ⟨r, A, exists_seifertSurface_of_isotopic hiso.symm hF hint hedge hν h1 ho hon⟩

/-- The two concentric circles `annulusLink` run in opposite directions have the determinant `0`
and no other: no Seifert surface of this link, of any genus, has a Seifert matrix `A` with
`det (A + Aᵀ) ≠ 0`. -/
theorem isDeterminant_annulusLink_iff (d : ℕ) : IsDeterminant annulusLink d ↔ d = 0 :=
  isDeterminant_iff_of_isotopic_annulusLink annulusCurve_zero annulusCurve_one
    (Link.IsotopicB.refl annulusLink) d

/-- The Hopf link `bandLink` of the two edges of the band with one full twist has the determinant
`2` and no other. -/
theorem isDeterminant_bandLink_iff (d : ℕ) : IsDeterminant bandLink d ↔ d = 2 :=
  isDeterminant_iff_of_isotopic_bandLink bandCurve_zero bandCurve_one
    (Link.IsotopicB.refl bandLink) d

/-- The mirror image of the Hopf link of the band has the determinant `2` and no other, so it is
not isotopic to the two concentric circles either. -/
theorem isDeterminant_mirror_bandLink_iff (d : ℕ) :
    (IsDeterminant bandLink.mirror d ↔ d = 2) ∧ ¬ Link.IsotopicB annulusLink bandLink.mirror := by
  have key : ∀ d, IsDeterminant bandLink.mirror d ↔ d = 2 := fun d => by
    rw [isDeterminant_mirror_iff, isDeterminant_bandLink_iff]
  refine ⟨key d, fun h => ?_⟩
  have h2 := (isDeterminant_iff_of_isotopic_annulusLink annulusCurve_zero annulusCurve_one h 2).1
    ((key 2).2 rfl)
  omega

/-! ### The link without components -/

/-- **The link without components has the determinant `1` and no other.**  Its Seifert surfaces
are the closed connected surfaces of `ℝ³`.  The round sphere is one, with the empty Seifert
matrix, and this gives the number `1`; a closed surface of any genus gives no other number. -/
theorem isDeterminant_empty_iff (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (d : ℕ) :
    IsDeterminant L d ↔ d = 1 :=
  isDeterminant_iff_of_empty L d

/-- Every Seifert matrix `A` of the link without components, from a closed surface of any genus
and any basis of its first homology, has `det (A + Aᵀ) = ± 1`: the number `0` of the two
concentric circles and the number `2` of the Hopf link do not occur. -/
theorem seifertMatrixDeterminant_eq_one_of_empty
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix L A) : seifertMatrixDeterminant A = 1 :=
  hA.natAbs_det_add_transpose_of_empty

/-- A Seifert matrix of the link without components has even size: for a square integer matrix
`A` of odd size the antisymmetric matrix `A - Aᵀ` has determinant `0`, so `det (A + Aᵀ)` is even,
whereas here it is `± 1`.  In particular the matrix `(0)` of the annulus is not a Seifert matrix
of this link. -/
theorem even_of_isSeifertMatrix_empty
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix L A) : Even r := by
  by_contra hr
  have h1 : (A + Aᵀ).det.natAbs = 1 := hA.natAbs_det_add_transpose_of_empty
  have hanti : (A - Aᵀ)ᵀ = -(A - Aᵀ) := by
    rw [transpose_sub, transpose_transpose, neg_sub]
  have h0 : (A - Aᵀ).det = 0 := by
    have h2 : (A - Aᵀ).det = (-1) ^ r * (A - Aᵀ).det := by
      conv_lhs => rw [← det_transpose, hanti, det_neg, Fintype.card_fin]
    rw [(Nat.not_even_iff_odd.1 hr).neg_one_pow] at h2
    omega
  have e : (Int.castRingHom (ZMod 2)).mapMatrix (A + Aᵀ) =
      (Int.castRingHom (ZMod 2)).mapMatrix (A - Aᵀ) := by
    ext i j
    have h2 : ((A j i : ℤ) : ZMod 2) = -((A j i : ℤ) : ZMod 2) := by
      rw [eq_neg_iff_add_eq_zero, ← two_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.sub_apply,
      transpose_apply, Int.coe_castRingHom, Int.cast_add, Int.cast_sub]
    rw [sub_eq_add_neg, ← h2]
  have hmod : ((A + Aᵀ).det : ZMod 2) = ((A - Aᵀ).det : ZMod 2) := by
    have := congrArg Matrix.det e
    rwa [← RingHom.map_det, ← RingHom.map_det, Int.coe_castRingHom] at this
  rw [h0, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  omega

/-- **Every link has exactly one determinant**, whatever the number of its components, the link
without components included. -/
theorem existsUnique_isDeterminant {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃! d : ℕ, IsDeterminant K d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, (isDeterminant_empty_iff K 1).2 rfl, fun d hd => (isDeterminant_empty_iff K d).1 hd⟩
  · exact existsUnique_isDeterminant_link hn K

/-- Isotopic links have the same determinant, whatever the number of their components. -/
theorem isDeterminant_unique_of_isotopic_of_components {n : ℕ}
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K') {d d' : ℕ}
    (hd : IsDeterminant K d) (hd' : IsDeterminant K' d') : d = d' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(isDeterminant_empty_iff K d).1 hd, (isDeterminant_empty_iff K' d').1 hd']
  · exact isDeterminant_unique_of_isotopic_link hn h hd hd'

end DeterminantSanity

end Knot

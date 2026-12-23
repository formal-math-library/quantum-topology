/-
Tests for Levine–Tristram forms.
-/
import Canon.Knot.LevineTristram
import Canon.Knot.SeifertAlexander
import Canon.Knot.Signature.Sanity
import Canon.Knot.SphereSeifertMatrix.Sanity
import Canon.Lemmas.LevineTristram.SEquivalence
import Canon.LinearAlgebra.Matrix.HermitianSignature.Sanity
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for Levine–Tristram forms

* The form is hermitian, transposition conjugates `ω`, it vanishes at `ω = 1`, and for a unit
  `ω ≠ 1` it is nonsingular exactly when `det (V - t Vᵀ)` does not vanish at `ω`.
* At `ω = -1` its signature is that of `V + Vᵀ`, the signature of the link.
* Halving the form, as in Livingston's survey, keeps the signature.
* Values: at `ω = i` the matrix with rows `0, 1` and `0, 0` gives rows `0, 1 - i` and `1 + i, 0`;
  for the right-handed trefoil the signature is `-2` at `-1` and `0` at `(4 + 3i)/5`; the unknot,
  with the Seifert matrix of a torus with one hole, has `0` at every `ω ≠ 1`.
-/

namespace Matrix

open Complex
open scoped ComplexConjugate LaurentPolynomial

variable {n : Type*}

/-- The form is hermitian. -/
theorem isHermitian_levineTristramForm (ω : ℂ) (V : Matrix n n ℤ) :
    (levineTristramForm ω V).IsHermitian := by
  ext i j
  simp [levineTristramForm, add_comm]

/-- Transposing `V` conjugates `ω`. -/
theorem levineTristramForm_transpose (ω : ℂ) (V : Matrix n n ℤ) :
    levineTristramForm ω Vᵀ = levineTristramForm (conj ω) V := by
  ext i j
  simp [levineTristramForm, add_comm]

/-- The form vanishes at `ω = 1`. -/
theorem levineTristramForm_one (V : Matrix n n ℤ) : levineTristramForm 1 V = 0 := by
  ext i j
  simp [levineTristramForm]

/-- At `-1` the form is twice the symmetrised matrix. -/
theorem levineTristramForm_neg_one (V : Matrix n n ℤ) :
    levineTristramForm (-1) V =
      ((2 : ℝ) : ℂ) • ((V + Vᵀ).map (Int.cast : ℤ → ℝ)).map ((↑·) : ℝ → ℂ) := by
  ext i j
  simp [levineTristramForm]
  ring

/-- The form on a nonreal `ω`, entry by entry. -/
theorem levineTristramForm_I :
    levineTristramForm I (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, 1 - I; 1 + I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [levineTristramForm]

variable [Fintype n] [DecidableEq n]

/-- **At `-1` the signature is that of the link**, the signature of `V + Vᵀ`. -/
theorem hermitianSignature_levineTristramForm_neg_one (V : Matrix n n ℤ) :
    (levineTristramForm (-1) V).hermitianSignature =
      Knot.IsSignature.seifertMatrixSignature V := by
  have hB : ((V + Vᵀ).map (Int.cast : ℤ → ℝ)).IsHermitian :=
    Knot.SignatureSanity.isHermitian_map_add_transpose V
  have hC : (((V + Vᵀ).map (Int.cast : ℤ → ℝ)).map ((↑·) : ℝ → ℂ)).IsHermitian :=
    hB.map _ fun x => by simp
  rw [levineTristramForm_neg_one, hermitianSignature_smul_pos hC two_pos,
    hermitianSignature_map_ofReal hB]
  rfl

/-- Halving the form keeps its signature. -/
theorem hermitianSignature_half_levineTristramForm (ω : ℂ) (V : Matrix n n ℤ) :
    (((1 / 2 : ℝ) : ℂ) • levineTristramForm ω V).hermitianSignature =
      (levineTristramForm ω V).hermitianSignature :=
  hermitianSignature_smul_pos (isHermitian_levineTristramForm ω V) (by norm_num)

/-- **Nonsingularity.**  For a unit `ω ≠ 1` the form is nonsingular exactly when
`det (V - t Vᵀ)` does not vanish at `ω`. -/
theorem det_levineTristramForm_ne_zero_iff {ω : Circle} (hω : ω ≠ 1) (V : Matrix n n ℤ) :
    (levineTristramForm (ω : ℂ) V).det ≠ 0 ↔
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) V.seifertAlexander ≠ 0 := by
  have h1 : ‖(ω : ℂ)‖ = 1 := Circle.norm_coe ω
  have h : (ω : ℂ) ≠ 1 := fun e => hω (Circle.ext e)
  refine (det_ltForm_ne_zero_iff h1 h V).trans (Iff.of_eq (congrArg (· ≠ 0) ?_))
  rw [seifertAlexander, RingHom.map_det]
  congr 1
  ext i j
  simp [LaurentPolynomial.eval₂_T, Circle.toUnits_apply, mul_comm]

/-- The right-handed trefoil has the value `-2` at `-1`. -/
theorem hermitianSignature_levineTristramForm_trefoil :
    (levineTristramForm (-1) (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)).hermitianSignature =
      -2 := by
  rw [hermitianSignature_levineTristramForm_neg_one]
  exact Knot.SignatureSanity.seifertMatrixSignature_trefoil

/-- At `(4 + 3i)/5`, on the other side of the root `(1 + i√3)/2` of `t² - t + 1`, the same
matrix has the value `0`: the signature depends on `ω`. -/
theorem hermitianSignature_levineTristramForm_trefoil_near_one :
    (levineTristramForm ((4 + 3 * I) / 5)
      (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)).hermitianSignature = 0 := by
  refine hermitianSignature_two_of_det_neg (isHermitian_levineTristramForm _ _) ?_
  simp [levineTristramForm, det_fin_two, Complex.div_re, Complex.div_im, Complex.normSq]
  norm_num

/-- The Seifert matrix of a torus with one hole spanning the unknot has the value `0` at every
`ω ≠ 1`. -/
theorem hermitianSignature_levineTristramForm_unknot {ω : ℂ} (hω : ω ≠ 1) :
    (levineTristramForm ω (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ)).hermitianSignature = 0 := by
  refine hermitianSignature_two_of_det_neg (isHermitian_levineTristramForm _ _) ?_
  have h : levineTristramForm ω (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, -(1 - conj ω); -(1 - ω), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [levineTristramForm]
  have hsq : (1 - conj ω) * (1 - ω) = (Complex.normSq (1 - ω) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sub, map_one]
  have hd : (!![0, -(1 - conj ω); -(1 - ω), 0] : Matrix (Fin 2) (Fin 2) ℂ).det =
      -(Complex.normSq (1 - ω) : ℂ) := by
    rw [det_fin_two, ← hsq]
    simp
    ring
  rw [h, hd, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
  exact Complex.normSq_pos.2 (sub_ne_zero.2 hω.symm)

end Matrix

namespace Knot

open scoped Manifold

/-- **Values on a knot.**  The unknot has a Seifert matrix of positive size, and at every unit
`ω ≠ 1` it gives a nonsingular form with signature `0`. -/
theorem exists_seifertMatrix_levineTristram_unknot {ω : Circle} (hω : ω ≠ 1) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℤ, IsSphereSeifertMatrix unknot.toSphere V ∧
      (Matrix.levineTristramForm (ω : ℂ) V).det ≠ 0 ∧
      (Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature = 0 := by
  have h : (ω : ℂ) ≠ 1 := fun e => hω (Circle.ext e)
  refine ⟨!![0, 0; -1, 0], isSphereSeifertMatrix_unknot_genus_one.1, ?_,
    Matrix.hermitianSignature_levineTristramForm_unknot h⟩
  have h' : (starRingEnd ℂ) (ω : ℂ) ≠ 1 := fun e => h (by simpa using congrArg (starRingEnd ℂ) e)
  simp [Matrix.levineTristramForm, Matrix.det_fin_two, sub_eq_zero, h, h']

/-- At `-1` every Seifert matrix of the right-handed trefoil gives `-2`. -/
theorem hermitianSignature_levineTristramForm_rightTrefoil {r : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ} (hV : IsSeifertMatrix rightTrefoil V) :
    (Matrix.levineTristramForm (-1) V).hermitianSignature = -2 := by
  rw [Matrix.hermitianSignature_levineTristramForm_neg_one]
  exact (SignatureSanity.isSignature_rightTrefoil_iff.2 rfl).2 r V hV

end Knot

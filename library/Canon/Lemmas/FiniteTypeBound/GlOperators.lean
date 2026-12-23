/-
The action of the general linear Lie algebra on polynomials in the entries of a matrix.
-/
import Canon.Lemmas.FiniteTypeBound.OperatorSymbol
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Derivations given by matrices

A square matrix acts by a derivation on the polynomials in the entries of a generic square
matrix, as the vector field of the multiplication on the left. Commutators of matrices go to
commutators of derivations, and at the identity matrix the derivation of a diagonal coordinate
reads the diagonal entry.

## Main definitions

* `FiniteTypeBound.glDerivation`: the derivation of a matrix.
* `FiniteTypeBound.glEnd`: the same, as a linear map to the operators.
-/

noncomputable section

namespace FiniteTypeBound

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivation of the polynomials in the entries of a generic matrix that a matrix gives. -/
def glDerivation (M : Matrix ι ι ℚ) :
    Derivation ℚ (MvPolynomial (ι × ι) ℚ) (MvPolynomial (ι × ι) ℚ) :=
  mkDerivation ℚ fun p => ∑ k, C (M k p.1) * X (k, p.2)

omit [DecidableEq ι] in
/-- The value of the derivation of a matrix at a coordinate. -/
theorem glDerivation_X (M : Matrix ι ι ℚ) (b c : ι) :
    glDerivation M (X (b, c)) = ∑ k, C (M k b) * X (k, c) :=
  mkDerivation_X _ _ _

/-- The operator of a matrix, linear in the matrix. -/
def glEnd : Matrix ι ι ℚ →ₗ[ℚ] Module.End ℚ (MvPolynomial (ι × ι) ℚ) where
  toFun M := endOfDerivation (glDerivation M)
  map_add' M M' := by
    rw [endOfDerivation, endOfDerivation, endOfDerivation, ← Derivation.coe_add_linearMap]
    congr 1
    refine derivation_ext fun ⟨b, c⟩ => ?_
    simp [glDerivation_X, add_mul, Finset.sum_add_distrib]
  map_smul' r M := by
    rw [endOfDerivation, endOfDerivation, RingHom.id_apply, ← Derivation.coe_smul_linearMap]
    congr 1
    refine derivation_ext fun ⟨b, c⟩ => ?_
    simp [glDerivation_X, Finset.mul_sum, smul_eq_C_mul, mul_assoc]

/-- The derivation of a commutator of matrices is the commutator of the derivations. -/
theorem glDerivation_lie (M M' : Matrix ι ι ℚ) :
    glDerivation (M * M' - M' * M) = ⁅glDerivation M, glDerivation M'⁆ := by
  refine derivation_ext fun ⟨b, c⟩ => ?_
  have h : ∀ A B : Matrix ι ι ℚ,
      glDerivation A (glDerivation B (X (b, c))) = ∑ l, C ((A * B) l b) * X (l, c) := by
    intro A B
    simp only [glDerivation_X, map_sum, Derivation.leibniz, derivation_C, smul_eq_mul, mul_zero,
      add_zero, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Derivation.commutator_apply, h, h, glDerivation_X, ← Finset.sum_sub_distrib]
  simp [sub_mul]

/-- The operator of a commutator of matrices is the commutator of the operators. -/
theorem glEnd_lie (M M' : Matrix ι ι ℚ) : glEnd ⁅M, M'⁆ = ⁅glEnd M, glEnd M'⁆ := by
  show endOfDerivation (glDerivation (M * M' - M' * M)) = _
  rw [glDerivation_lie, endOfDerivation, Derivation.commutator_coe_linear_map]
  rfl

/-- The evaluation of a polynomial in the entries of a matrix at the identity matrix. -/
def evalOne : MvPolynomial (ι × ι) ℚ →+* ℚ :=
  eval fun p => if p.1 = p.2 then 1 else 0

/-- At the identity matrix the derivation of a diagonal coordinate reads the diagonal entry. -/
theorem evalOne_glDerivation (M : Matrix ι ι ℚ) (b : ι) :
    evalOne (glDerivation M (X (b, b))) = M b b := by
  simp [evalOne, glDerivation_X]

/-- The functional on operators given by a list of indices: commute with the diagonal coordinates
of the list, apply to `1` and evaluate at the identity matrix. -/
def topSymbol (cs : List ι) : Module.End ℚ (MvPolynomial (ι × ι) ℚ) →ₗ[ℚ] ℚ where
  toFun T := evalOne (iteratedCommutator (cs.map fun c => X (c, c)) T 1)
  map_add' T T' := by simp
  map_smul' r T := by simp [evalOne, smul_eq_mul]

/-- On a product of as many operators of matrices as indices, the functional is a nonzero multiple
of a coefficient of the product of the linear forms given by the diagonals. -/
theorem exists_topSymbol_prod (cs : List ι) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ Ms : List (Matrix ι ι ℚ), Ms.length = cs.length →
      topSymbol cs (Ms.map glEnd).prod = a * coeff (cs.map fun c => Finsupp.single c 1).sum
        (Ms.map fun M => ∑ b, C (M b b) * X b).prod := by
  obtain ⟨a, ha, h⟩ := exists_constantCoeff_iteratedPDeriv cs
  refine ⟨a, ha, fun Ms hlen => ?_⟩
  obtain ⟨g, hg, hg'⟩ := eval_iteratedCommutator_prod
    (fun p : ι × ι => if p.1 = p.2 then (1 : ℚ) else 0)
    (fun c : ι => (c, c)) (Ms.map glDerivation) cs (by rw [List.length_map, hlen])
  have hmap : Ms.map glEnd = (Ms.map glDerivation).map endOfDerivation := by
    rw [List.map_map]
    rfl
  show evalOne (iteratedCommutator _ (Ms.map glEnd).prod 1) = _
  rw [hmap, hg, LinearMap.mulLeft_apply, mul_one, evalOne, hg', List.map_map, h]
  congr 3
  refine List.map_congr_left fun M _ => ?_
  simp only [Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← evalOne, evalOne_glDerivation]

end FiniteTypeBound

end

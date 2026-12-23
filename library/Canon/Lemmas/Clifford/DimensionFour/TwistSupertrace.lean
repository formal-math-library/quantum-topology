/-
The two densities for twisted spinor spaces seen as real spaces.
-/
import Canon.Lemmas.Clifford.DimensionFour.OperatorSupertrace
import Canon.Lemmas.Clifford.DimensionFour.SpinModel
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.MatrixOp
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AlgebraTower

/-!
# The supertrace of twisted spinors as real operators

The parametrices are families of real operators of the spinor space.  On the operator of a complex
matrix the supertrace `opSupertrace` of the grading is the real part of the supertrace of the
matrix.  The values of the pairing on the symbols for the twist by a scalar curvature `i θ / 2`
and for the twist by the dual spinors follow, and eight times the first plus the second is
`16 θ ∧ θ`.
-/

open Finset Matrix
open scoped Kronecker InnerProductSpace

noncomputable section

namespace CliffordFour

section MatrixOperator

open Manifold.SpincFour

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real trace of the operator of a complex matrix is twice the real part of its trace. -/
theorem trace_matrixOp (X : Matrix n n ℂ) :
    LinearMap.trace ℝ (EuclideanSpace ℂ n)
      (matrixOp X : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n) = 2 * X.trace.re := by
  rw [LinearMap.trace_eq_matrix_trace ℝ
      (Complex.basisOneI.smulTower (EuclideanSpace.basisFun n ℂ).toBasis),
    Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Complex.re_sum, two_mul]
  congr 1 <;>
  · refine sum_congr rfl fun k _ => ?_
    simp [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.smulTower_repr,
      Module.Basis.smulTower_apply, ofLp_matrixOp_apply, Matrix.mulVec_single, Matrix.mulVec_smul]

/-- The operator of the adjoint matrix is the adjoint operator. -/
theorem star_matrixOp (X : Matrix n n ℂ) :
    star (matrixOp X) = matrixOp Xᴴ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  have hre : ∀ x y : EuclideanSpace ℂ n, inner ℝ x y = (inner ℂ x y).re := fun x y => by
    simp [PiLp.inner_apply, RCLike.inner_apply, Complex.inner, Complex.re_sum]
  rw [hre, hre]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_matrixOp_apply, star_mulVec,
    conjTranspose_conjTranspose]
  rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

variable {m : Type*} [Fintype m] [DecidableEq m] {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The Clifford operators of twisted spinors. -/
def twistOp (m : Type*) [Fintype m] [DecidableEq m] (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 4) : EuclideanSpace ℂ (Spinor × m) →L[ℝ] EuclideanSpace ℂ (Spinor × m) :=
  matrixOp (twistGamma m c a)

/-- The grading operator of twisted spinors. -/
def twistGrading (m : Type*) [Fintype m] [DecidableEq m] :
    EuclideanSpace ℂ (Spinor × m) →L[ℝ] EuclideanSpace ℂ (Spinor × m) :=
  matrixOp (grading ⊗ₖ (1 : Matrix m m ℂ))

/-- The Clifford operators are skew. -/
theorem star_twistOp (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    star (twistOp m c a) = -twistOp m c a := by
  rw [twistOp, star_matrixOp, ← star_eq_conjTranspose, star_twistGamma, map_neg]

/-- The grading operator anticommutes with the Clifford operators. -/
theorem twistGrading_mul (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    twistGrading m * twistOp m c a = -(twistOp m c a * twistGrading m) := by
  rw [twistGrading, twistOp, ← map_mul, ← map_mul, ← map_neg, twistGamma, ← mul_kronecker_mul,
    ← mul_kronecker_mul, grading_mul_spinGamma, ← neg_one_smul ℂ (spinGamma c a * grading),
    smul_kronecker, neg_one_smul]

/-- The supertrace of the operator of a matrix. -/
theorem opSupertrace_matrixOp (X : Matrix (Spinor × m) (Spinor × m) ℂ) :
    opSupertrace (twistGrading m) (matrixOp X) = (twistSupertrace m X).re := by
  rw [opSupertrace_apply, twistGrading, ← map_mul, trace_matrixOp, twistSupertrace_apply]
  ring

variable (hc : IsSpinFrame c)
include hc

/-- The Clifford operators form a Clifford family. -/
theorem IsSpinFrame.isCliffordFamily_op : IsCliffordFamily (twistOp m c) where
  sq a := by rw [twistOp, ← map_mul, hc.isCliffordFamily_twist.sq, map_neg, map_one]
  anticomm {a b} h := by
    rw [twistOp, twistOp, ← map_mul, hc.isCliffordFamily_twist.anticomm h, map_neg, map_mul]

/-- **The value of the pairing for a twist by matrices.** -/
theorem IsSpinFrame.pairing_op {N : Fin 4 → Fin 4 → Matrix m m ℂ}
    (hN : ∀ a b, (N a b)ᴴ = -N a b) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    {E X : EuclideanSpace ℂ (Spinor × m) →L[ℝ] EuclideanSpace ℂ (Spinor × m)}
    (hE : E = twoForm (twistOp m c) fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b))
    (hX : X = (2⁻¹ : ℝ) • (E * E)
      - (2 / 3 : ℝ) • ∑ i, quadSymbol (spinCurvature (twistOp m c) R) i i) :
    opPairing (twistGrading m) 1 X + opPairing (twistGrading m) X 1
        + opPairing (twistGrading m) E E
      = 4 * (-2 * (Matrix.trace (wedge N N)).re - curvatureWedge R / 12 * Fintype.card m) := by
  have hF : ∀ a b, matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b) ∈ coefficients (twistOp m c) :=
    fun a b => mem_coefficients.2 fun e => by
      rw [twistOp, ← map_mul, ← map_mul,
        mem_coefficients.1 (one_kronecker_mem_coefficients c (N a b)) e]
  have hFs : ∀ a b, star (matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b))
      = -matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b) := fun a b => by
    rw [star_matrixOp, conjTranspose_kronecker, conjTranspose_one, hN, ← map_neg,
      ← neg_one_smul ℂ (N a b), kronecker_smul, neg_one_smul]
  have hEs : star E = E := hE ▸ star_twoForm hc.isCliffordFamily_op (star_twistOp c) hF hFs
  have key := pairing_symbols hc.isCliffordFamily_op (isSupertrace_opSupertrace (twistGrading_mul c))
    (star_twistOp c) hF hFs R hE hX
  simp only [opPairing_apply, star_one, mul_one, one_mul, hEs] at key ⊢
  rw [key]
  have hv : volume (twistOp m c) = matrixOp (volume (twistGamma m c)) := by
    simp only [volume, twistOp, map_mul]
  have hw : wedge (fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b))
      (fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b))
      = matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ wedge N N) := by
    rw [← wedge_one_kronecker]
    simp only [wedge, map_add, map_sub, map_mul]
  rw [hv, hw, ← map_mul, opSupertrace_matrixOp, opSupertrace_matrixOp,
    hc.supertrace_volume_mul, hc.supertrace_volume]
  simp only [smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im]
  ring

/-- **The value for the twist by a scalar curvature `i θ / 2`.** -/
theorem IsSpinFrame.pairing_op_scalar (θ : Fin 4 → Fin 4 → ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    {E X : EuclideanSpace ℂ (Spinor × m) →L[ℝ] EuclideanSpace ℂ (Spinor × m)}
    (hE : E = twoForm (twistOp m c) fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ
      ((Complex.I * θ a b / 2) • (1 : Matrix m m ℂ))))
    (hX : X = (2⁻¹ : ℝ) • (E * E)
      - (2 / 3 : ℝ) • ∑ i, quadSymbol (spinCurvature (twistOp m c) R) i i) :
    opPairing (twistGrading m) 1 X + opPairing (twistGrading m) X 1
        + opPairing (twistGrading m) E E
      = (2 * wedge θ θ - curvatureWedge R / 3) * Fintype.card m := by
  rw [hc.pairing_op (fun a b => by simp [conjTranspose_smul, neg_div]) R hE hX]
  simp [wedge, smul_smul, ← sub_smul, ← add_smul, trace_smul]
  ring

/-- The transposed curvature of the spinors is skew-Hermitian. -/
theorem IsSpinFrame.conjTranspose_dual_curvature (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b : Fin 4) :
    (-(spinCurvature (spinGamma c) R a b)ᵀ)ᴴ = -(-(spinCurvature (spinGamma c) R a b)ᵀ) := by
  rw [conjTranspose_neg, show ((spinCurvature (spinGamma c) R a b)ᵀ)ᴴ
      = ((spinCurvature (spinGamma c) R a b)ᴴ)ᵀ from rfl, ← star_eq_conjTranspose,
    star_spinCurvature hc.isCliffordFamily (star_spinGamma c), transpose_neg]

/-- **The value for the twist by the dual spinors.** -/
theorem IsSpinFrame.pairing_op_dual {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ i j a b, R j i a b = -R i j a b) (hpair : ∀ i j a b, R i j a b = R a b i j)
    {E X : EuclideanSpace ℂ (Spinor × Spinor) →L[ℝ] EuclideanSpace ℂ (Spinor × Spinor)}
    (hE : E = twoForm (twistOp Spinor c) fun a b => matrixOp ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ
      (-(spinCurvature (spinGamma c) R a b)ᵀ)))
    (hX : X = (2⁻¹ : ℝ) • (E * E)
      - (2 / 3 : ℝ) • ∑ i, quadSymbol (spinCurvature (twistOp Spinor c) R) i i) :
    opPairing (twistGrading Spinor) 1 X + opPairing (twistGrading Spinor) X 1
        + opPairing (twistGrading Spinor) E E
      = 8 / 3 * curvatureWedge R := by
  rw [hc.pairing_op (hc.conjTranspose_dual_curvature R) R hE hX,
    hc.trace_wedge_dual hR hpair, Complex.ofReal_re, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

end MatrixOperator

end CliffordFour

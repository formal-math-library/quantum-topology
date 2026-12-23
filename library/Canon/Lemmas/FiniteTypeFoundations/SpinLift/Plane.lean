/-
A spacelike plane of Hermitian triples as the complex numbers, and fans of unit vectors in it.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Frames
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A spacelike plane

Two orthogonal unit spacelike vectors identify their plane with the complex numbers, and products
of two vectors of the plane are then the products of one number with the conjugate of the other.

## Main results

* `FiniteTypeFoundations.SpinLift.vec_planeVec_mul`: the products.
* `FiniteTypeFoundations.SpinLift.normalize_exp_sub_exp`: the direction of a difference.
-/

noncomputable section

open Complex ComplexConjugate
open Hyperbolic.SiteCells

namespace FiniteTypeFoundations.SpinLift

/-- The orthonormal pair of a plane. -/
structure IsPlane (a b : Space) : Prop where
  quad_left : quad a = -1
  quad_right : quad b = -1
  polar_eq_zero : polar a b = 0

/-- The vector of the plane of a number. -/
def planeVec (a b : Space) (z : ℂ) : Space := z.re • a + z.im • b

/-- The number of the component of a vector in the plane. -/
def planeCoord (a b : Space) : Space →ₗ[ℝ] ℂ where
  toFun x := ⟨-polar x a / 2, -polar x b / 2⟩
  map_add' x y := Complex.ext (by simp; ring) (by simp; ring)
  map_smul' c x := Complex.ext (by simp; ring) (by simp; ring)

namespace IsPlane

variable {a b : Space} (h : IsPlane a b)
include h

/-- The number of a vector of the plane. -/
theorem planeCoord_planeVec (z : ℂ) : planeCoord a b (planeVec a b z) = z := by
  apply Complex.ext
  · simp [planeCoord, planeVec, polar_self, h.quad_left, polar_comm b a, h.polar_eq_zero]
  · simp [planeCoord, planeVec, polar_self, h.quad_right, h.polar_eq_zero]

/-- The determinant of a vector of the plane. -/
theorem quad_planeVec (z : ℂ) : quad (planeVec a b z) = -‖z‖ ^ 2 := by
  rw [planeVec, quad_add, quad_smul, quad_smul, h.quad_left, h.quad_right]
  simp [h.polar_eq_zero, Complex.sq_norm, normSq_apply]
  ring

/-- The polar form of two vectors of the plane. -/
theorem polar_planeVec (z w : ℂ) :
    polar (planeVec a b z) (planeVec a b w) = -2 * (conj z * w).re := by
  simp [planeVec, polar_self, h.quad_left, h.quad_right, h.polar_eq_zero, polar_comm b a]
  ring

/-- The normalisation of a vector of the plane. -/
theorem unitSpace_planeVec (z : ℂ) :
    unitSpace (planeVec a b z) = planeVec a b (z / ‖z‖) := by
  rw [unitSpace, h.quad_planeVec, neg_neg, Real.sqrt_sq (norm_nonneg z), planeVec, planeVec,
    smul_add, smul_smul, smul_smul, Complex.div_ofReal_re, Complex.div_ofReal_im, inv_mul_eq_div,
    inv_mul_eq_div]

/-- The product of the two vectors squares to minus one. -/
theorem vec_mul_vec_sq : vec a * vec b * (vec a * vec b) = -1 := by
  have hba : vec b * vec a = -(vec a * vec b) := by
    rw [eq_neg_iff_add_eq_zero, vec_mul_add_vec_mul, polar_comm, h.polar_eq_zero]
    simp
  rw [mul_assoc, ← mul_assoc (vec b), hba, neg_mul, mul_assoc, vec_mul_self b, h.quad_right]
  simp [vec_mul_self a, h.quad_left]

/-- The complex numbers in the Clifford algebra of the plane. -/
def spinor : ℂ →ₐ[ℝ] Cl := Complex.lift ⟨vec a * vec b, h.vec_mul_vec_sq⟩

/-- **Products in the plane.** -/
theorem vec_planeVec_mul (z w : ℂ) :
    vec (planeVec a b z) * vec (planeVec a b w) = h.spinor (conj z * w) := by
  have hba : vec b * vec a = -(vec a * vec b) := by
    rw [eq_neg_iff_add_eq_zero, vec_mul_add_vec_mul, polar_comm, h.polar_eq_zero]
    simp
  simp only [spinor, Complex.lift_apply, Complex.liftAux_apply, planeVec, map_add, map_smul,
    add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, vec_mul_self, h.quad_left, h.quad_right, hba,
    Algebra.algebraMap_eq_smul_one, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  module

end IsPlane

/-- The point of the circle at an angle. -/
def dirExp (θ : ℝ) : ℂ := Complex.exp (θ * I)

/-- Angles add. -/
theorem dirExp_add (θ φ : ℝ) : dirExp (θ + φ) = dirExp θ * dirExp φ := by
  simp [dirExp, ← Complex.exp_add]
  ring_nf

/-- The conjugate reverses the angle. -/
theorem conj_dirExp (θ : ℝ) : conj (dirExp θ) = dirExp (-θ) := by
  rw [dirExp, dirExp, ← Complex.exp_conj]
  simp

/-- Points of the circle have modulus one. -/
theorem norm_dirExp (θ : ℝ) : ‖dirExp θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- The imaginary part of the quotient of two points of the circle. -/
theorem im_conj_mul_dirExp (θ φ : ℝ) : (conj (dirExp θ) * dirExp φ).im = Real.sin (φ - θ) := by
  rw [conj_dirExp, ← dirExp_add, dirExp, Complex.exp_ofReal_mul_I_im, neg_add_eq_sub]

/-- **The direction of the difference of two points of the circle.** -/
theorem normalize_exp_sub_exp {θ φ : ℝ} (h1 : θ < φ) (h2 : φ < θ + 2 * Real.pi) :
    (dirExp φ - dirExp θ) / ‖dirExp φ - dirExp θ‖ = I * dirExp ((θ + φ) / 2) := by
  set δ := (φ - θ) / 2 with hδ
  have hs : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [hδ]; linarith) (by rw [hδ]; linarith)
  have e : dirExp φ - dirExp θ =
      ((2 * Real.sin δ : ℝ) : ℂ) * (I * dirExp ((θ + φ) / 2)) := by
    have key : ∀ μ x : ℝ, dirExp (μ + x) - dirExp (μ + -x) =
        ((2 * Real.sin x : ℝ) : ℂ) * (I * dirExp μ) := fun μ x => by
      rw [dirExp_add, dirExp_add, show dirExp x = Complex.exp (x * I) from rfl,
        show dirExp (-x) = Complex.exp ((-x : ℝ) * I) from rfl, Complex.exp_mul_I,
        Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    have := key ((θ + φ) / 2) δ
    rwa [show (θ + φ) / 2 + δ = φ by rw [hδ]; ring,
      show (θ + φ) / 2 + -δ = θ by rw [hδ]; ring] at this
  rw [e, norm_mul, norm_mul, Complex.norm_I, norm_dirExp, mul_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity), mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 (by positivity)

end FiniteTypeFoundations.SpinLift

end

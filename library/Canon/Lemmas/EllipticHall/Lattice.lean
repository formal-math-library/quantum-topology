/-
The lattice of the elliptic Hall algebra: determinants, empty triangles and the action of `SL₂(ℤ)`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lattice vectors and empty triangles

## Main definitions

* `EllipticHall.det x y`: the determinant of the columns `x`, `y`.
* `EllipticHall.deg x`: the greatest common divisor of the two coordinates.
* `EllipticHall.IsEmptyTriangle x y`: the triangle `0, x, x + y` has no interior lattice point.
* `EllipticHall.moveVec γ x`: the image of `x` under `γ ∈ SL₂(ℤ)`.
-/

namespace EllipticHall

open Matrix

/-- The non-zero vectors of the lattice `ℤ²`, which index the generators of the elliptic Hall
algebra. -/
abbrev Index : Type := {x : ℤ × ℤ // x ≠ 0}

/-- The determinant of the matrix with the columns `x` and `y`. -/
def det (x y : ℤ × ℤ) : ℤ :=
  x.1 * y.2 - x.2 * y.1

/-- The degree of a lattice vector, the greatest common divisor of its coordinates: a vector is
primitive when it has degree `1`. -/
def deg (x : ℤ × ℤ) : ℕ :=
  Int.gcd x.1 x.2

/-- The triangle with the vertices `0`, `x` and `x + y` is not degenerate and has no lattice point
in its interior. A point `z` is interior when, with `D = det x y`, the two numbers
`det z (x + y) / D` and `det x z / D`, its coordinates in the basis `x`, `x + y`, are positive and
have a sum below `1`. -/
def IsEmptyTriangle (x y : ℤ × ℤ) : Prop :=
  det x y ≠ 0 ∧ ∀ z : ℤ × ℤ, ¬(0 < det z (x + y) * det x y ∧ 0 < det x z * det x y ∧
    (det z (x + y) + det x z) * det x y < det x y * det x y)

/-- The image of the vector `x`, read as a column, under the matrix `γ`. -/
def moveVec (γ : SpecialLinearGroup (Fin 2) ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2)

/-- The identity fixes every vector. -/
@[simp]
theorem moveVec_one (x : ℤ × ℤ) : moveVec 1 x = x := by
  simp [moveVec]

/-- Moving is an action. -/
theorem moveVec_mul (γ γ' : SpecialLinearGroup (Fin 2) ℤ) (x : ℤ × ℤ) :
    moveVec (γ * γ') x = moveVec γ (moveVec γ' x) := by
  simp only [moveVec, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]
  constructor <;> ring

/-- The inverse matrix undoes a move. -/
@[simp]
theorem moveVec_inv_moveVec (γ : SpecialLinearGroup (Fin 2) ℤ) (x : ℤ × ℤ) :
    moveVec γ⁻¹ (moveVec γ x) = x := by
  rw [← moveVec_mul, inv_mul_cancel, moveVec_one]

/-- A move undoes the inverse matrix. -/
@[simp]
theorem moveVec_moveVec_inv (γ : SpecialLinearGroup (Fin 2) ℤ) (x : ℤ × ℤ) :
    moveVec γ (moveVec γ⁻¹ x) = x := by
  rw [← moveVec_mul, mul_inv_cancel, moveVec_one]

/-- Moving is additive. -/
theorem moveVec_add (γ : SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ × ℤ) :
    moveVec γ (x + y) = moveVec γ x + moveVec γ y := by
  simp only [moveVec, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- Moving commutes with integer multiples. -/
theorem moveVec_zsmul (γ : SpecialLinearGroup (Fin 2) ℤ) (c : ℤ) (x : ℤ × ℤ) :
    moveVec γ (c • x) = c • moveVec γ x := by
  simp only [moveVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, Prod.mk.injEq]
  constructor <;> ring

/-- The origin is fixed. -/
@[simp]
theorem moveVec_zero (γ : SpecialLinearGroup (Fin 2) ℤ) : moveVec γ 0 = 0 := by
  simp [moveVec, Prod.ext_iff]

/-- Only the origin moves to the origin. -/
theorem moveVec_ne_zero (γ : SpecialLinearGroup (Fin 2) ℤ) {x : ℤ × ℤ} (hx : x ≠ 0) :
    moveVec γ x ≠ 0 := fun h => hx (by simpa [h] using (moveVec_inv_moveVec γ x).symm)

/-- Moves keep determinants. -/
theorem det_moveVec (γ : SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ × ℤ) :
    det (moveVec γ x) (moveVec γ y) = det x y := by
  have h : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.det_coe
  simp only [det, moveVec]
  linear_combination (x.1 * y.2 - x.2 * y.1) * h

/-- A move can only raise the common divisor of the coordinates. -/
theorem deg_dvd_deg_moveVec (γ : SpecialLinearGroup (Fin 2) ℤ) (x : ℤ × ℤ) :
    deg x ∣ deg (moveVec γ x) :=
  Int.dvd_gcd (dvd_add ((Int.gcd_dvd_left _ _).mul_left _) ((Int.gcd_dvd_right _ _).mul_left _))
    (dvd_add ((Int.gcd_dvd_left _ _).mul_left _) ((Int.gcd_dvd_right _ _).mul_left _))

/-- Moves keep the degree. -/
theorem deg_moveVec (γ : SpecialLinearGroup (Fin 2) ℤ) (x : ℤ × ℤ) :
    deg (moveVec γ x) = deg x := by
  refine Nat.dvd_antisymm ?_ (deg_dvd_deg_moveVec γ x)
  simpa using deg_dvd_deg_moveVec γ⁻¹ (moveVec γ x)

/-- Moves keep empty triangles. -/
theorem IsEmptyTriangle.moveVec {x y : ℤ × ℤ} (h : IsEmptyTriangle x y)
    (γ : SpecialLinearGroup (Fin 2) ℤ) :
    IsEmptyTriangle (moveVec γ x) (moveVec γ y) := by
  refine ⟨by rw [det_moveVec]; exact h.1, fun z => ?_⟩
  have hz : z = EllipticHall.moveVec γ (EllipticHall.moveVec γ⁻¹ z) := by simp
  rw [hz, ← moveVec_add, det_moveVec, det_moveVec, det_moveVec]
  exact h.2 _

/-- A non-zero vector has positive degree. -/
theorem deg_pos {x : ℤ × ℤ} (hx : x ≠ 0) : 0 < deg x := by
  rw [deg, Int.gcd_pos_iff]
  by_contra h
  push Not at h
  exact hx (Prod.ext h.1 h.2)

/-- The primitive vector in the direction of `x`. -/
def primitivePart (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 / (deg x : ℤ), x.2 / (deg x : ℤ))

/-- A vector is the multiple of its primitive part by its degree. -/
theorem deg_zsmul_primitivePart (x : ℤ × ℤ) : (deg x : ℤ) • primitivePart x = x := by
  ext
  · simp only [primitivePart, Prod.smul_mk, smul_eq_mul]
    exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · simp only [primitivePart, Prod.smul_mk, smul_eq_mul]
    exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

/-- The primitive part of a non-zero vector is not zero. -/
theorem primitivePart_ne_zero {x : ℤ × ℤ} (hx : x ≠ 0) : primitivePart x ≠ 0 := fun h =>
  hx (by rw [← deg_zsmul_primitivePart x, h, smul_zero])

/-- Moves commute with taking primitive parts. -/
theorem primitivePart_moveVec (γ : SpecialLinearGroup (Fin 2) ℤ) {x : ℤ × ℤ} (hx : x ≠ 0) :
    primitivePart (moveVec γ x) = moveVec γ (primitivePart x) := by
  refine smul_right_injective (ℤ × ℤ) (r := (deg x : ℤ))
    (by exact_mod_cast (deg_pos hx).ne') ?_
  show (deg x : ℤ) • _ = (deg x : ℤ) • _
  rw [← moveVec_zsmul, deg_zsmul_primitivePart]
  conv_lhs => rw [← deg_moveVec γ x]
  exact deg_zsmul_primitivePart _

end EllipticHall

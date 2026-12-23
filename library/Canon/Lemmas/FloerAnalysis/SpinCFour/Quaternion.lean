/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Unit quaternions as complex structures of `ℝ⁴`

Left multiplication by a unit imaginary quaternion squares to `-1`, and a basis `(a, u a, c, u c)`
is positive for the standard orientation of `ℝ⁴ = ℍ`.

## Main definitions

* `FloerAnalysis.QuaternionModel.mulUnit u`: left multiplication by `u₀ i + u₁ j + u₂ k`.
* `FloerAnalysis.QuaternionModel.turn θ`: the unit vector `(cos θ, sin θ, 0)`.
-/

open Module

noncomputable section

namespace FloerAnalysis.QuaternionModel

/-- Left multiplication by `i` on the quaternions. -/
def mulI : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 1, x 0, -x 3, x 2]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }

/-- The coordinates of `i` times a quaternion. -/
theorem mulI_apply (x : EuclideanSpace ℝ (Fin 4)) : mulI x = !₂[-x 1, x 0, -x 3, x 2] := rfl

/-- Left multiplication by `j` on the quaternions. -/
def mulJ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 2, x 3, x 0, -x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }

/-- The coordinates of `j` times a quaternion. -/
theorem mulJ_apply (x : EuclideanSpace ℝ (Fin 4)) : mulJ x = !₂[-x 2, x 3, x 0, -x 1] := rfl

/-- Left multiplication by `k` on the quaternions. -/
def mulK : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 3, -x 2, x 1, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }

/-- The coordinates of `k` times a quaternion. -/
theorem mulK_apply (x : EuclideanSpace ℝ (Fin 4)) : mulK x = !₂[-x 3, -x 2, x 1, x 0] := rfl

/-- Applying `i` twice is negation. -/
theorem mulI_mulI (x : EuclideanSpace ℝ (Fin 4)) : mulI (mulI x) = -x := by
  ext i
  fin_cases i <;> simp [mulI_apply]

/-- Left multiplication by the imaginary quaternion `u₀ i + u₁ j + u₂ k`. -/
def mulUnit (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  u 0 • mulI + u 1 • mulJ + u 2 • mulK

/-- The coordinates of `(u₀ i + u₁ j + u₂ k) x`. -/
theorem mulUnit_apply (u : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mulUnit u x = !₂[-(u 0 * x 1) - u 1 * x 2 - u 2 * x 3, u 0 * x 0 + u 1 * x 3 - u 2 * x 2,
      -(u 0 * x 3) + u 1 * x 0 + u 2 * x 1, u 0 * x 2 - u 1 * x 1 + u 2 * x 0] := by
  ext i
  fin_cases i <;> simp [mulUnit, mulI_apply, mulJ_apply, mulK_apply] <;> ring

/-- A unit imaginary quaternion squares to `-1`. -/
theorem mulUnit_sq {u : Fin 3 → ℝ} (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 4)) : mulUnit u (mulUnit u x) = -x := by
  rw [mulUnit_apply, mulUnit_apply]
  ext i
  fin_cases i <;> simp
  · linear_combination (-x 0) * h
  · linear_combination (-x 1) * h
  · linear_combination (-x 2) * h
  · linear_combination (-x 3) * h

/-- The coordinate determinant of four vectors. -/
abbrev det4 (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det w

/-- The coordinate determinant is the determinant of the matrix of coordinates. -/
theorem det4_eq (a b c e : EuclideanSpace ℝ (Fin 4)) :
    det4 ![a, b, c, e] = (Matrix.of fun i k => ![a, b, c, e] k i).det := by
  rw [det4, Basis.det_apply]
  congr 1

/-- With `A`, `B`, `C` the values of `i a`, `j a`, `k a` on `c`, the frame `(a, u a, c, u c)` has
determinant `|u × (A, B, C)|²`. -/
theorem det4_frame (u : Fin 3 → ℝ) (a c : EuclideanSpace ℝ (Fin 4)) :
    det4 ![a, mulUnit u a, c, mulUnit u c] =
      (u 1 * (a 0 * c 3 - a 3 * c 0 + a 1 * c 2 - a 2 * c 1) -
        u 2 * (a 0 * c 2 - a 2 * c 0 - a 1 * c 3 + a 3 * c 1)) ^ 2 +
      (u 2 * (a 0 * c 1 - a 1 * c 0 + a 2 * c 3 - a 3 * c 2) -
        u 0 * (a 0 * c 3 - a 3 * c 0 + a 1 * c 2 - a 2 * c 1)) ^ 2 +
      (u 0 * (a 0 * c 2 - a 2 * c 0 - a 1 * c 3 + a 3 * c 1) -
        u 1 * (a 0 * c 1 - a 1 * c 0 + a 2 * c 3 - a 3 * c 2)) ^ 2 := by
  rw [det4_eq, mulUnit_apply, mulUnit_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Four vectors `(a, u a, c, u c)` that form a basis have positive determinant. -/
theorem det4_pos (u : Fin 3 → ℝ) (w : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (h1 : w 1 = mulUnit u (w 0)) (h3 : w 3 = mulUnit u (w 2)) (h : det4 w ≠ 0) : 0 < det4 w := by
  have hw : w = ![w 0, mulUnit u (w 0), w 2, mulUnit u (w 2)] := by
    funext i
    fin_cases i <;> simp [h1, h3]
  rw [hw, det4_frame] at h ⊢
  exact lt_of_le_of_ne (by positivity) (Ne.symm h)

/-- The unit vector `(cos θ, sin θ, 0)`. -/
def turn (θ : ℝ) : Fin 3 → ℝ := ![Real.cos θ, Real.sin θ, 0]

/-- It has norm one. -/
theorem turn_norm (θ : ℝ) : turn θ 0 ^ 2 + turn θ 1 ^ 2 + turn θ 2 ^ 2 = 1 := by
  simp [turn]

/-- At the angle zero it is `i`. -/
theorem mulUnit_turn_zero : mulUnit (turn 0) = mulI := by
  simp [turn, mulUnit, zero_smul ℝ mulJ, zero_smul ℝ mulK]

/-- At the right angle it is `j`. -/
theorem mulUnit_turn_half : mulUnit (turn (Real.pi / 2)) = mulJ := by
  simp [turn, mulUnit, zero_smul ℝ mulI, zero_smul ℝ mulK]

end FloerAnalysis.QuaternionModel

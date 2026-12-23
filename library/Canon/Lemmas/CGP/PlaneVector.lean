/-
The points of the unit sphere of space given by complex numbers.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The points of the unit sphere given by complex numbers

The unit sphere of space is the Riemann sphere `ℂ ∪ {∞}`: the complex number `a + i b` is the
point `(2a, 2b, 1 - a² - b²) / (1 + a² + b²)`, whose stereographic projection from the point
`(0, 0, -1)` is `a + i b`.  This file computes with these points.

## Main definitions and results

* `CGP.stereoVector a b`: the point of the unit sphere of stereographic coordinates `(a, b)`.
* `CGP.norm_stereoVector`, `CGP.stereoVector_inj`, `CGP.stereoVector_ne_bottom`,
  `CGP.exists_stereoVector_eq`: these are the points of the unit sphere other than `(0, 0, -1)`,
  each once.
* `CGP.hasDerivAt_stereoVector_imaginary`: the image of the imaginary direction at a point of
  the real axis is a multiple of the vector `(0, 1, 0)`.
* `CGP.stereoVector_re_im`: the point given by a complex number, in coordinates.
-/

noncomputable section

namespace CGP

/-- The point `(2a, 2b, 1 - a² - b²) / (1 + a² + b²)` of the unit sphere of space, whose
stereographic projection from the point `(0, 0, -1)` is `a + i b`. -/
def stereoVector (a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + (a ^ 2 + b ^ 2))⁻¹ •
    ((2 * a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (2 * b) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (1 - (a ^ 2 + b ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The first coordinate of `stereoVector a b` is `2 a / (1 + a² + b²)`. -/
theorem stereoVector_apply_zero (a b : ℝ) :
    stereoVector a b 0 = 2 * a / (1 + (a ^ 2 + b ^ 2)) := by
  simp [stereoVector, div_eq_inv_mul]

/-- The second coordinate of `stereoVector a b` is `2 b / (1 + a² + b²)`. -/
theorem stereoVector_apply_one (a b : ℝ) :
    stereoVector a b 1 = 2 * b / (1 + (a ^ 2 + b ^ 2)) := by
  simp [stereoVector, div_eq_inv_mul]

/-- The third coordinate of `stereoVector a b` is `(1 - a² - b²) / (1 + a² + b²)`. -/
theorem stereoVector_apply_two (a b : ℝ) :
    stereoVector a b 2 = (1 - (a ^ 2 + b ^ 2)) / (1 + (a ^ 2 + b ^ 2)) := by
  simp [stereoVector, div_eq_inv_mul]

/-- The points `stereoVector a b` are unit vectors. -/
theorem norm_stereoVector (a b : ℝ) : ‖stereoVector a b‖ = 1 := by
  have hs : 0 < 1 + (a ^ 2 + b ^ 2) := by positivity
  have h : ‖(2 * a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (2 * b) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (1 - (a ^ 2 + b ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ =
      1 + (a ^ 2 + b ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq (by positivity)
      hs.le]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    ring
  rw [stereoVector, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, h, inv_mul_cancel₀ hs.ne']

/-- The first stereographic coordinate of the point `stereoVector a b`, for the projection from
the point `(0, 0, -1)`, is `a`. -/
theorem stereoVector_apply_zero_div (a b : ℝ) :
    stereoVector a b 0 / (1 + stereoVector a b 2) = a := by
  have h : (0 : ℝ) < 1 + (a ^ 2 + b ^ 2) := by positivity
  rw [stereoVector_apply_zero, stereoVector_apply_two]
  field_simp
  ring

/-- The second stereographic coordinate of the point `stereoVector a b`, for the projection from
the point `(0, 0, -1)`, is `b`. -/
theorem stereoVector_apply_one_div (a b : ℝ) :
    stereoVector a b 1 / (1 + stereoVector a b 2) = b := by
  have h : (0 : ℝ) < 1 + (a ^ 2 + b ^ 2) := by positivity
  rw [stereoVector_apply_one, stereoVector_apply_two]
  field_simp
  ring

/-- Points of distinct stereographic coordinates are distinct. -/
theorem stereoVector_inj {a b a' b' : ℝ} :
    stereoVector a b = stereoVector a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by rw [← stereoVector_apply_zero_div a b, h, stereoVector_apply_zero_div],
      by rw [← stereoVector_apply_one_div a b, h, stereoVector_apply_one_div]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The point of stereographic coordinates `(-1, 0)` is `(-1, 0, 0)`. -/
theorem stereoVector_neg_one_zero :
    stereoVector (-1) 0 = EuclideanSpace.single 0 (-1 : ℝ) := by
  ext i
  fin_cases i
  · simp [stereoVector_apply_zero]; norm_num
  · simp [stereoVector_apply_one]
  · simp [stereoVector_apply_two]

/-- The point of stereographic coordinates `(1, 0)` is `(1, 0, 0)`. -/
theorem stereoVector_one_zero : stereoVector 1 0 = EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  fin_cases i
  · simp [stereoVector_apply_zero]; norm_num
  · simp [stereoVector_apply_one]
  · simp [stereoVector_apply_two]

/-- The point of stereographic coordinates `(0, 0)` is `(0, 0, 1)`. -/
theorem stereoVector_zero_zero : stereoVector 0 0 = EuclideanSpace.single 2 (1 : ℝ) := by
  ext i
  fin_cases i
  · simp [stereoVector_apply_zero]
  · simp [stereoVector_apply_one]
  · simp [stereoVector_apply_two]

/-- The point of stereographic coordinates `(0, 1)` is `(0, 1, 0)`. -/
theorem stereoVector_zero_one : stereoVector 0 1 = EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i
  · simp [stereoVector_apply_zero]
  · simp [stereoVector_apply_one]; norm_num
  · simp [stereoVector_apply_two]

/-- The point `(-1, 0, 0)` has the stereographic coordinates `(-1, 0)` only. -/
theorem stereoVector_eq_left_iff {a b : ℝ} :
    stereoVector a b = EuclideanSpace.single 0 (-1 : ℝ) ↔ a = -1 ∧ b = 0 := by
  rw [← stereoVector_neg_one_zero, stereoVector_inj]

/-- The point `(1, 0, 0)` has the stereographic coordinates `(1, 0)` only. -/
theorem stereoVector_eq_right_iff {a b : ℝ} :
    stereoVector a b = EuclideanSpace.single 0 (1 : ℝ) ↔ a = 1 ∧ b = 0 := by
  rw [← stereoVector_one_zero, stereoVector_inj]

/-- No point `stereoVector a b` is the point `(0, 0, -1)`, the centre of the projection. -/
theorem stereoVector_ne_bottom (a b : ℝ) :
    stereoVector a b ≠ EuclideanSpace.single 2 (-1 : ℝ) := by
  intro h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [stereoVector_apply_two] at h2
  have hD : (0 : ℝ) < 1 + (a ^ 2 + b ^ 2) := by positivity
  rw [div_eq_iff hD.ne'] at h2
  simp at h2
  linarith

/-- Every point of the unit sphere other than `(0, 0, -1)` is a point `stereoVector a b`. -/
theorem exists_stereoVector_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1)
    (h : x ≠ EuclideanSpace.single 2 (-1 : ℝ)) : ∃ a b : ℝ, stereoVector a b = x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h1 := hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h1
    simpa [sq_abs] using h1
  have h2 : 1 + x 2 ≠ 0 := by
    intro h2
    apply h
    have hx2 : x 2 = -1 := by linarith
    have h01 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      rw [hx2] at hsq
      linarith
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> simp [h0, h1, hx2]
  refine ⟨x 0 / (1 + x 2), x 1 / (1 + x 2), ?_⟩
  have hs : (x 0 / (1 + x 2)) ^ 2 + (x 1 / (1 + x 2)) ^ 2 = (1 - x 2) / (1 + x 2) := by
    field_simp
    nlinarith
  have hD : 1 + (1 - x 2) / (1 + x 2) = 2 / (1 + x 2) := by
    field_simp
    ring
  unfold stereoVector
  rw [hs, hD]
  ext i
  fin_cases i
  · simp
    field_simp
  · simp
    field_simp
  · simp
    field_simp
    ring

/-- At the point of stereographic coordinates `(a, 0)`, the image of the imaginary direction is
a multiple of the vector `(0, 1, 0)`: the velocity at `t = 0` of the curve `t ↦ (a, q t)`, read
on the sphere, is `2q / (1 + a²)` times this vector. -/
theorem hasDerivAt_stereoVector_imaginary (a q : ℝ) :
    HasDerivAt (fun t : ℝ => stereoVector a (q * t))
      ((2 * q / (1 + a ^ 2)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
  have hA : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hlin : HasDerivAt (fun t : ℝ => q * t) (q * 1) 0 :=
    HasDerivAt.const_mul q (hasDerivAt_id (0 : ℝ))
  have hsq : HasDerivAt (fun t : ℝ => (q * t) ^ 2) 0 0 := by
    have h : HasDerivAt (fun t : ℝ => (q * t) ^ 2)
        (((2 : ℕ) : ℝ) * (q * 0) ^ (2 - 1) * (q * 1)) 0 := HasDerivAt.pow hlin 2
    simpa using h
  have hs : HasDerivAt (fun t : ℝ => a ^ 2 + (q * t) ^ 2) 0 0 :=
    (hasDerivAt_const_add_iff (a ^ 2)).2 hsq
  have hc : HasDerivAt (fun t : ℝ => 1 + (a ^ 2 + (q * t) ^ 2)) 0 0 :=
    (hasDerivAt_const_add_iff (1 : ℝ)).2 hs
  have hf : HasDerivAt (fun t : ℝ => (1 + (a ^ 2 + (q * t) ^ 2))⁻¹) 0 0 := by
    have h : HasDerivAt (fun t : ℝ => (1 + (a ^ 2 + (q * t) ^ 2))⁻¹)
        (-(0 : ℝ) / (1 + (a ^ 2 + (q * 0) ^ 2)) ^ 2) 0 :=
      HasDerivAt.inv hc (by simpa using hA.ne')
    simpa using h
  have hg : HasDerivAt (fun t : ℝ =>
      (2 * a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (2 * (q * t)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (1 - (a ^ 2 + (q * t) ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (0 + (2 * (q * 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (-(0 : ℝ)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 :=
    HasDerivAt.add (HasDerivAt.add (hasDerivAt_const (0 : ℝ)
        ((2 * a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (HasDerivAt.smul_const (HasDerivAt.const_mul 2 hlin) _))
      (HasDerivAt.smul_const (HasDerivAt.const_sub 1 hs) _)
  have h : HasDerivAt (fun t : ℝ => stereoVector a (q * t)) _ 0 := HasDerivAt.smul hf hg
  convert h using 1
  simp [smul_smul, div_eq_inv_mul]

/-- The velocity at `t = 0` of the curve `t ↦ (a, q t)`, read on the sphere. -/
theorem deriv_stereoVector_imaginary (a q : ℝ) :
    deriv (fun t : ℝ => stereoVector a (q * t)) 0 =
      (2 * q / (1 + a ^ 2)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
  (hasDerivAt_stereoVector_imaginary a q).deriv

/-- The vector `(2 Re w, 2 Im w, 1 - |w|²) / (1 + |w|²)` given by a complex number `w` is the
point of stereographic coordinates `(Re w, Im w)`. -/
theorem stereoVector_re_im (w : ℂ) :
    (1 + Complex.normSq w)⁻¹ •
        (!₂[2 * w.re, 2 * w.im, 1 - Complex.normSq w] : EuclideanSpace ℝ (Fin 3)) =
      stereoVector w.re w.im := by
  have h : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  ext i
  fin_cases i
  · simp [stereoVector, h]
  · simp [stereoVector, h]
  · simp [stereoVector, h]

end CGP

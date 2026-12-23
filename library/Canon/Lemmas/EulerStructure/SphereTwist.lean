/-
The twist of a vector field of the 3-sphere along a great circle, in the quaternion frame.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The twist of the field `x ↦ -x i` of the 3-sphere along a great circle

The 3-sphere is the set of unit quaternions `x = z₁ + z₂ j`, with the quaternion frame
`x ↦ (x i, x j, x k)`.  The tube `(t, w) ↦ (e^{it}, e^{-it} w) / √(1 + |w|²)` of the great circle
`t ↦ (e^{it}, 0)`, twisted `-1` times, is made of orbits of the right multiplication by the
quaternions `e^{it}`: its differential sends the direction `∂/∂t` to the field `x ↦ x i`, and
the radial direction `(0, w)` of the disc to the field with the coefficients
`(0, Re (z₂ z̄₁), Im (z₂ z̄₁))` in the frame.  So the field `x ↦ -x i` is `-∂/∂θ` on the whole
tube, and its twist along the great circle, in the sense of Turaev, is written in the frame
with explicit continuous coefficients that do not vanish together.

## Main definitions and results

* `Knot.SphereTube.mfderiv_tubeMap_neg_one`: the differential of the tube in the frame.
* `Knot.SphereTube.twistCoeff`: the coefficients of the twisted field.
* `Knot.SphereTube.continuous_twistCoeff`, `Knot.SphereTube.twistCoeff_ne_zero`: they are
  continuous and do not vanish together.
* `Knot.SphereTube.quatFrame_neg_single_tubeMap`, `Knot.SphereTube.quatFrame_twistCoeff_tubeMap`,
  `Knot.SphereTube.twistCoeff_of_notMem_closedTube`: on the solid torus the field `x ↦ -x i` is
  `-∂/∂θ` and the field with these coefficients is `cos (π|r|) ∂/∂θ + sin (π|r|) ∂/∂r`, and
  outside the solid torus the two fields agree: the second is the twist of the first along the
  great circle.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Knot.SphereTube

/-- The image in `ℝ⁴` of the differential of a twisted tube of the great circle is the
derivative of the tube as a map into `ℝ⁴`. -/
theorem mvfderiv_coe_mfderiv_tubeMap (k : ℤ) (p v : ℝ × ℂ) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (tubeMap k p) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap k) p v) =
      fderiv ℝ (tubeFun k) p v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap k) p :=
    ((contMDiff_tubeMap k).mdifferentiable (by simp)) p
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (tubeMap k p) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) (tubeMap k p)
  have hcomp := mfderiv_comp p hcoe hGd
  have hFG : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
      tubeMap k = tubeFun k := by
    funext q
    rfl
  have hmf : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (tubeFun k) p =
      fderiv ℝ (tubeFun k) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  rw [hFG, hmf] at hcomp
  exact (DFunLike.congr_fun hcomp v).symm

/-- A tangent vector of `ℝ × ℂ` whose image under the derivative of a twisted tube, as a map
into `ℝ⁴`, is the quaternion product of the point with an imaginary quaternion `a` is sent by
the differential of the tube to the vector with the coordinates `a` in the quaternion frame. -/
theorem mfderiv_tubeMap_eq_quatFrame (k : ℤ) (p v : ℝ × ℂ) (a : EuclideanSpace ℝ (Fin 3))
    (h : fderiv ℝ (tubeFun k) p v = Manifold.quatMul (tubeFun k p) a) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap k) p v =
      Manifold.quatFrame (tubeMap k p) a := by
  apply Manifold.injective_mvfderiv_coe_sphere_three (tubeMap k p)
  change mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    EuclideanSpace ℝ (Fin 4)) (tubeMap k p) _ = mvfderiv (𝓡 3) (Subtype.val :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (tubeMap k p) _
  rw [mvfderiv_coe_mfderiv_tubeMap, Manifold.mvfderiv_coe_quatFrame, h]
  rfl

/-- The derivative of a map of `ℝ × ℂ` into `ℝ⁴` in a direction `v`, from the derivatives of
its coordinates along the line of direction `v`. -/
theorem fderiv_eq_of_forall_hasDerivAt {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} {p v : ℝ × ℂ}
    (hF : DifferentiableAt ℝ F p) {X : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ i, HasDerivAt (fun s : ℝ => F (p + s • v) i) (X i) 0) : fderiv ℝ F p v = X := by
  ext i
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hF.hasFDerivAt
  have h3 := h2.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact HasDerivAt.unique h3 (h i)

/-- The twisted coordinate of the tube twisted `-1` times. -/
theorem twist_neg_one (t : ℝ) (w : ℂ) :
    twist (-1) (t, w) = ⟨Real.cos t * w.re + Real.sin t * w.im,
      Real.cos t * w.im - Real.sin t * w.re⟩ := by
  have h : (((-1 : ℤ) : ℂ) * ((t : ℝ) : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold twist
  simp only [h]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg]
    ring
  · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg]
    ring

/-- Along the circle coordinate the tube twisted `-1` times moves as under right multiplication
by the quaternions `e^{it}`: the derivative in the direction `(1, 0)` is the product of the
point with the quaternion `i`. -/
theorem fderiv_tubeFun_neg_one_fst (p : ℝ × ℂ) :
    fderiv ℝ (tubeFun (-1)) p (1, 0) =
      Manifold.quatMul (tubeFun (-1) p) (EuclideanSpace.single 0 1) := by
  obtain ⟨t, w⟩ := p
  have hF : DifferentiableAt ℝ (tubeFun (-1)) (t, w) :=
    ((contDiff_tubeFun (-1)).differentiable (by simp)) _
  have hline : ∀ s : ℝ, ((t, w) : ℝ × ℂ) + s • ((1, 0) : ℝ × ℂ) = (t + s, w) := fun s => by
    simp
  have hρ : ∀ s : ℝ, rho (t + s, w) = rho (t, w) := fun s => rfl
  have hc : HasDerivAt (fun s : ℝ => Real.cos (t + s)) (-Real.sin t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (t + s)) (Real.cos t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).sin
  have e0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0 = 1 := by simp
  have e1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 1 = 0 := by simp
  have e2 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 2 = 0 := by simp
  refine fderiv_eq_of_forall_hasDerivAt hF fun i => ?_
  simp only [hline]
  fin_cases i
  · change HasDerivAt (fun s : ℝ => tubeFun (-1) (t + s, w) 0)
      (Manifold.quatMul (tubeFun (-1) (t, w)) (EuclideanSpace.single 0 1) 0) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_zero, hρ]
    exact (hc.const_mul (rho (t, w))⁻¹).congr_deriv (by rw [e0, e1, e2]; ring)
  · change HasDerivAt (fun s : ℝ => tubeFun (-1) (t + s, w) 1)
      (Manifold.quatMul (tubeFun (-1) (t, w)) (EuclideanSpace.single 0 1) 1) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_one, hρ]
    exact (hs.const_mul (rho (t, w))⁻¹).congr_deriv (by rw [e0, e1, e2]; ring)
  · change HasDerivAt (fun s : ℝ => tubeFun (-1) (t + s, w) 2)
      (Manifold.quatMul (tubeFun (-1) (t, w)) (EuclideanSpace.single 0 1) 2) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_two, hρ, twist_neg_one]
    exact (((hc.mul_const w.re).add (hs.mul_const w.im)).const_mul (rho (t, w))⁻¹).congr_deriv
      (by rw [e0, e1, e2]; ring)
  · change HasDerivAt (fun s : ℝ => tubeFun (-1) (t + s, w) 3)
      (Manifold.quatMul (tubeFun (-1) (t, w)) (EuclideanSpace.single 0 1) 3) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_three, hρ, twist_neg_one]
    exact (((hc.mul_const w.im).sub (hs.mul_const w.re)).const_mul (rho (t, w))⁻¹).congr_deriv
      (by rw [e0, e1, e2]; ring)

/-- The coefficients in the quaternion frame of the radial field of the tubes of the great
circle: for the point `y = (z₁, z₂)` of `ℂ² = ℝ⁴` they are `(0, Re (z₂ z̄₁), Im (z₂ z̄₁))`. -/
def radialCoeff (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, y 2 * y 0 + y 3 * y 1, y 3 * y 0 - y 2 * y 1]

/-- The derivative of a twisted tube of the great circle in the radial direction `(0, w)` of the
disc, at the point `(t, w)`, is the product of the point with the imaginary quaternion of
coefficients `Knot.SphereTube.radialCoeff`. -/
theorem fderiv_tubeFun_radial (k : ℤ) (p : ℝ × ℂ) :
    fderiv ℝ (tubeFun k) p (0, p.2) =
      Manifold.quatMul (tubeFun k p) (radialCoeff (tubeFun k p)) := by
  obtain ⟨t, w⟩ := p
  have hF : DifferentiableAt ℝ (tubeFun k) (t, w) :=
    ((contDiff_tubeFun k).differentiable (by simp)) _
  have hline : ∀ s : ℝ, ((t, w) : ℝ × ℂ) + s • ((0, w) : ℝ × ℂ) = (t, ((1 + s : ℝ) : ℂ) * w) :=
    fun s => by
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
      push_cast
      ring
  have hT : ∀ s : ℝ, twist k (t, ((1 + s : ℝ) : ℂ) * w) = ((1 + s : ℝ) : ℂ) * twist k (t, w) :=
    fun s => by
      unfold twist
      ring
  have hρ : ∀ s : ℝ, rho (t, ((1 + s : ℝ) : ℂ) * w) = Real.sqrt (1 + (1 + s) ^ 2 * ‖w‖ ^ 2) :=
    fun s => by
      unfold rho
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  set R : ℝ := ‖w‖ ^ 2 with hR
  set ρ : ℝ := rho (t, w) with hρ0
  have hρpos : 0 < ρ := rho_pos (t, w)
  have hρsq : ρ ^ 2 = 1 + R := rho_sq (t, w)
  have hρ' : Real.sqrt (1 + (1 + (0 : ℝ)) ^ 2 * R) = ρ := by
    rw [hρ0, rho]
    simp [hR]
  have hq : HasDerivAt (fun s : ℝ => 1 + (1 + s) ^ 2 * R) (2 * R) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 := ((h1.pow 2).mul_const R).const_add 1
    exact h2.congr_deriv (by simp)
  have hg : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + (1 + s) ^ 2 * R))⁻¹)
      (-(R * ρ⁻¹ ^ 3)) 0 := by
    have h1 := hq.sqrt (by rw [show (1 : ℝ) + (1 + 0) ^ 2 * R = 1 + R by ring]; positivity)
    have h2 := h1.inv (by rw [hρ']; exact hρpos.ne')
    refine h2.congr_deriv ?_
    rw [hρ']
    field_simp
  have hone : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
  have hTsq : (twist k (t, w)).re ^ 2 + (twist k (t, w)).im ^ 2 = R :=
    twist_re_sq_add_im_sq k (t, w)
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hu : ρ⁻¹ ^ 2 * (1 + R) = 1 := by
    rw [← hρsq]
    field_simp
  refine fderiv_eq_of_forall_hasDerivAt hF fun i => ?_
  simp only [hline]
  fin_cases i
  · change HasDerivAt (fun s : ℝ => tubeFun k (t, ((1 + s : ℝ) : ℂ) * w) 0)
      (Manifold.quatMul (tubeFun k (t, w)) (radialCoeff (tubeFun k (t, w))) 0) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_zero, hρ, radialCoeff]
    refine (hg.mul_const (Real.cos t)).congr_deriv ?_
    simp only [← hρ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (ρ⁻¹ ^ 3 * Real.cos t) * hTsq
  · change HasDerivAt (fun s : ℝ => tubeFun k (t, ((1 + s : ℝ) : ℂ) * w) 1)
      (Manifold.quatMul (tubeFun k (t, w)) (radialCoeff (tubeFun k (t, w))) 1) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_one, hρ, radialCoeff]
    refine (hg.mul_const (Real.sin t)).congr_deriv ?_
    simp only [← hρ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (ρ⁻¹ ^ 3 * Real.sin t) * hTsq
  · change HasDerivAt (fun s : ℝ => tubeFun k (t, ((1 + s : ℝ) : ℂ) * w) 2)
      (Manifold.quatMul (tubeFun k (t, w)) (radialCoeff (tubeFun k (t, w))) 2) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_two, hρ, hT, radialCoeff, Complex.re_ofReal_mul]
    refine (hg.mul (hone.mul_const (twist k (t, w)).re)).congr_deriv ?_
    simp only [← hρ0, hρ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-(ρ⁻¹ * (twist k (t, w)).re)) * hu +
      (-(ρ⁻¹ ^ 3 * (twist k (t, w)).re)) * hcs
  · change HasDerivAt (fun s : ℝ => tubeFun k (t, ((1 + s : ℝ) : ℂ) * w) 3)
      (Manifold.quatMul (tubeFun k (t, w)) (radialCoeff (tubeFun k (t, w))) 3) 0
    simp only [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three,
      Manifold.quatMul_apply_three, hρ, hT, radialCoeff, Complex.im_ofReal_mul]
    refine (hg.mul (hone.mul_const (twist k (t, w)).im)).congr_deriv ?_
    simp only [← hρ0, hρ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-(ρ⁻¹ * (twist k (t, w)).im)) * hu +
      (-(ρ⁻¹ ^ 3 * (twist k (t, w)).im)) * hcs

/-- The differential of the tube twisted `-1` times in the direction `(a, b w)`, at the point
`(t, w)`, for real numbers `a` and `b`: its coordinates in the quaternion frame are
`a (1, 0, 0) + b (0, Re (z₂ z̄₁), Im (z₂ z̄₁))`. -/
theorem mfderiv_tubeMap_neg_one (p : ℝ × ℂ) (a b : ℝ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) p (a, (b : ℂ) * p.2) =
      Manifold.quatFrame (tubeMap (-1) p)
        (a • EuclideanSpace.single 0 1 + b • radialCoeff (tubeFun (-1) p)) := by
  have hv : ((a, (b : ℂ) * p.2) : ℝ × ℂ) = a • ((1, 0) : ℝ × ℂ) + b • ((0, p.2) : ℝ × ℂ) := by
    refine Prod.ext (by simp) ?_
    simp [Complex.real_smul]
  have h1 := mfderiv_tubeMap_eq_quatFrame (-1) p (1, 0) _ (fderiv_tubeFun_neg_one_fst p)
  have h2 := mfderiv_tubeMap_eq_quatFrame (-1) p (0, p.2) _ (fderiv_tubeFun_radial (-1) p)
  rw [hv, map_add (Manifold.quatFrame (tubeMap (-1) p)), map_smul, map_smul, ← h1, ← h2]
  exact ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) p).map_add _ _).trans
    (congrArg₂ (· + ·) ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) p).map_smul _ _)
      ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) p).map_smul _ _))

/-- The sum of the squares of the last two coordinates of a point of a tube of the great
circle. -/
theorem tubeFun_two_sq_add_three_sq (k : ℤ) (p : ℝ × ℂ) :
    tubeFun k p 2 ^ 2 + tubeFun k p 3 ^ 2 = ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) := by
  have h := twist_re_sq_add_im_sq k p
  have hρ := rho_sq p
  have hpos := rho_pos p
  rw [tubeFun_apply_two, tubeFun_apply_three, ← hρ, ← h]
  field_simp

/-- The modulus of the disc coordinate of a point of the solid torus of the tubes of the great
circle, as a continuous function on `ℝ⁴`: at the point `(t, w)` of a tube, with `‖w‖ ≤ 1`, it
is `‖w‖`. -/
def discRadius (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt ((y 2 ^ 2 + y 3 ^ 2) / max (1 - (y 2 ^ 2 + y 3 ^ 2)) (1 / 2))

/-- The function `Knot.SphereTube.discRadius` is continuous. -/
theorem continuous_discRadius : Continuous discRadius := by
  unfold discRadius
  refine Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) fun y => ?_)
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

/-- On the solid torus of a tube of the great circle, `Knot.SphereTube.discRadius` is the
modulus of the disc coordinate. -/
theorem discRadius_tubeFun (k : ℤ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    discRadius (tubeFun k p) = ‖p.2‖ := by
  have h0 : (0 : ℝ) ≤ ‖p.2‖ := norm_nonneg _
  have h1 : ‖p.2‖ ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 : ℝ) - ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) = 1 / (1 + ‖p.2‖ ^ 2) := by
    field_simp
    ring
  have h3 : (1 : ℝ) / 2 ≤ 1 / (1 + ‖p.2‖ ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  unfold discRadius
  rw [tubeFun_two_sq_add_three_sq, h2, max_eq_left h3]
  have h4 : ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) / (1 / (1 + ‖p.2‖ ^ 2)) = ‖p.2‖ ^ 2 := by
    field_simp
  rw [h4, Real.sqrt_sq h0]

/-- The coefficients in the quaternion frame of the field `-x i` twisted along the great circle
in its tube twisted `-1` times: on the solid torus `x₂² + x₃² ≤ 1/2`, where `r` is the modulus
of the disc coordinate, they are
`cos (πr) (1, 0, 0) + (sin (πr) / r) (0, Re (z₂ z̄₁), Im (z₂ z̄₁))`, and elsewhere `(-1, 0, 0)`. -/
def twistCoeff (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  if y 2 ^ 2 + y 3 ^ 2 ≤ 1 / 2 then
    Real.cos (Real.pi * discRadius y) • EuclideanSpace.single 0 1 +
      (Real.pi * Real.sinc (Real.pi * discRadius y)) • radialCoeff y
  else -EuclideanSpace.single 0 1

/-- The function `Knot.SphereTube.radialCoeff` is continuous. -/
theorem continuous_radialCoeff : Continuous radialCoeff := by
  unfold radialCoeff
  fun_prop

/-- The coefficients of the twisted field are continuous: on the torus `x₂² + x₃² = 1/2` both
expressions are `(-1, 0, 0)`. -/
theorem continuous_twistCoeff : Continuous twistCoeff := by
  unfold twistCoeff
  refine Continuous.if_le ?_ continuous_const (by fun_prop) continuous_const fun y hy => ?_
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_discRadius)).smul
      continuous_const).add ((continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul continuous_discRadius))).smul continuous_radialCoeff)
  · have hr : discRadius y = 1 := by
      unfold discRadius
      rw [hy]
      norm_num
    rw [hr, mul_one, Real.cos_pi, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
    simp

/-- Outside the solid torus the coefficients of the twisted field are `(-1, 0, 0)`. -/
theorem twistCoeff_of_lt {y : EuclideanSpace ℝ (Fin 4)} (h : 1 / 2 < y 2 ^ 2 + y 3 ^ 2) :
    twistCoeff y = -EuclideanSpace.single 0 1 :=
  if_neg (not_le.2 h)

/-- On the solid torus of the tube, at the point `(t, w)` with `‖w‖ ≤ 1`, the coefficients of
the twisted field are `cos (π‖w‖) (1, 0, 0) + (sin (π‖w‖) / ‖w‖) (0, Re (z₂ z̄₁), Im (z₂ z̄₁))`. -/
theorem twistCoeff_tubeFun (k : ℤ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    twistCoeff (tubeFun k p) = Real.cos (Real.pi * ‖p.2‖) • EuclideanSpace.single 0 1 +
      (Real.sin (Real.pi * ‖p.2‖) / ‖p.2‖) • radialCoeff (tubeFun k p) := by
  have h0 : (0 : ℝ) ≤ ‖p.2‖ := norm_nonneg _
  have h1 : ‖p.2‖ ^ 2 ≤ 1 := by nlinarith
  have hle : tubeFun k p 2 ^ 2 + tubeFun k p 3 ^ 2 ≤ 1 / 2 := by
    rw [tubeFun_two_sq_add_three_sq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold twistCoeff
  rw [if_pos hle, discRadius_tubeFun k hp]
  congr 1
  by_cases hw : ‖p.2‖ = 0
  · have hs : radialCoeff (tubeFun k p) = 0 := by
      have h23 := tubeFun_two_sq_add_three_sq k p
      rw [hw] at h23
      have h2 : tubeFun k p 2 = 0 := by
        nlinarith [sq_nonneg (tubeFun k p 2), sq_nonneg (tubeFun k p 3)]
      have h3 : tubeFun k p 3 = 0 := by
        nlinarith [sq_nonneg (tubeFun k p 2), sq_nonneg (tubeFun k p 3)]
      unfold radialCoeff
      rw [h2, h3]
      ext i
      fin_cases i <;> simp
    rw [hs, smul_zero, smul_zero]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hw)]
    congr 1
    field_simp

/-- The solid torus of a twisted tube of the great circle is the set `x₂² + x₃² ≤ 1/2`. -/
theorem mem_closedTube_tube_iff (k : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (tube k).closedTube ↔ x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2 := by
  rw [Knot.Tube.closedTube_eq, Surgery.Unknot.openTube_tube, Surgery.Unknot.openTube_tube_zero]
  simp only [Surgery.Unknot.boundaryTorus_tube, Surgery.Unknot.boundaryTorus_tube_zero,
    iUnion_const, mem_union, mem_ofPred_eq]
  exact ⟨fun h => h.elim le_of_lt le_of_eq, fun h => h.lt_or_eq⟩

/-- On the tube twisted `-1` times the field `x ↦ x i` of the 3-sphere is `∂/∂θ`: the circles of
the tube are orbits of the right multiplication by the quaternions `e^{it}`. -/
theorem quatFrame_single_tubeMap (t : ℝ) (w : ℂ) :
    Manifold.quatFrame (tubeMap (-1) (t, w)) (EuclideanSpace.single 0 1) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) (t, w) (1, 0) := by
  have h := mfderiv_tubeMap_neg_one (t, w) 1 0
  have hv : (((1 : ℝ), ((0 : ℝ) : ℂ) * w) : ℝ × ℂ) = (1, 0) := by simp
  rw [hv] at h
  rw [h]
  simp

/-- On the tube twisted `-1` times the field `x ↦ -x i` of the 3-sphere is `-∂/∂θ`. -/
theorem quatFrame_neg_single_tubeMap (t : ℝ) (w : ℂ) :
    Manifold.quatFrame (tubeMap (-1) (t, w)) (-EuclideanSpace.single 0 1) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) (t, w) (-1, 0) := by
  have h := mfderiv_tubeMap_neg_one (t, w) (-1) 0
  have hv : (((-1 : ℝ), ((0 : ℝ) : ℂ) * w) : ℝ × ℂ) = (-1, 0) := by simp
  rw [hv] at h
  rw [h]
  simp

/-- On the solid torus of the tube twisted `-1` times, with `θ` the coordinate along the great
circle and `r` the radial coordinate of the discs, the field with the coefficients
`Knot.SphereTube.twistCoeff` in the quaternion frame is `cos (π|r|) ∂/∂θ + sin (π|r|) ∂/∂r`. -/
theorem quatFrame_twistCoeff_tubeMap (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Manifold.quatFrame (tubeMap (-1) (t, w)) (twistCoeff (tubeFun (-1) (t, w))) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) (t, w)
        (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := by
  rw [mfderiv_tubeMap_neg_one (t, w) (Real.cos (Real.pi * ‖w‖))
    (Real.sin (Real.pi * ‖w‖) / ‖w‖), twistCoeff_tubeFun (-1) (p := (t, w)) hw]

/-- Outside the solid torus of the tube twisted `-1` times the coefficients of the twisted field
are `(-1, 0, 0)`, those of the field `x ↦ -x i`. -/
theorem twistCoeff_of_notMem_closedTube {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ (tube (-1)).closedTube) :
    twistCoeff (x : EuclideanSpace ℝ (Fin 4)) = -EuclideanSpace.single 0 1 := by
  refine twistCoeff_of_lt ?_
  by_contra hc
  exact hx ((mem_closedTube_tube_iff (-1) x).2 (not_lt.1 hc))

/-- The coefficients of the twisted field do not vanish together at any point of the 3-sphere:
on the solid torus the field is the image of a non-zero vector under the differential of the
tube, which is injective. -/
theorem twistCoeff_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    twistCoeff (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  by_cases h : x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 ((mem_closedTube_tube_iff (-1) x).2 h)
    have hw' : ‖w‖ ≤ 1 := by simpa using hw
    intro h0
    have h0' : twistCoeff (tubeFun (-1) (t, w)) = 0 := h0
    have h1 : Manifold.quatFrame (tubeMap (-1) (t, w)) (twistCoeff (tubeFun (-1) (t, w))) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) (t, w)
          (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) :=
      quatFrame_twistCoeff_tubeMap t hw'
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap (-1)) (t, w)
        (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) = 0 := by
      rw [← h1, h0', map_zero]
    have h3 : ((Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) :
        ℝ × ℂ) = 0 := mfderiv_tubeMap_injective (-1) (t, w) (h2.trans (map_zero _).symm)
    obtain ⟨hc, hs⟩ := Prod.mk_eq_zero.1 h3
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * ‖w‖)
    rcases mul_eq_zero.1 hs with hs | hs
    · rcases div_eq_zero_iff.1 (Complex.ofReal_eq_zero.1 hs) with hs | hs
      · rw [hc, hs] at hcs
        norm_num at hcs
      · rw [hs] at hc
        simp at hc
    · rw [hs] at hc
      simp at hc
  · rw [twistCoeff_of_lt (not_le.1 h)]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
    simp at h1

end Knot.SphereTube

/-
Spherical coordinates of the sphere.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Canon.Lemmas.Bordism.SphereTorus.Defs
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Euclidean

/-!
# Spherical coordinates

The map `BordismB.SphereTorus.sphPt` of spherical coordinates `(t, s)`, colatitude `π t` and
longitude `2 π s`, is smooth and periodic in `s`; it sends `t = 0` to the north pole and `t = 1`
to the south pole, and on the strip `0 < t < 1` it is an orientation-preserving local
diffeomorphism onto the complement of the poles, injective up to the period.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB.SphereTorus

/-- The vector of `ℝ³` under the point of spherical coordinates `z = (t, s)`. -/
theorem coe_sphPt (z : EuclideanSpace ℝ (Fin 2)) :
    (sphPt z : EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.sin (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1),
        Real.sin (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1), Real.cos (Real.pi * z 0)] :=
  rfl

/-- Spherical coordinates, read in `ℝ³`, are smooth. -/
theorem contDiff_coe_sphPt :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => (sphPt z : EuclideanSpace ℝ (Fin 3)) := by
  have ha : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => Real.pi * z 0 :=
    contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0)
  have hb : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => 2 * Real.pi * z 1 :=
    contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ha.sin.mul hb.cos
  · exact ha.sin.mul hb.sin
  · exact ha.cos

/-- Spherical coordinates are smooth. -/
theorem contMDiff_sphPt : ContMDiff (𝓡 2) (𝓡 2) ∞ sphPt := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 contDiff_coe_sphPt)
    (fun z => (sphPt z).2)

/-- Spherical coordinates are periodic in the longitude. -/
theorem sphPt_eq_of_sub_eq_intCast {z w : EuclideanSpace ℝ (Fin 2)} (h0 : w 0 = z 0) (n : ℤ)
    (h1 : w 1 - z 1 = n) : sphPt w = sphPt z := by
  have hw : 2 * Real.pi * w 1 = 2 * Real.pi * z 1 + n * (2 * Real.pi) := by
    rw [← h1]
    ring
  apply Subtype.ext
  rw [coe_sphPt, coe_sphPt, h0, hw, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Colatitude `0` is the north pole. -/
theorem sphPt_of_fst_eq_zero {z : EuclideanSpace ℝ (Fin 2)} (h : z 0 = 0) : sphPt z = north := by
  apply Subtype.ext
  rw [coe_sphPt, h]
  ext i
  fin_cases i <;> simp [north]

/-- Colatitude `π` is the south pole. -/
theorem sphPt_of_fst_eq_one {z : EuclideanSpace ℝ (Fin 2)} (h : z 0 = 1) : sphPt z = south := by
  apply Subtype.ext
  rw [coe_sphPt, h]
  ext i
  fin_cases i <;> simp [south]

/-- A point of colatitude strictly between `0` and `π` is not the north pole. -/
theorem sphPt_ne_north {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1) :
    sphPt z ≠ north := by
  intro h
  have h2 : Real.cos (Real.pi * z 0) = (north : EuclideanSpace ℝ (Fin 3)) 2 :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h
  have hn : (north : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp [north]
  have hlt : Real.cos (Real.pi * z 0) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
  rw [Real.cos_zero, h2, hn] at hlt
  exact lt_irrefl _ hlt

/-- A point of colatitude strictly between `0` and `π` is not the south pole. -/
theorem sphPt_ne_south {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1) :
    sphPt z ≠ south := by
  intro h
  have h2 : Real.cos (Real.pi * z 0) = (south : EuclideanSpace ℝ (Fin 3)) 2 :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h
  have hn : (south : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by simp [south]
  have hlt : Real.cos Real.pi < Real.cos (Real.pi * z 0) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by nlinarith [Real.pi_pos])
  rw [Real.cos_pi, h2, hn] at hlt
  exact lt_irrefl _ hlt

/-- On the strip `0 < t < 1`, spherical coordinates determine the colatitude, and the longitude
up to the period. -/
theorem eq_of_sphPt_eq {z w : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 < z 0) (hz1 : z 0 < 1)
    (hw0 : 0 < w 0) (hw1 : w 0 < 1) (h : sphPt z = sphPt w) :
    w 0 = z 0 ∧ ∃ n : ℤ, w 1 - z 1 = n := by
  have h2 : Real.cos (Real.pi * z 0) = Real.cos (Real.pi * w 0) :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h
  have hz : Real.pi * z 0 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hw : Real.pi * w 0 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hzw : w 0 = z 0 := (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos hz hw h2)).symm
  refine ⟨hzw, ?_⟩
  have hs : 0 < Real.sin (Real.pi * z 0) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : Real.cos (2 * Real.pi * z 1) = Real.cos (2 * Real.pi * w 1) := by
    have h3 : Real.sin (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1) =
        Real.sin (Real.pi * w 0) * Real.cos (2 * Real.pi * w 1) :=
      congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (x : EuclideanSpace ℝ (Fin 3)) 0) h
    rw [hzw] at h3
    exact mul_left_cancel₀ hs.ne' h3
  have hsn : Real.sin (2 * Real.pi * z 1) = Real.sin (2 * Real.pi * w 1) := by
    have h3 : Real.sin (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1) =
        Real.sin (Real.pi * w 0) * Real.sin (2 * Real.pi * w 1) :=
      congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (x : EuclideanSpace ℝ (Fin 3)) 1) h
    rw [hzw] at h3
    exact mul_left_cancel₀ hs.ne' h3
  have hang : ((2 * Real.pi * w 1 : ℝ) : Real.Angle) = ((2 * Real.pi * z 1 : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (by simpa using hc.symm) (by simpa using hsn.symm)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact ⟨k, mul_left_cancel₀ h2pi (by linarith)⟩

/-- Every point of the sphere other than the poles has spherical coordinates `(t, s)` with
`0 < t < 1`. -/
theorem exists_sphPt_eq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hN : x ≠ north)
    (hS : x ≠ south) : ∃ z : EuclideanSpace ℝ (Fin 2), 0 < z 0 ∧ z 0 < 1 ∧ sphPt z = x := by
  obtain ⟨v, hv⟩ := x
  have hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have h2 : ‖v‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hc1 : v 2 ≠ 1 := by
    intro hc
    apply hN
    apply Subtype.ext
    have ha : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hb : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i
    fin_cases i <;> simp [north, ha, hb, hc]
  have hc2 : v 2 ≠ -1 := by
    intro hc
    apply hS
    apply Subtype.ext
    have ha : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hb : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i
    fin_cases i <;> simp [south, ha, hb, hc]
  have hlt1 : v 2 < 1 :=
    lt_of_le_of_ne (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]) hc1
  have hlt2 : -1 < v 2 :=
    lt_of_le_of_ne (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]) (Ne.symm hc2)
  have hρ : 0 < Real.sqrt (1 - v 2 ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hζ : ‖(⟨v 0, v 1⟩ : ℂ)‖ = Real.sqrt (1 - v 2 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    linarith
  have hζ0 : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, hζ]
    exact hρ
  have e1 : Real.pi * (Real.arccos (v 2) / Real.pi) = Real.arccos (v 2) := by
    field_simp
  have e2 : 2 * Real.pi * (Complex.arg ⟨v 0, v 1⟩ / (2 * Real.pi)) = Complex.arg ⟨v 0, v 1⟩ := by
    field_simp
  refine ⟨!₂[Real.arccos (v 2) / Real.pi, Complex.arg ⟨v 0, v 1⟩ / (2 * Real.pi)], ?_, ?_, ?_⟩
  · exact div_pos (Real.arccos_pos.2 hlt1) Real.pi_pos
  · exact (div_lt_one Real.pi_pos).2 (Real.arccos_lt_pi.2 hlt2)
  · apply Subtype.ext
    ext i
    fin_cases i
    · change Real.sin (Real.pi * (Real.arccos (v 2) / Real.pi)) *
        Real.cos (2 * Real.pi * (Complex.arg ⟨v 0, v 1⟩ / (2 * Real.pi))) = v 0
      rw [e1, e2, Real.sin_arccos, Complex.cos_arg hζ0, hζ]
      field_simp
    · change Real.sin (Real.pi * (Real.arccos (v 2) / Real.pi)) *
        Real.sin (2 * Real.pi * (Complex.arg ⟨v 0, v 1⟩ / (2 * Real.pi))) = v 1
      rw [e1, e2, Real.sin_arccos, Complex.sin_arg, hζ]
      field_simp
    · change Real.cos (Real.pi * (Real.arccos (v 2) / Real.pi)) = v 2
      rw [e1, Real.cos_arccos hlt2.le hlt1.le]

/-- The derivative of spherical coordinates, read in `ℝ³`, is computed coordinate by
coordinate. -/
theorem fderiv_coe_sphPt_apply (z v : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => (sphPt y : EuclideanSpace ℝ (Fin 3))) z v i =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => (sphPt y : EuclideanSpace ℝ (Fin 3)) i) z
        v := by
  have hd : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) => (sphPt y : EuclideanSpace ℝ (Fin 3))) z :=
    contDiff_coe_sphPt.differentiable (by simp) z
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun h v).symm

/-- The derivative of spherical coordinates, read in `ℝ³`: the partial derivative in the
colatitude is `π (cos πt cos 2πs, cos πt sin 2πs, -sin πt)` and the partial derivative in the
longitude is `2π (-sin πt sin 2πs, sin πt cos 2πs, 0)`. -/
theorem fderiv_coe_sphPt (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => (sphPt y : EuclideanSpace ℝ (Fin 3))) z v =
      !₂[Real.pi * (Real.cos (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1)) * v 0 -
          2 * Real.pi * (Real.sin (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1)) * v 1,
        Real.pi * (Real.cos (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1)) * v 0 +
          2 * Real.pi * (Real.sin (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1)) * v 1,
        -(Real.pi * Real.sin (Real.pi * z 0) * v 0)] := by
  have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => Real.pi * y 0)
      (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul Real.pi
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => 2 * Real.pi * y 1)
      ((2 * Real.pi) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul (2 * Real.pi)
  ext i
  rw [fderiv_coe_sphPt_apply]
  fin_cases i
  · have h : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
        (sphPt y : EuclideanSpace ℝ (Fin 3)) 0) z = _ := (ha.sin.fun_mul hb.cos).fderiv
    refine (DFunLike.congr_fun h v).trans ?_
    simp only [Fin.isValue, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, neg_mul, mul_neg,
      Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have h : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
        (sphPt y : EuclideanSpace ℝ (Fin 3)) 1) z = _ := (ha.sin.fun_mul hb.sin).fderiv
    refine (DFunLike.congr_fun h v).trans ?_
    simp only [Fin.isValue, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · have h : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
        (sphPt y : EuclideanSpace ℝ (Fin 3)) 2) z = _ := ha.cos.fderiv
    refine (DFunLike.congr_fun h v).trans ?_
    simp only [Fin.isValue, smul_apply, PiLp.proj_apply, smul_eq_mul, neg_mul, Fin.reduceFinMk,
      Matrix.cons_val, neg_inj]
    ring

/-- On the strip `0 < t < 1`, spherical coordinates preserve orientation, from the standard
orientation of the plane to the standard orientation of the sphere. -/
theorem preservesAt_sphPt {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1) :
    (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) sphPt z := by
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (contMDiff_sphPt.mdifferentiableAt (by simp))]
  have hs : 0 < Real.sin (Real.pi * z 0) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hfam : (Fin.cons (sphPt z : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => (sphPt y : EuclideanSpace ℝ (Fin 3))) z
        (EuclideanSpace.single j (1 : ℝ)) : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      ![!₂[Real.sin (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1),
          Real.sin (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1), Real.cos (Real.pi * z 0)],
        !₂[Real.pi * (Real.cos (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1)),
          Real.pi * (Real.cos (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1)),
          -(Real.pi * Real.sin (Real.pi * z 0))],
        !₂[-(2 * Real.pi * (Real.sin (Real.pi * z 0) * Real.sin (2 * Real.pi * z 1))),
          2 * Real.pi * (Real.sin (Real.pi * z 0) * Real.cos (2 * Real.pi * z 1)), 0]] := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rfl
    · rw [Fin.cons_succ, fderiv_coe_sphPt]
      ext i
      fin_cases j <;> fin_cases i <;> simp
  have e1 := Real.sin_sq_add_cos_sq (Real.pi * z 0)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * z 1)
  rw [hfam, Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue, Module.Basis.toMatrix_apply,
    Matrix.cons_val_zero, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_neg, sub_neg_eq_add, zero_add, sub_zero,
    neg_mul, neg_neg]
  calc (0 : ℝ) < 2 * Real.pi ^ 2 * Real.sin (Real.pi * z 0) := by positivity
    _ = _ := by
      linear_combination (-(2 * Real.pi ^ 2 * Real.sin (Real.pi * z 0))) * e1 -
        (2 * Real.pi ^ 2 * Real.sin (Real.pi * z 0) *
          (Real.sin (Real.pi * z 0) ^ 2 + Real.cos (Real.pi * z 0) ^ 2)) * e2

end BordismB.SphereTorus

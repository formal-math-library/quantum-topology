/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.EulerStructure.ScalingQuotient
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Manifold.CirclePeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# A twist on the quotient of punctured space by a scaling

On `S¹ × S²`, the quotient of punctured space by a scaling, the knot `{north} × S¹` has as tube
the cone about the vertical half-axis.  The inward radial field runs against it; the twist of this
field along the knot is, as a map of the sphere to non-zero vectors, null-homotopic.

## Main results

* `ScalingQuotient.isTwistOn_ray`: the twist.
* `ScalingQuotient.winding_ray`: the circle coordinate winds once along the knot.
* `ScalingQuotient.exists_nullHomotopy_turned`: the homotopy to a constant.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric AlgebraicTopology

noncomputable section

namespace ScalingQuotient

/-- The horizontal part of a vector. -/
def horizontal (n : E3) : E3 := !₂[n 0, n 1, 0]

/-- The slope of a vector against the vertical, cut off below the height one half. -/
def slope (n : E3) : ℝ := Real.sqrt (n 0 ^ 2 + n 1 ^ 2) / max (n 2) (1 / 2)

/-- The inward radial map of the sphere. -/
def radial : C(S2, E3) := ⟨fun n => -n.1, continuous_subtype_val.neg⟩

/-- The coordinates of the radial field after the twist in the cone about the north pole. -/
def turnedFun (n : E3) : E3 :=
  if Real.sqrt (n 0 ^ 2 + n 1 ^ 2) ≤ n 2 then
    Real.cos (Real.pi * slope n) • n + (Real.pi * Real.sinc (Real.pi * slope n)) • horizontal n
  else -n

/-- A unit vector in the cone has height at least one half. -/
theorem half_le_of_mem_cone (n : S2) (h : Real.sqrt (n.1 0 ^ 2 + n.1 1 ^ 2) ≤ n.1 2) :
    1 / 2 ≤ n.1 2 := by
  have h0 : 0 ≤ n.1 2 := (Real.sqrt_nonneg _).trans h
  have h1 : n.1 0 ^ 2 + n.1 1 ^ 2 ≤ n.1 2 ^ 2 := (Real.sqrt_le_left h0).1 h
  have h2 := EuclideanSpace.norm_sq_eq n.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h2
  nlinarith

/-- The twisted map of the sphere. -/
def turned : C(S2, E3) :=
  ⟨fun n => turnedFun n.1, by
    have hmax : ∀ n : S2, max (n.1 2) (1 / 2 : ℝ) ≠ 0 := fun n =>
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
    have hs : Continuous fun n : S2 => slope n.1 := by
      unfold slope
      exact Continuous.div (by fun_prop) (by fun_prop) hmax
    have hh : Continuous fun n : S2 => horizontal n.1 := by
      unfold horizontal
      fun_prop
    refine Continuous.if_le (((Real.continuous_cos.comp (continuous_const.mul hs)).smul
      continuous_subtype_val).add ((continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul hs))).smul hh)) continuous_subtype_val.neg (by fun_prop) (by fun_prop)
      fun n hn => ?_
    have h2 := half_le_of_mem_cone n hn.le
    have hr : slope n.1 = 1 := by
      rw [slope, max_eq_left h2, hn, div_self]
      linarith
    rw [hr, mul_one, Real.cos_pi, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
    simp⟩

/-- The coordinates of the twisted map in the cone. -/
theorem turned_apply_cone (n : S2) (h : Real.sqrt (n.1 0 ^ 2 + n.1 1 ^ 2) ≤ n.1 2) :
    turned n = Real.cos (Real.pi * slope n.1) • n.1 +
      (Real.pi * Real.sinc (Real.pi * slope n.1)) • horizontal n.1 :=
  if_pos h

/-- The twisted map has no zeros, and at the poles it points up. -/
theorem turned_ne_zero (n : S2) :
    turned n ≠ 0 ∧ (n.1 0 = 0 → n.1 1 = 0 → 0 < turned n 2) := by
  have hn := ne_zero_of_mem_unit_sphere n
  by_cases h : Real.sqrt (n.1 0 ^ 2 + n.1 1 ^ 2) ≤ n.1 2
  · have h2 := half_le_of_mem_cone n h
    rw [turned_apply_cone n h]
    refine ⟨fun e => ?_, fun h0 h1 => ?_⟩
    · have ez := congrArg (fun v : E3 => v 2) e
      simp [horizontal] at ez
      have hc : Real.cos (Real.pi * slope n.1) = 0 := ez.resolve_right fun h' => by linarith
      have hne : Real.pi * slope n.1 ≠ 0 := fun h' => by simp [h'] at hc
      have hs : Real.sinc (Real.pi * slope n.1) ≠ 0 := by
        rw [Real.sinc_of_ne_zero hne]
        refine div_ne_zero (fun hs => ?_) hne
        simpa [hc, hs] using Real.sin_sq_add_cos_sq (Real.pi * slope n.1)
      rw [hc, zero_smul, zero_add, smul_eq_zero] at e
      have eh := e.resolve_left (mul_ne_zero Real.pi_ne_zero hs)
      have e0 := congrArg (fun v : E3 => v 0) eh
      have e1 := congrArg (fun v : E3 => v 1) eh
      simp [horizontal] at e0 e1
      simp [slope, e0, e1] at hne
    · have hr : slope n.1 = 0 := by simp [slope, h0, h1]
      simp [hr, horizontal]
      linarith
  · have hf : turned n = -n.1 := if_neg h
    rw [hf]
    refine ⟨neg_ne_zero.2 hn, fun h0 h1 => ?_⟩
    rw [h0, h1] at h
    simp at h
    simpa using h

/-- The twisted map is horizontal along the horizontal part of its argument. -/
theorem exists_turned_horizontal (n : S2) :
    ∃ a : ℝ, turned n 0 = a * n.1 0 ∧ turned n 1 = a * n.1 1 := by
  show ∃ a : ℝ, turnedFun n.1 0 = a * n.1 0 ∧ turnedFun n.1 1 = a * n.1 1
  unfold turnedFun
  split_ifs
  · exact ⟨Real.cos (Real.pi * slope n.1) + Real.pi * Real.sinc (Real.pi * slope n.1),
      by simp [horizontal]; ring, by simp [horizontal]; ring⟩
  · exact ⟨-1, by simp, by simp⟩

/-- The twisted map is homotopic to a constant through maps without zeros. -/
theorem exists_nullHomotopy_turned :
    ∃ H : C(ℝ × S2, E3), (∀ t ∈ Icc (0 : ℝ) 1, ∀ n, H (t, n) ≠ 0) ∧ (∀ n, H (1, n) = turned n) ∧
      ∀ n, H (0, n) = EuclideanSpace.single 2 1 := by
  refine ⟨⟨fun p => p.1 • turned p.2 + (1 - p.1) • EuclideanSpace.single 2 1 +
    (p.1 * (1 - p.1)) • !₂[-p.2.1 1, p.2.1 0, 0], by fun_prop⟩, fun t ht n h => ?_,
    fun n => by simp, fun n => by simp⟩
  obtain ⟨a, ha0, ha1⟩ := exists_turned_horizontal n
  have e0 := congrArg (fun v : E3 => v 0) h
  have e1 := congrArg (fun v : E3 => v 1) h
  have e2 := congrArg (fun v : E3 => v 2) h
  simp [ha0, ha1] at e0 e1 e2
  have hb : (t * (1 - t)) * (n.1 0 ^ 2 + n.1 1 ^ 2) = 0 := by
    linear_combination n.1 0 * e1 - n.1 1 * e0
  rcases mul_eq_zero.1 hb with hb | hb
  · rcases mul_eq_zero.1 hb with rfl | hb
    · simp at e2
    · obtain rfl : t = 1 := by linarith
      refine (turned_ne_zero n).1 (PiLp.ext fun i => ?_)
      fin_cases i <;> simp_all
  · have h0 : n.1 0 = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
    have h1 : n.1 1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
    have hp := (turned_ne_zero n).2 h0 h1
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp at e2
    · nlinarith [mul_pos ht0 hp, ht.2]

/-- The field with the coordinates `A`. -/
def fieldOf (A : C(S2, E3)) (z : Space) : TangentSpace (𝓡 3) z := vector z (A (axis z))

/-- A map without zeros gives a relative vector field. -/
theorem isRelativeVectorField_fieldOf {A : C(S2, E3)} (hA : ∀ n, A n ≠ 0) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (fieldOf A) := by
  refine ⟨continuous_vector.comp (continuous_id.prodMk (A.continuous.comp continuous_snd)),
    fun z h => hA (axis z) ?_, fun z hz => ?_⟩
  · have h' := congrArg (coord (z := z)) h
    rw [fieldOf, coord_vector] at h'
    exact h'.trans (smul_zero (A := E3) (‖lift z‖⁻¹))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
    exact absurd hz (notMem_empty z)

/-- The radial map has no zeros. -/
theorem radial_ne_zero (n : S2) : radial n ≠ 0 := neg_ne_zero.2 (ne_zero_of_mem_unit_sphere n)

/-- The class of the radial field. -/
def radialClass : SmoothEulerStructure (𝓡 3) Space :=
  SmoothEulerStructure.mk _ (isRelativeVectorField_fieldOf radial_ne_zero)

/-- The class of the twisted field. -/
def turnedClass : SmoothEulerStructure (𝓡 3) Space :=
  SmoothEulerStructure.mk _ (isRelativeVectorField_fieldOf fun n => (turned_ne_zero n).1)

/-! ### The knot -/

/-- The inclusion of the horizontal plane. -/
def plane : ℂ →L[ℝ] E3 :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The coordinates of a horizontal vector. -/
theorem plane_apply (w : ℂ) : plane w = !₂[w.re, w.im, 0] := by
  ext i
  fin_cases i <;> simp [plane]

/-- The point of the cone with the parameters `(t, w)`. -/
def conePoint (p : ℝ × ℂ) : E3 := Real.exp p.1 • (plane p.2 + EuclideanSpace.single 2 1)

/-- Its coordinates. -/
theorem conePoint_apply (p : ℝ × ℂ) :
    conePoint p = !₂[Real.exp p.1 * p.2.re, Real.exp p.1 * p.2.im, Real.exp p.1] := by
  ext i
  fin_cases i <;> simp [conePoint, plane_apply]

/-- It is not the origin. -/
theorem conePoint_ne_zero (p : ℝ × ℂ) : conePoint p ≠ 0 := fun h => by
  have h2 := congrArg (fun v : E3 => v 2) h
  simp [conePoint_apply] at h2

/-- Its differential. -/
def coneDeriv (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (conePoint p) +
    Real.exp p.1 • plane.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The differential of the cone. -/
theorem hasFDerivAt_conePoint (p : ℝ × ℂ) : HasFDerivAt conePoint (coneDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => Real.exp q.1)
      (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => plane q.2 + EuclideanSpace.single 2 1)
      (plane.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (plane.hasFDerivAt.comp p hasFDerivAt_snd).add_const _
  refine (h1.smul h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [coneDeriv, conePoint, smul_smul, mul_comm, add_comm]

/-- The tube about the vertical half-axis. -/
def coneMap (p : ℝ × ℂ) : Space := proj (conePoint p)

/-- The differential of the tube, in coordinates. -/
theorem coord_mfderiv_coneMap (p v : ℝ × ℂ) :
    coord (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coneMap p v) = ‖conePoint p‖⁻¹ • coneDeriv p v := by
  have h := (hasMFDerivAt_proj (conePoint_ne_zero p)).comp p
    (hasFDerivAt_conePoint p).hasMFDerivAt
  rw [show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coneMap p = _ from h.mfderiv]
  exact (congrArg coord (DFunLike.congr_fun (hasMFDerivAt_proj (conePoint_ne_zero p)).mfderiv
    (coneDeriv p v)).symm).trans (coord_mfderiv_proj (conePoint_ne_zero p) _)

/-- The tube is smooth. -/
theorem contMDiff_coneMap : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ coneMap := fun p =>
  (contMDiffAt_proj (conePoint_ne_zero p)).comp p
    (ContDiff.contMDiff (by unfold conePoint; fun_prop)).contMDiffAt

/-- The differential of the tube is injective. -/
theorem mfderiv_coneMap_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coneMap p) := by
  intro (v : ℝ × ℂ) (v' : ℝ × ℂ) h
  have h' : ‖conePoint p‖⁻¹ • coneDeriv p v = ‖conePoint p‖⁻¹ • coneDeriv p v' :=
    (coord_mfderiv_coneMap p v).symm.trans
      ((congrArg coord h).trans (coord_mfderiv_coneMap p v'))
  have h0 := smul_right_injective E3
    (inv_ne_zero (norm_ne_zero_iff.2 (conePoint_ne_zero p))) h'
  have e2 := congrArg (fun x : E3 => x 2) h0
  have e0 := congrArg (fun x : E3 => x 0) h0
  have e1 := congrArg (fun x : E3 => x 1) h0
  simp [coneDeriv, conePoint_apply, plane_apply] at e0 e1 e2
  rw [e2] at e0 e1
  refine Prod.ext e2 (Complex.ext ?_ ?_)
  · simpa using e0
  · simpa using e1

/-- Turning once around scales the point of the cone. -/
theorem coneMap_add (t : ℝ) (w : ℂ) : coneMap (t + 2 * Real.pi, w) = coneMap (t, w) := by
  have h : conePoint (t + 2 * Real.pi, w) =
      Real.exp (2 * Real.pi) • conePoint (t, w) := by
    simp [conePoint, Real.exp_add, smul_smul, mul_comm]
  have hy := conePoint_ne_zero (t, w)
  rw [coneMap, coneMap, h]
  conv_lhs => rw [← exp_log_smul_direction hy, smul_smul, ← Real.exp_add, proj_exp_smul]
  conv_rhs => rw [← exp_log_smul_direction hy, proj_exp_smul]
  rw [add_comm, Circle.periodic_exp]

/-- The tube is injective up to the period. -/
theorem coneMap_injective {s t : ℝ} {w w' : ℂ} (h : coneMap (s, w) = coneMap (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨k, hk, hd⟩ := exists_int_of_proj_eq h.symm
  have hs := exp_log_smul_direction (conePoint_ne_zero (s, w))
  rw [hd, hk, Real.exp_add, mul_comm, ← smul_smul,
    exp_log_smul_direction (conePoint_ne_zero (t, w'))] at hs
  have e2 := congrArg (fun x : E3 => x 2) hs
  have e0 := congrArg (fun x : E3 => x 0) hs
  have e1 := congrArg (fun x : E3 => x 1) hs
  simp [conePoint_apply] at e0 e1 e2
  refine ⟨Complex.ext (mul_left_cancel₀ (Real.exp_pos s).ne' ?_)
    (mul_left_cancel₀ (Real.exp_pos s).ne' ?_), k, ?_⟩
  · linear_combination -e0 + w'.re * e2
  · linear_combination -e1 + w'.im * e2
  · rw [← Real.exp_add] at e2
    linarith [Real.exp_injective e2]

/-- The knot over the north pole. -/
def ray : Knot.Link (𝓡 3) Space 1 where
  toFun _ t := coneMap (t, 0)
  contMDiff' _ := contMDiff_coneMap.comp (ContDiff.contMDiff (contDiff_id.prodMk contDiff_const))
  periodic' _ t := coneMap_add t 0
  mfderiv_ne_zero' _ t h := by
    have hc := HasMFDerivAt.comp t
      ((contMDiff_coneMap (t, 0)).mdifferentiableAt (by simp)).hasMFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))).hasFDerivAt.hasMFDerivAt
    have h1 := DFunLike.congr_fun (hc.mfderiv.symm.trans h) (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coneMap (t, 0) ((1 : ℝ), (0 : ℂ)) = 0 :=
      (congrArg _ (one_smul ℝ ((1 : ℝ), (0 : ℂ))).symm).trans h1
    have h3 := mfderiv_coneMap_injective (t, 0) (h2.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h3)
  injective' i j s t h := ⟨Subsingleton.elim i j, (coneMap_injective h).2⟩

/-- The tube of the knot. -/
def rayTube : Knot.Tube ray where
  toFun _ := coneMap
  contMDiff' _ := by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact contMDiff_coneMap
  periodic' _ := coneMap_add
  mfderiv_injective' _ p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_coneMap_injective p
  injective' i j _ _ _ _ h := ⟨Subsingleton.elim i j, coneMap_injective h⟩
  core' _ _ := rfl

/-- The direction of a point of the cone. -/
theorem axis_coneMap (p : ℝ × ℂ) : (axis (coneMap p)).1 = ‖conePoint p‖⁻¹ • conePoint p := by
  show (direction (conePoint p)).1 = _
  rw [direction, dif_neg (conePoint_ne_zero p)]

/-- **The twist.**  The twisted field is the radial field twisted along the knot. -/
theorem isTwistOn_ray :
    Manifold3.IsChargeStructure.IsTwistOn univ rayTube (fieldOf radial) (fieldOf turned) := by
  refine ⟨by simp, fun t w hw => ?_, fun z _ hz => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    show fieldOf radial (coneMap (t, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coneMap (t, w) (-1, 0) ∧
      fieldOf turned (coneMap (t, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coneMap (t, w)
        (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)
    set y := conePoint (t, w) with hy
    set n := axis (coneMap (t, w))
    have hn : n.1 = ‖y‖⁻¹ • y := axis_coneMap _
    have hyp : 0 < ‖y‖ := norm_pos_iff.2 (conePoint_ne_zero _)
    have hsq : Real.sqrt (n.1 0 ^ 2 + n.1 1 ^ 2) = ‖y‖⁻¹ * Real.exp t * ‖w‖ := by
      set c := ‖y‖⁻¹ with hc
      rw [hn, hy, conePoint_apply, ← Real.sqrt_sq (x := c * Real.exp t * ‖w‖)
        (by positivity), mul_pow, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring_nf
    have h2 : n.1 2 = ‖y‖⁻¹ * Real.exp t := by simp [hn, hy, conePoint_apply]
    have hcone : Real.sqrt (n.1 0 ^ 2 + n.1 1 ^ 2) ≤ n.1 2 := by
      rw [hsq, h2]
      exact mul_le_of_le_one_right (by positivity) hw
    have hr : slope n.1 = ‖w‖ := by
      rw [slope, max_eq_left (half_le_of_mem_cone n hcone), hsq, h2]
      field_simp [hyp.ne', (Real.exp_pos t).ne']
    constructor
    · refine (congrArg (vector _) ?_).trans (vector_coord _)
      rw [coord_mfderiv_coneMap]
      show -n.1 = _
      rw [hn]
      simp [coneDeriv, hy]
    · refine (congrArg (vector _) ?_).trans (vector_coord _)
      rw [coord_mfderiv_coneMap, turned_apply_cone n hcone, hr, hn]
      have hs : (Real.pi * Real.sinc (Real.pi * ‖w‖)) • (Real.exp t • plane w) =
          Real.exp t • plane (((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := by
        rw [← Complex.real_smul, map_smul]
        rcases eq_or_ne ‖w‖ 0 with h0 | h0
        · simp [norm_eq_zero.1 h0]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h0)]
          simp only [smul_smul]
          congr 1
          field_simp [Real.pi_ne_zero, h0]
      have hh : horizontal (‖y‖⁻¹ • y) = ‖y‖⁻¹ • (Real.exp t • plane w) := by
        ext i
        fin_cases i <;> simp [horizontal, hy, conePoint_apply, plane_apply]
      rw [hh, smul_comm (Real.pi * Real.sinc _) ‖y‖⁻¹, hs]
      simp [coneDeriv, ← hy, smul_add, smul_comm (Real.cos (Real.pi * ‖w‖))]
  · refine congrArg (vector z) (if_neg fun hcone => hz (mem_iUnion.2 ⟨0, ?_⟩))
    set n := axis z with hn
    have h2 := half_le_of_mem_cone n hcone
    have h0 : 0 < n.1 2 := lt_of_lt_of_le one_half_pos h2
    refine ⟨(Complex.arg (angle z : ℂ) + Real.log (n.1 2),
      ((n.1 0 / n.1 2 : ℝ) : ℂ) + ((n.1 1 / n.1 2 : ℝ) : ℂ) * Complex.I),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_add_mul_I, div_pow, div_pow,
        ← add_div, div_le_one (by positivity)]
      exact (Real.sqrt_le_left h0.le).1 hcone
    · show proj (conePoint _) = z
      have h : conePoint (Complex.arg (angle z : ℂ) + Real.log (n.1 2),
          ((n.1 0 / n.1 2 : ℝ) : ℂ) + ((n.1 1 / n.1 2 : ℝ) : ℂ) * Complex.I) = lift z := by
        rw [conePoint_apply, lift, ← hn]
        ext i
        fin_cases i <;> simp [Real.exp_add, Real.exp_log h0] <;> field_simp [h0.ne']
      rw [h, proj_lift]

/-- The circle coordinate has a winding homomorphism. -/
theorem exists_winding :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ,
      IsWindingHom (fun z => (angle z : ℂ)) α := by
  obtain ⟨β, hβ, -⟩ := Manifold.exists_windingHom_circle_coe
  have h : IsWindingHom (fun x : Circle => (x : ℂ)) β :=
    ⟨continuous_subtype_val, fun x => Circle.norm_coe x, hβ⟩
  exact ⟨_, h.comp_continuousMap ⟨angle, continuous_fst⟩⟩

/-- The knot as a singular simplex. -/
def raySimplex : C(stdSimplex ℝ (Fin 2), Space) :=
  ⟨fun x => coneMap (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0), contMDiff_coneMap.continuous.comp
    ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).prodMk
      continuous_const)⟩

/-- The circle coordinate winds once along the knot. -/
theorem winding_ray {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ}
    (hα : IsWindingHom (fun z => (angle z : ℂ)) α) :
    α (cycleClass ℤ (singularChainComplexB ℤ Space) 1
      (singularChainComplexB.ofSimplex ℤ 1 raySimplex)) = 1 := by
  have h := hα.2.2 raySimplex ⟨fun x => (x : Fin 2 → ℝ) 1,
    (continuous_apply 1).comp continuous_subtype_val⟩ ?_ fun s => ?_
  · simp at h
    exact_mod_cast h
  · show coneMap (_, 0) = coneMap (_, 0)
    simp
    simpa using (coneMap_add 0 0).symm
  · show ((angle (proj (conePoint (_, 0))) : Circle) : ℂ) = _
    have h0 : conePoint (2 * Real.pi * (s : Fin 2 → ℝ) 1, 0) =
        Real.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1) • north.1 := by
      simp [conePoint, north]
    rw [h0, proj_exp_smul]
    show ((Circle.exp _ : Circle) : ℂ) = _
    rw [Circle.coe_exp]
    push_cast
    rfl

end ScalingQuotient

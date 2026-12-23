import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Integral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Zooming in at a nondegenerate critical point

For a family of functions smooth along the fibres with a critical point at the origin, the
rescaled functions `s⁻² (f (s y) - f 0)` extend over `s = 0` by half the second derivative, and
are smooth along the fibres in all of `y`, the parameter and `s`.  When the origin is the only
critical point and is nondegenerate, it is so for each rescaled function, with the same second
derivative.  This deforms a site of one critical point to its quadratic model, so no normal
coordinates are needed.

## Main definitions

* `CobordismLow.DimensionTwo.zoom`: the rescaled family.

## Main results

* `CobordismLow.DimensionTwo.isSmoothAlongFibres_zoom_of_mem`, `isSmoothAlongFibres_zoom`
* `CobordismLow.DimensionTwo.sq_mul_zoom_of_mem`, `sq_mul_zoom`, `zoom_zero`
* `CobordismLow.DimensionTwo.fibreDeriv_fibreDeriv_zoom_origin`
-/

open Canon.Bordism MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [TopologicalSpace P]
  {f : E × P → ℝ}

/-- The family rescaled about the origin: the remainder of Taylor's formula of second order,
divided by the square of the scale. -/
def zoom (f : E × P → ℝ) (q : E × (P × ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) * fibreDeriv (fibreDeriv f) ((q.2.2 * u) • q.1, q.2.1) q.1 q.1

/-- The rescaled family is smooth along the fibres where the rescaled segment lies in the
domain. -/
theorem isSmoothAlongFibres_zoom_of_mem {D : Set (E × P)} (hD : IsOpen D)
    (hf : IsSmoothAlongFibres f D) (hstar : ∀ q ∈ D, ∀ u ∈ Icc (0 : ℝ) 1, (u • q.1, q.2) ∈ D) :
    IsSmoothAlongFibres (zoom f) {q | (q.2.2 • q.1, q.2.1) ∈ D} := by
  have hH : IsSmoothAlongFibres (fibreDeriv (fibreDeriv f)) D :=
    (hf.fibreDeriv hD).fibreDeriv hD
  have hs : IsSmoothAlongFibres (fun q : E × ((P × ℝ) × ℝ) ↦ (q.2.1.2 * q.2.2) • q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : E × ℝ ↦ z.2 • z.1)
      (contDiff_snd.smul contDiff_fst)
      (by fun_prop : Continuous fun r : (P × ℝ) × ℝ ↦ r.1.2 * r.2) univ
  set V : Set (E × ((P × ℝ) × ℝ)) := {q | ((q.2.1.2 * q.2.2) • q.1, q.2.1.1) ∈ D}
  have hV : IsOpen V := hD.preimage (by fun_prop)
  have hD' : IsOpen {z : E × ((P × ℝ) × ℝ) | (z.1, z.2.1.1) ∈ D} := hD.preimage (by fun_prop)
  have hH'' : IsSmoothAlongFibres
      (fun q : E × ((P × ℝ) × ℝ) ↦
        fibreDeriv (fibreDeriv f) ((q.2.1.2 * q.2.2) • q.1, q.2.1.1)) V :=
    (hH.pullback (continuous_fst.comp continuous_fst)).comp (hs.mono (subset_univ _)) hV hD'
      fun q hq ↦ hq
  refine isSmoothAlongFibres_unitIntegral_of_mem
    (f := fun q : E × ((P × ℝ) × ℝ) ↦
      (1 - q.2.2) * fibreDeriv (fibreDeriv f) ((q.2.1.2 * q.2.2) • q.1, q.2.1.1) q.1 q.1)
    hV ?_ (hD.preimage (by fun_prop)) fun q hq u hu ↦ ?_
  · exact IsSmoothAlongFibres.comp_contDiff
      (g := fun z : ℝ × ((E →L[ℝ] E →L[ℝ] ℝ) × E) ↦ z.1 * z.2.1 z.2.2 z.2.2)
      (contDiff_fst.mul (((contDiff_fst.comp contDiff_snd).clm_apply
        (contDiff_snd.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd)))
      (((IsSmoothAlongFibres.of_contDiff_param (g := fun z : E × ℝ ↦ 1 - z.2)
        (contDiff_const.sub contDiff_snd) continuous_snd univ).mono (subset_univ _)).prodMk
          (hH''.prodMk (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id))) hV
  · show ((q.2.2 * u) • q.1, q.2.1) ∈ D
    rw [mul_comm, mul_smul]
    exact hstar _ hq u hu

/-- Rescaling recovers a family defined on a star-shaped set, when the origin is a critical
point. -/
theorem sq_mul_zoom_of_mem {D : Set (E × P)} (hD : IsOpen D) (hf : IsSmoothAlongFibres f D) {p : P}
    (h₀ : fibreDeriv f (0, p) = 0) {y : E} {s : ℝ}
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1, ((s * u) • y, p) ∈ D) :
    s ^ 2 * zoom f (y, p, s) = f (s • y, p) - f (0, p) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ (s * u) • y) (s • y) u := fun u ↦ by
    simpa using ((hasDerivAt_id u).const_mul s).smul_const y
  have h₁ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ f ((s * u) • y, p))
      (fibreDeriv f ((s * u) • y, p) (s • y)) u := fun u hu ↦
    HasFDerivAt.comp_hasDerivAt (l := fun e ↦ f (e, p)) u (hf.hasFDerivAt (hseg u hu)) (hd u)
  have h₃ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ ↦ f ((s * u) • y, p) + (1 - u) * fibreDeriv f ((s * u) • y, p) (s • y))
      (s ^ 2 * ((1 - u) * fibreDeriv (fibreDeriv f) ((s * u) • y, p) y y)) u := fun u hu ↦ by
    have h : HasDerivAt (fun u : ℝ ↦ fibreDeriv f ((s * u) • y, p))
        (fibreDeriv (fibreDeriv f) ((s * u) • y, p) (s • y)) u :=
      HasFDerivAt.comp_hasDerivAt (l := fun e ↦ fibreDeriv f (e, p)) u
        ((hf.fibreDeriv hD).hasFDerivAt (hseg u hu)) (hd u)
    refine ((h₁ u hu).add (((hasDerivAt_id u).const_sub 1).mul
      (h.clm_apply (hasDerivAt_const u (s • y))))).congr_deriv ?_
    simp [map_smul, smul_eq_mul]
    ring
  have hc : ContinuousOn (fun u : ℝ ↦
      s ^ 2 * ((1 - u) * fibreDeriv (fibreDeriv f) ((s * u) • y, p) y y)) (Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
      (((((hf.fibreDeriv hD).fibreDeriv hD).continuousOn.comp
        (Continuous.continuousOn (by fun_prop))
        hseg).clm_apply continuousOn_const).clm_apply continuousOn_const))
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ h₃ u (hI ▸ hu)) ((hI.symm ▸ hc).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at h
  rw [zoom, h]
  simp [h₀]

/-- The rescaled family is smooth along the fibres. -/
theorem isSmoothAlongFibres_zoom (hf : IsSmoothAlongFibres f univ) :
    IsSmoothAlongFibres (zoom f) univ :=
  (isSmoothAlongFibres_zoom_of_mem isOpen_univ hf fun _ _ _ _ ↦ trivial).mono fun _ _ ↦ trivial

variable (hf : IsSmoothAlongFibres f univ) {p : P}
include hf

/-- Rescaling recovers the family, when the origin is a critical point. -/
theorem sq_mul_zoom (h₀ : fibreDeriv f (0, p) = 0) (y : E) (s : ℝ) :
    s ^ 2 * zoom f (y, p, s) = f (s • y, p) - f (0, p) :=
  sq_mul_zoom_of_mem isOpen_univ hf h₀ fun _ _ ↦ trivial

omit hf [TopologicalSpace P] in
/-- At scale zero the rescaled family is half the second derivative. -/
theorem zoom_zero (y : E) :
    zoom f (y, p, 0) = 2⁻¹ * fibreDeriv (fibreDeriv f) (0, p) y y := by
  have h : ∫ u in (0 : ℝ)..1, (1 - u) = 2⁻¹ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _)]
    norm_num
  simp [zoom, intervalIntegral.integral_mul_const, h]

/-- At a positive or negative scale, the derivative of the rescaled family. -/
theorem fibreDeriv_zoom_of_ne (h₀ : fibreDeriv f (0, p) = 0) (y : E) {s : ℝ} (hs : s ≠ 0) :
    fibreDeriv (zoom f) (y, p, s) = s⁻¹ • fibreDeriv f (s • y, p) := by
  have h : (fun e ↦ zoom f (e, p, s)) = fun e ↦ (s ^ 2)⁻¹ * (f (s • e, p) - f (0, p)) :=
    funext fun e ↦ by rw [← sq_mul_zoom hf h₀, inv_mul_cancel_left₀ (pow_ne_zero 2 hs)]
  have h₁ : HasFDerivAt (fun e : E ↦ f (s • e, p))
      ((fibreDeriv f (s • y, p)).comp (s • ContinuousLinearMap.id ℝ E)) y :=
    HasFDerivAt.comp (g := fun e ↦ f (e, p)) y
      (hf.hasFDerivAt (mem_univ ((s • y, p) : E × P))) ((hasFDerivAt_id y).const_smul s)
  have h₂ := (h₁.sub_const (f (0, p))).const_mul (s ^ 2)⁻¹
  show fderiv ℝ (fun e ↦ zoom f (e, p, s)) y = _
  rw [h, h₂.fderiv]
  ext v
  simp [smul_eq_mul]
  field_simp

/-- The derivative along the fibre of the second derivative is symmetric. -/
theorem fibreDeriv_fibreDeriv_symm (e : E) (v w : E) :
    fibreDeriv (fibreDeriv f) (e, p) v w = fibreDeriv (fibreDeriv f) (e, p) w v :=
  ((hf.1 (e, p) (mem_univ _)).isSymmSndFDerivAt (by simp; decide)).eq v w

/-- At scale zero the derivative of the rescaled family is the second derivative at the origin. -/
theorem fibreDeriv_zoom_zero (y : E) :
    fibreDeriv (zoom f) (y, p, 0) = fibreDeriv (fibreDeriv f) (0, p) y := by
  have h : (fun e ↦ zoom f (e, p, (0 : ℝ))) =
      fun e ↦ 2⁻¹ * fibreDeriv (fibreDeriv f) (0, p) e e := funext fun e ↦ zoom_zero e
  have h₁ := (((fibreDeriv (fibreDeriv f) (0, p)).hasFDerivAt (x := y)).clm_apply
    (hasFDerivAt_id y)).const_mul (2⁻¹ : ℝ)
  show fderiv ℝ (fun e ↦ zoom f (e, p, 0)) y = _
  rw [h]
  refine h₁.fderiv.trans ?_
  ext v
  simp [fibreDeriv_fibreDeriv_symm hf 0 v y]
  ring

/-- The second derivative of the rescaled functions at the origin is that of the family. -/
theorem fibreDeriv_fibreDeriv_zoom_origin (h₀ : fibreDeriv f (0, p) = 0) (s : ℝ) :
    fibreDeriv (fibreDeriv (zoom f)) (0, p, s) = fibreDeriv (fibreDeriv f) (0, p) := by
  by_cases hs : s = 0
  · subst hs
    show fderiv ℝ (fun e ↦ fibreDeriv (zoom f) (e, p, (0 : ℝ))) 0 = _
    rw [funext fun e ↦ fibreDeriv_zoom_zero hf (p := p) e]
    exact (fibreDeriv (fibreDeriv f) (0, p)).hasFDerivAt.fderiv
  · have hsmul : HasFDerivAt (fun e : E ↦ s • e) (s • ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id _).const_smul s
    have h₁ : HasFDerivAt (fun e : E ↦ fibreDeriv f (s • e, p))
        ((fibreDeriv (fibreDeriv f) (0, p)).comp (s • ContinuousLinearMap.id ℝ E)) 0 := by
      refine HasFDerivAt.comp (g := fun e ↦ fibreDeriv f (e, p)) 0 ?_ hsmul
      rw [smul_zero]
      exact (hf.fibreDeriv isOpen_univ).hasFDerivAt (mem_univ ((0, p) : E × P))
    show fderiv ℝ (fun e ↦ fibreDeriv (zoom f) (e, p, s)) 0 = _
    rw [funext fun e ↦ fibreDeriv_zoom_of_ne hf h₀ e hs]
    refine (h₁.const_smul s⁻¹).fderiv.trans ?_
    ext v w
    simp [hs]

end CobordismLow.DimensionTwo

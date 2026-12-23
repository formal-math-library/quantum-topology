/-
The operator of an end is the Cauchy-Riemann operator of a capping plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.Capping.Comparison
import Canon.Lemmas.FloerApplications.Taubes.Capping.Framings
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming

/-!
# Capping planes

A Cauchy-Riemann operator on the plane is that of a capping plane of an end if it is the operator of
the end for large times, in a frame that may turn there.  The operator of an end that is switched to
its complex linear part at the other side has such a capping plane, with the same kernel and the
same cokernel.

## Main definitions

* `FarFloer.Taubes.IsCappingPlane S k B u`: the operator `∂ₓ + i ∂_y + B` is that of a capping
  plane.
* `FarFloer.Taubes.planeBorder`: a border on the cylinder, carried to the plane.

## Main result

* `FarFloer.Taubes.exists_isCappingPlane`: **capping planes exist.**
-/

open Complex GaugeAnalysis
open EmbeddedContact.Ends (IsSymmetricLoop)
open FarFloer.Signs (carryBorder)
open SingularInstanton (Border)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FarFloer.Taubes

open HyperboloidPlane

variable {V : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ} {σ : ℝ → ℝ} {k : ℤ} {u f : CylinderField}

/-- The operator `∂ₓ + i ∂_y + B` on the plane is that of a *capping plane* of the end with the
potential `S`, in the frame `u` without zeros: on the part `exp (2π (s + i t))`, `s > 0`, of the
plane the frame turns `k` times, and the operator is `∂ₛ + i ∂ₜ + S` in this frame. -/
structure IsCappingPlane (S : ℝ → ℂ →L[ℝ] ℂ) (k : ℤ) (B : ℂ → ℂ →L[ℝ] ℂ) (u : CylinderField) :
    Prop where
  contDiff : ContDiff ℝ ∞ B
  apply_phase : ∀ s > 0, ∀ t v, 2 * Real.pi * conj (phase (-s) (-t)) * B (phase (-s) (-t)) v =
    turnedLoop k S t v
  isPeriodicField : IsPeriodicField u
  ne_zero : ∀ s t, u s t ≠ 0
  eq_character : ∀ s ≥ 0, ∀ t, u s t = character k t

/-- The functions on the plane, read on the cylinder in the frame `u`. -/
def sectionReading (u : CylinderField) : (ℂ → ℂ) →ₗ[ℝ] CylinderField where
  toFun h s t := u s t * pullback h s t
  map_add' h g := funext₂ fun s t => mul_add (u s t) (pullback h s t) (pullback g s t)
  map_smul' c h := funext₂ fun s t => mul_smul_comm c (u s t) (pullback h s t)

/-- The right-hand sides on the plane, read on the cylinder in the frame `u`. -/
def targetReading (u : CylinderField) : (ℂ → ℂ) →ₗ[ℝ] CylinderField where
  toFun g s t := u s t * pullbackTarget g s t
  map_add' h g := funext₂ fun s t => by
    rw [pullbackTarget_add]
    exact mul_add _ _ _
  map_smul' c h := funext₂ fun s t => by
    rw [pullbackTarget_smul]
    exact mul_smul_comm c (u s t) (pullbackTarget h s t)

/-- Right-hand sides on the plane are determined by the cylinder. -/
private theorem eq_of_targetReading_eq (hu : ∀ s t, u s t ≠ 0) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : targetReading u f = targetReading u g) : f = g :=
  eq_of_pullback_eq hf hg <| funext₂ fun s t => mul_left_cancel₀
    (two_pi_mul_ne_zero s t) (mul_left_cancel₀ (hu s t) (congrFun₂ h s t))

/-- The operator of an end restricts to its capping plane. -/
theorem IsSwitched.isRestriction (hV : IsSwitched V S σ) (hk : mean σ ≤ 2 * Real.pi * k)
    (hk' : 2 * Real.pi * k < mean σ + 2 * Real.pi) :
    IsRestriction (sectionReading (cappingFrame σ k)) (targetReading (cappingFrame σ k))
      (planeOperator (planePotential V (cappingFrame σ k))) (cylinderOperator V) planeSections
      planeTargets cylinderSubmodule cylinderSubmodule where
  injOn _ hf _ hg h := eq_of_pullback_eq hf.1.continuous hg.1.continuous <| funext₂ fun s t =>
    mul_left_cancel₀ (cappingFrame_ne_zero σ k s t) (congrFun₂ h s t)
  injOn' _ hf _ hg :=
    eq_of_targetReading_eq (cappingFrame_ne_zero σ k) hf.1.continuous hg.1.continuous
  mapsTo _ hh := hV.mul_mem_cylinderFields hk hh.2
  mapsTo' _ hh := hV.mul_mem_cylinderFields hk hh.2
  comm hh := cylinderOperator_frame k hV hh.1
  mem hh hg h := eq_of_targetReading_eq (cappingFrame_ne_zero σ k)
    (contDiff_planeOperator (contDiff_planePotential k hV) hh.1).continuous hg.1.continuous h ▸ hg
  exists_eq hf hg h := hV.exists_planeSection hk hk' hf hg.1 h

/-- **Capping planes exist.**  The operators of all ends with the complex linear part of `S` at the
other side have capping planes with one frame, and each operator has the kernel and the cokernel of
that of its capping plane.  The capping plane is complex linear if the end is. -/
theorem exists_isCappingPlane (hS : IsSymmetricLoop S) : ∃ (k : ℤ) (u : CylinderField),
    ∀ P, IsSymmetricLoop P → ∃ B : ℂ → ℂ →L[ℝ] ℂ, IsCappingPlane P k B u ∧
      IsRestriction (sectionReading u) (targetReading u) (planeOperator B)
        (cylinderOperator (switchedPotential P fun t => complexPart (S t))) planeSections
        planeTargets cylinderSubmodule cylinderSubmodule ∧
      ((∀ t v, P t (I * v) = I * P t v) → ∀ w v, B w (I * v) = I * B w v) := by
  have hA := isSymmetricLoop_complexPart hS
  let σ (t : ℝ) : ℝ := (complexPart (S t) 1).re
  have hσ : (fun t => complexPart (S t)) = fun t => (σ t : ℂ) • .id ℝ ℂ := funext fun t =>
    eq_scalar_of_commutes (complexPart_commutes (S t)) (im_complexPart_one (hS.inner_apply t))
  have hk : mean σ ≤ 2 * Real.pi * leftDegree σ := by
    have h1 := Int.le_ceil (mean σ / (2 * Real.pi))
    rwa [div_le_iff₀' Real.two_pi_pos] at h1
  have hk' : 2 * Real.pi * leftDegree σ < mean σ + 2 * Real.pi := by
    have h1 := Int.ceil_lt_add_one (mean σ / (2 * Real.pi))
    rwa [← sub_lt_iff_lt_add, lt_div_iff₀' Real.two_pi_pos, mul_sub, mul_one, sub_lt_iff_lt_add]
      at h1
  refine ⟨leftDegree σ, cappingFrame σ (leftDegree σ), fun P hP => ?_⟩
  have hV := isSwitched_switchedPotential hP.contDiff hP.periodic hP.inner_apply (σ := σ)
    (reCLM.contDiff.comp (hA.contDiff.clm_apply contDiff_const)) fun t =>
      congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1).re) (hA.periodic t)
  rw [← hσ] at hV
  have hB := contDiff_planePotential (leftDegree σ) hV
  refine ⟨_, ⟨hB, fun s hs t v => ?_, hV.isPeriodicField _, cappingFrame_ne_zero _ _,
    fun s hs => cappingFrame_of_nonneg hs⟩, hV.isRestriction hk hk', fun hI w v => ?_⟩
  · have h1 := pullbackTarget_planePotential_of_pos (leftDegree σ) hV hs t v
    rw [pullbackTarget] at h1
    exact_mod_cast h1
  · refine congrFun (eq_of_pullback_eq (hB.clm_apply contDiff_const).continuous
      (continuous_const.mul (hB.clm_apply contDiff_const).continuous) (funext₂ fun s t =>
        mul_left_cancel₀ (two_pi_mul_ne_zero s t) ?_)) w
    have h1 (v : ℂ) := congrFun₂ (pullbackTarget_planePotential (leftDegree σ) hV v) s t
    have h2 : switchedPotential P (fun t => complexPart (S t)) s t
        (cappingFrame σ (leftDegree σ) s t * (I * v)) = I * switchedPotential P
          (fun t => complexPart (S t)) s t (cappingFrame σ (leftDegree σ) s t * v) := by
      simp only [switchedPotential, add_apply, smul_apply, mul_left_comm _ I, hI,
        complexPart_commutes, real_smul]
      ring
    refine (h1 (I * v)).trans (Eq.trans ?_ ((congrArg (I * ·) (h1 v).symm).trans
      (mul_left_comm _ _ _)))
    rw [frameTerm, frameTerm, h2]
    ring

/-- A border on the cylinder, carried to the plane by the frame `u`: its vectors as right-hand sides
on the plane, which vanish near the origin if they have compact support, and its forms on the
functions on the plane. -/
def planeBorder (u : CylinderField) :
    Border CylinderField CylinderField → Border (ℂ → ℂ) (ℂ → ℂ) :=
  carryBorder (fun f => planeTarget fun s t => (u s t)⁻¹ * f s t) (sectionReading u)

/-- Functions of compact support come from the plane. -/
theorem planeTarget_mem (hu : IsPeriodicField u) (h0 : ∀ s t, u s t ≠ 0) (hf : IsPeriodicField f)
    (hR : ∃ R : ℝ, ∀ s t : ℝ, R < |s| → f s t = 0) :
    (planeTarget fun s t => (u s t)⁻¹ * f s t) ∈ planeTargets ∧
      targetReading u (planeTarget fun s t => (u s t)⁻¹ * f s t) = f := by
  obtain ⟨R, hR⟩ := hR
  have h1 : IsPeriodicField fun s t => (u s t)⁻¹ * f s t :=
    ⟨(hu.smooth.inv fun q => h0 q.1 q.2).mul hf.smooth, fun s t => by
      simp only [hu.periodic s t, hf.periodic s t]⟩
  have h2 (s t : ℝ) (h : R < |s|) : (u s t)⁻¹ * f s t = 0 := by rw [hR s t h, mul_zero]
  have h3 := pullbackTarget_planeTarget h1
  refine ⟨⟨contDiff_planeTarget h1 (R := -|R|) fun s hs t => h2 s t ?_, h3.symm ▸
    decayingFields_le one_pos (mem_decayingFields_of_forall_eq_zero h1 h2)⟩, funext₂ fun s t => ?_⟩
  · exact (le_abs_self R).trans_lt (lt_abs.2 (Or.inr (lt_neg.1 hs)))
  · exact (congrArg _ (congrFun₂ h3 s t)).trans (mul_inv_cancel_left₀ (h0 s t) _)

end FarFloer.Taubes

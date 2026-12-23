/-
Functions and Cauchy-Riemann operators on the plane, read on the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneSolver

/-!
# The plane as a capped cylinder

The coordinate `w = exp (2π (s + i t))` makes the plane without its origin a cylinder.  A function
`h` on the plane is the function `h w` of `s` and `t`, and a right-hand side `g`, the coefficient of
a form of type `(0, 1)`, is the function `2π w̄ g w`.

## Main definitions

* `FarFloer.Taubes.planeOperator B`: the Cauchy-Riemann operator `∂ₓ + i ∂_y + B`.
* `FarFloer.Taubes.planeSections`, `FarFloer.Taubes.planeTargets`: the functions and the right-hand
  sides that decay on the end.
* `FarFloer.Taubes.planeTarget`: the right-hand side on the plane of a function on the cylinder.
-/

open Complex
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FarFloer.Taubes

open HyperboloidPlane PlaneRegularity

variable {f : CylinderField} {R : ℝ}

/-- The Cauchy-Riemann operator `∂ₓ + i ∂_y + B` on the plane. -/
def planeOperator (B : ℂ → ℂ →L[ℝ] ℂ) (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  fderiv ℝ h w 1 + I * fderiv ℝ h w I + B w (h w)

private theorem cylinderFields_add_aux {f g : CylinderField} (hf : f ∈ cylinderFields)
    (hg : g ∈ cylinderFields) : f + g ∈ cylinderFields := by
  unfold cylinderFields at hf hg ⊢
  obtain ⟨hf1, hf2, ⟨δ, hδ, C, hC⟩, hf4⟩ := hf
  obtain ⟨hg1, hg2, ⟨ε, hε, D, hD⟩, hg4⟩ := hg
  refine ⟨hf1.add hg1, fun s t => ?_,
    ⟨min δ ε, lt_min hδ hε, |C| + |D|, fun s hs t => ?_⟩, fun η hη => ?_⟩
  · show f s (t + 1) + g s (t + 1) = f s t + g s t
    rw [hf2 s t, hg2 s t]
  · have h1 : C * Real.exp (-δ * s) ≤ |C| * Real.exp (-min δ ε * s) :=
      mul_le_mul (le_abs_self C) (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left δ ε)) hs))
        (Real.exp_pos _).le (abs_nonneg C)
    have h2 : D * Real.exp (-ε * s) ≤ |D| * Real.exp (-min δ ε * s) :=
      mul_le_mul (le_abs_self D) (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right δ ε)) hs))
        (Real.exp_pos _).le (abs_nonneg D)
    show ‖f s t + g s t‖ ≤ (|C| + |D|) * Real.exp (-min δ ε * s)
    rw [add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add ((hC s hs t).trans h1) ((hD s hs t).trans h2))
  · obtain ⟨A, hA⟩ := hf4 η hη
    obtain ⟨B, hB⟩ := hg4 η hη
    refine ⟨A + B, fun s hs t => ?_⟩
    show ‖f s t + g s t‖ ≤ (A + B) * Real.exp (-η * s)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA s hs t) (hB s hs t))

private theorem cylinderFields_zero_aux : (0 : CylinderField) ∈ cylinderFields := by
  unfold cylinderFields
  exact ⟨contDiff_const (c := (0 : ℂ)), fun _ _ => (rfl : (0 : ℂ) = 0),
    ⟨1, one_pos, 0, fun s _ t => by simp⟩, fun η _ => ⟨0, fun s _ t => by simp⟩⟩

private theorem cylinderFields_smul_aux (c : ℝ) {f : CylinderField} (hf : f ∈ cylinderFields) :
    c • f ∈ cylinderFields := by
  unfold cylinderFields at hf ⊢
  obtain ⟨hf1, hf2, ⟨δ, hδ, C, hC⟩, hf4⟩ := hf
  refine ⟨hf1.const_smul c, fun s t => ?_,
    ⟨δ, hδ, ‖c‖ * C, fun s hs t => ?_⟩, fun η hη => ?_⟩
  · show c • f s (t + 1) = c • f s t
    rw [hf2 s t]
  · show ‖c • f s t‖ ≤ ‖c‖ * C * Real.exp (-δ * s)
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC s hs t) (norm_nonneg c)
  · obtain ⟨A, hA⟩ := hf4 η hη
    refine ⟨‖c‖ * A, fun s hs t => ?_⟩
    show ‖c • f s t‖ ≤ ‖c‖ * A * Real.exp (-η * s)
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA s hs t) (norm_nonneg c)

/-- The smooth functions on the plane that decay exponentially on the end `exp (2π (s + i t))`. -/
def planeSections : Submodule ℝ (ℂ → ℂ) where
  carrier := {h | ContDiff ℝ ∞ h ∧ pullback h ∈ cylinderFields}
  add_mem' hf hg := ⟨hf.1.add hg.1, cylinderFields_add_aux hf.2 hg.2⟩
  zero_mem' := ⟨contDiff_const, cylinderFields_zero_aux⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, cylinderFields_smul_aux c hf.2⟩

/-- A right-hand side on the plane, read on the cylinder. -/
theorem pullbackTarget_add (f g : ℂ → ℂ) :
    pullbackTarget (f + g) = pullbackTarget f + pullbackTarget g :=
  funext₂ fun _ _ => mul_add _ (f _) (g _)

theorem pullbackTarget_smul (c : ℝ) (f : ℂ → ℂ) :
    pullbackTarget (c • f) = c • pullbackTarget f :=
  funext₂ fun _ _ => mul_smul_comm c _ (f _)

/-- The smooth right-hand sides on the plane that decay exponentially on the end, as forms. -/
def planeTargets : Submodule ℝ (ℂ → ℂ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ pullbackTarget g ∈ cylinderFields}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1,
    pullbackTarget_add f g ▸ cylinderFields_add_aux hf.2 hg.2⟩
  zero_mem' := ⟨contDiff_const, by
    have h := pullbackTarget_smul 0 0
    rw [zero_smul, zero_smul] at h
    exact h ▸ cylinderFields_zero_aux⟩
  smul_mem' c f hf := ⟨contDiff_const.smul hf.1,
    pullbackTarget_smul c f ▸ cylinderFields_smul_aux c hf.2⟩

/-- The operator with a smooth potential carries smooth functions to smooth ones. -/
theorem contDiff_planeOperator {B : ℂ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) {h : ℂ → ℂ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (planeOperator B h) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  exact ((h1.clm_apply contDiff_const).add (contDiff_const.mul (h1.clm_apply contDiff_const))).add
    (hB.clm_apply hh)

/-- The operator is linear. -/
theorem isLinearMap_planeOperator (B : ℂ → ℂ →L[ℝ] ℂ) :
    IsLinearMap ℝ fun h : planeSections => planeOperator B h where
  map_add f g := funext fun w => by
    have h1 := ((f.2.1.differentiable (by simp) w).hasFDerivAt.add
      (g.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    simp only [planeOperator, Submodule.coe_add, h1, Pi.add_apply, add_apply, map_add]
    ring
  map_smul c f := funext fun w => by
    have h1 := ((f.2.1.differentiable (by simp) w).hasFDerivAt.const_smul c).fderiv
    simp only [planeOperator, Submodule.coe_smul, h1, Pi.smul_apply, smul_apply, map_smul]
    simp only [real_smul]
    ring

/-- The right-hand side on the plane of the function `f` on the cylinder, zero at the origin. -/
def planeTarget (f : CylinderField) : ℂ → ℂ :=
  planeFunction (fun s t => f s t * ((2 * Real.pi : ℝ) * conj (phase (-s) (-t)))⁻¹) 0

theorem two_pi_mul_ne_zero (s t : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 Real.two_pi_pos.ne') ((map_ne_zero _).2 (cylinderPoint_ne_zero _ _))

private theorem isPeriodicField_mul_inv (hf : IsPeriodicField f) :
    IsPeriodicField fun s t => f s t * ((2 * Real.pi : ℝ) * conj (phase (-s) (-t)))⁻¹ := by
  refine ⟨hf.smooth.mul ((contDiff_const.mul (conjCLE.contDiff.comp contDiff_cylinderPoint)).inv
    fun q => two_pi_mul_ne_zero q.1 q.2), fun s t => ?_⟩
  have h1 := (isPeriodicField_pullback contDiff_id).periodic s t
  simp only [pullback, id] at h1
  simp only [hf.periodic s t, h1]

/-- The function on the cylinder is that of its right-hand side on the plane. -/
theorem pullbackTarget_planeTarget (hf : IsPeriodicField f) :
    pullbackTarget (planeTarget f) = f := by
  funext s t
  rw [pullbackTarget, planeTarget, planeFunction_phase (isPeriodicField_mul_inv hf), mul_comm,
    inv_mul_cancel_right₀ (two_pi_mul_ne_zero s t)]

/-- The right-hand side on the plane of a function that vanishes for small `s`. -/
theorem contDiff_planeTarget (hf : IsPeriodicField f) (h0 : ∀ s < R, ∀ t, f s t = 0) :
    ContDiff ℝ ∞ (planeTarget f) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  swap
  · exact (hasFDerivAt_planeFunction (isPeriodicField_mul_inv hf) 0 hw).1
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds 0 (Real.exp_pos (2 * Real.pi * R))] with w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [planeTarget, planeFunction]
  obtain ⟨s, t, rfl⟩ := exists_cylinderPoint hw0
  rw [planeTarget, planeFunction_phase (isPeriodicField_mul_inv hf), h0 s ?_ t, zero_mul]
  rw [mem_ball_zero_iff, norm_cylinderPoint, Real.exp_lt_exp] at hw
  exact lt_of_mul_lt_mul_left hw Real.two_pi_pos.le

/-- Continuous functions on the plane are equal if they are so on the cylinder. -/
theorem eq_of_pullback_eq {h k : ℂ → ℂ} (hh : Continuous h) (hk : Continuous k)
    (h0 : pullback h = pullback k) : h = k :=
  hh.ext_on (dense_compl_singleton 0) hk fun w hw => by
    obtain ⟨s, t, rfl⟩ := exists_cylinderPoint hw
    exact congrFun₂ h0 s t

end FarFloer.Taubes

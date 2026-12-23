/-
Symmetries of the Gauss linking integral of two closed curves.
-/
import Canon.Lemmas.Analysis.GaussLinking

/-!
# Symmetries of the Gauss linking integral

The Gauss linking integral of two closed curves in `ℝ × ℝ × ℝ` does not change when the two curves
are exchanged (`GaussLinking.gaussLinking_symm`), changes sign when one curve is run backwards
(`GaussLinking.gaussLinking_comp_neg_left`, `GaussLinking.gaussLinking_comp_neg_right`), and changes
sign when both curves are reflected in a plane (`GaussLinking.gaussLinking_reflection`).
-/

open MeasureTheory Set

namespace GaussLinking

/-- Exchanging the first two vectors and negating the third does not change the determinant. -/
theorem det3_swap_neg (a b d : ℝ × ℝ × ℝ) : det3 b a (-d) = det3 a b d := by
  simp only [det3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The scalar square of a vector and of its opposite agree. -/
theorem dot3_neg_neg (d : ℝ × ℝ × ℝ) : dot3 (-d) (-d) = dot3 d d := by
  simp only [dot3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Exchanging the two velocity vectors and negating the difference vector does not change the
Gauss integrand. -/
theorem gaussIntegrand_swap (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand b a (-d) = gaussIntegrand a b d := by
  simp only [gaussIntegrand, det3_swap_neg, dot3_neg_neg]

/-- The Gauss integrand is odd in its first argument. -/
theorem gaussIntegrand_neg_left (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (-a) b d = -gaussIntegrand a b d := by
  simp only [gaussIntegrand, det3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The Gauss integrand is continuous where the difference vector does not vanish. -/
theorem continuousOn_gaussIntegrand :
    ContinuousOn
      (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => gaussIntegrand p.1 p.2.1 p.2.2)
      {p | p.2.2 ≠ 0} := by
  unfold gaussIntegrand det3 dot3
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) ?_
  intro p hp
  exact (pow_pos (Real.sqrt_pos.mpr (dot3_self_pos hp)) 3).ne'

/-- The Gauss integrand of two disjoint continuously differentiable curves is a continuous
function of the pair of parameters. -/
theorem continuous_gaussIntegrand_of_contDiff {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    Continuous fun p : ℝ × ℝ => gaussIntegrand (deriv c₁ p.1) (deriv c₂ p.2) (c₁ p.1 - c₂ p.2) := by
  have hd₁ : Continuous (deriv c₁) := h₁.continuous_deriv le_rfl
  have hd₂ : Continuous (deriv c₂) := h₂.continuous_deriv le_rfl
  have hc₁ : Continuous c₁ := h₁.continuous
  have hc₂ : Continuous c₂ := h₂.continuous
  have hc : Continuous fun p : ℝ × ℝ => (deriv c₁ p.1, deriv c₂ p.2, c₁ p.1 - c₂ p.2) := by
    fun_prop
  exact continuousOn_gaussIntegrand.comp_continuous hc fun p => sub_ne_zero.2 (hne p.1 p.2)

/-- The Gauss linking integral of two disjoint continuously differentiable curves is symmetric in
the two curves. -/
theorem gaussLinking_symm {T : ℝ} (hT : 0 ≤ T) {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    gaussLinking T c₁ c₂ = gaussLinking T c₂ c₁ := by
  have hcont := continuous_gaussIntegrand_of_contDiff h₁ h₂ hne
  have hint : Integrable
      (Function.uncurry fun s t => gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    have : IntegrableOn
        (fun p : ℝ × ℝ => gaussIntegrand (deriv c₁ p.1) (deriv c₂ p.2) (c₁ p.1 - c₂ p.2))
        (Icc 0 T ×ˢ Icc 0 T) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact this.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold gaussLinking
  simp only [intervalIntegral.integral_of_le hT]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) =
    gaussIntegrand (deriv c₂ t) (deriv c₁ s) (c₂ t - c₁ s)
  rw [← gaussIntegrand_swap, neg_sub]

/-- The derivative of a periodic curve is periodic. -/
theorem periodic_deriv {T : ℝ} {c : ℝ → ℝ × ℝ × ℝ} (hp : Function.Periodic c T) :
    Function.Periodic (deriv c) T := by
  intro s
  have : (fun x => c (x + T)) = c := funext hp
  rw [← deriv_comp_add_const, this]

/-- Running the first curve backwards changes the sign of the Gauss linking integral. -/
theorem gaussLinking_comp_neg_left {T : ℝ} {c₁ : ℝ → ℝ × ℝ × ℝ} (c₂ : ℝ → ℝ × ℝ × ℝ)
    (hp : Function.Periodic c₁ T) :
    gaussLinking T (fun s => c₁ (-s)) c₂ = -gaussLinking T c₁ c₂ := by
  have hd : Function.Periodic (deriv c₁) T := periodic_deriv hp
  set G : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t)
    with hG
  have hGp : Function.Periodic G T := by
    intro s
    simp only [hG, hd s, hp s]
  have e₁ : gaussLinking T (fun s => c₁ (-s)) c₂ = ∫ s in (0:ℝ)..T, -G (-s) := by
    unfold gaussLinking
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hG, deriv_comp_neg, gaussIntegrand_neg_left, intervalIntegral.integral_neg]
  have e₂ : ∫ s in (0:ℝ)..T, G (-s) = ∫ s in (0:ℝ)..T, G s := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    have := hGp.intervalIntegral_add_eq (-T) 0
    simpa using this
  rw [e₁, intervalIntegral.integral_neg, e₂]
  rfl

/-- Running the second curve backwards changes the sign of the Gauss linking integral. -/
theorem gaussLinking_comp_neg_right {T : ℝ} (c₁ : ℝ → ℝ × ℝ × ℝ) {c₂ : ℝ → ℝ × ℝ × ℝ}
    (hp : Function.Periodic c₂ T) :
    gaussLinking T c₁ (fun t => c₂ (-t)) = -gaussLinking T c₁ c₂ := by
  have hd : Function.Periodic (deriv c₂) T := periodic_deriv hp
  unfold gaussLinking
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  set g : ℝ → ℝ := fun t => gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) with hg
  have hgp : Function.Periodic g T := by
    intro t
    simp only [hg, hd t, hp t]
  have e₁ : ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv (fun t => c₂ (-t)) t)
      (c₁ s - c₂ (-t)) = ∫ t in (0:ℝ)..T, -g (-t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg, deriv_comp_neg, gaussIntegrand_neg_right]
  have e₂ : ∫ t in (0:ℝ)..T, g (-t) = ∫ t in (0:ℝ)..T, g t := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    have := hgp.intervalIntegral_add_eq (-T) 0
    simpa using this
  show ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv (fun t => c₂ (-t)) t)
      (c₁ s - c₂ (-t)) = -∫ t in (0:ℝ)..T, g t
  rw [e₁, intervalIntegral.integral_neg, e₂]

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of `ℝ × ℝ × ℝ` in the plane `z = 0`. -/
def reflection : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))

theorem reflection_apply (p : ℝ × ℝ × ℝ) : reflection p = (p.1, p.2.1, -p.2.2) := rfl

/-- Reflecting the two velocity vectors and the difference vector changes the sign of the Gauss
integrand. -/
theorem gaussIntegrand_reflection (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (reflection a) (reflection b) (reflection d) = -gaussIntegrand a b d := by
  have e₁ : det3 (reflection a) (reflection b) (reflection d) = -det3 a b d := by
    simp only [det3, reflection_apply]
    ring
  have e₂ : dot3 (reflection d) (reflection d) = dot3 d d := by
    simp only [dot3, reflection_apply]
    ring
  simp only [gaussIntegrand, e₁, e₂, neg_div]

/-- The velocity of a reflected curve is the reflection of the velocity. -/
theorem deriv_reflection (c : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    deriv (fun s => reflection (c s)) s = reflection (deriv c s) := by
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
  have := ContinuousLinearEquiv.comp_fderiv (f := c) (x := s) reflection
  rw [show (fun s => reflection (c s)) = reflection ∘ c from rfl, this]
  rfl

/-- The Gauss linking integral changes sign when both curves are reflected in the plane
`z = 0`. -/
theorem gaussLinking_reflection (T : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) :
    gaussLinking T (fun s => reflection (c₁ s)) (fun t => reflection (c₂ t)) =
      -gaussLinking T c₁ c₂ := by
  unfold gaussLinking
  simp only [deriv_reflection, ← map_sub, gaussIntegrand_reflection,
    intervalIntegral.integral_neg]

end GaussLinking

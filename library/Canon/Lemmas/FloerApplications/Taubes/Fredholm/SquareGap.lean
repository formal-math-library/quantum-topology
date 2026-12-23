/-
Operators at nondegenerate ends of a cylinder are bounded below in square integrals.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.BoundedSolution
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The gap in square integrals

Let `A` be a loop of symmetric endomorphisms of the plane such that `i d/dt + A` has no kernel on
loops.  This operator is symmetric, so for functions `f` on the cylinder with compact support the
square integral of `∂ₛ f + i ∂ₜ f + A f` bounds the one of `i ∂ₜ f + A f`, and that of `f`.  The
bound also holds for potentials near `A`.

## Main results

* `FarFloer.Taubes.IsPeriodicField.setLIntegral_enorm_sq`: square integrals in the plane.
* `FarFloer.Taubes.IsPeriodicField.integral_cylinderOperator_sq`: the energy.
* `FarFloer.Taubes.exists_integral_norm_loop_le`: the bound.
-/

open MeasureTheory Set SpectralFlow Topology EmbeddedContact.Ends
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {A : ℝ → ℂ →L[ℝ] ℂ} {f : ℝ → ℝ → ℂ}

/-- Without periodic solutions the operator on loops is bounded below. -/
theorem exists_norm_le_loopOperator (hA : IsSymmetricLoop A) (hn : IsNondegeneratePotential A) :
    ∃ μ > 0, ∀ w : loops, μ * ‖w‖ ≤ ‖loopOperator hA w‖ := by
  have h0 : eigenspace ((loopOperator hA).toPMap ⊤) 0 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => Subtype.ext
      (hn _ (differentiable_loop w) (periodic_loop w) fun t => ?_)
    have h1 := congrFun (congrArg Subtype.val (mem_eigenspace_toPMap_iff.1 hw)) t
    rw [zero_smul, loopOperator_apply] at h1
    have h2 : -Complex.I * deriv (w : ℝ → ℂ) t - A t ((w : ℝ → ℂ) t) = 0 := h1
    linear_combination -h2
  obtain ⟨μ, hμ, h⟩ := (regularOperator_loopOperator hA).exists_pos_le_norm_sub h0
  exact ⟨μ, hμ, by simpa using h⟩

theorem IsPeriodicField.continuous_loop (hf : IsPeriodicField f) : Continuous hf.loop :=
  continuous_iff_continuousAt.2 fun s => (hf.hasDerivAt_loop s).continuousAt

theorem IsPeriodicField.integrable_norm_loop (hf : IsPeriodicField f) (hc : HasCompactSupport f) :
    Integrable fun s => ‖hf.loop s‖ ^ 2 :=
  (hf.continuous_loop.norm.pow 2).integrable_of_hasCompactSupport
    (hc.mono fun s hs h => hs (by simp [show hf.loop s = 0 from Subtype.ext h]))

/-- The square integrals of a field over annuli, as integrals in the plane. -/
theorem IsPeriodicField.setLIntegral_enorm_sq (hf : IsPeriodicField f) {B : Set ℝ}
    (hB : MeasurableSet B) : ∫⁻ ζ : ℂ in {ζ | ζ.re ∈ B ∧ ζ.im ∈ Ico 0 1}, ‖f ζ.re ζ.im‖ₑ ^ 2 =
      ∫⁻ s in B, ‖hf.loop s‖ₑ ^ 2 := by
  have h1 : Measurable fun q : ℝ × ℝ => ‖f q.1 q.2‖ₑ ^ 2 :=
    hf.smooth.continuous.enorm.measurable.pow_const 2
  refine (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
    (hB.prod (measurableSet_Ico (a := (0 : ℝ)) (b := 1))) h1).trans ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ h1.aemeasurable]
  refine setLIntegral_congr_fun hB fun s _ => ?_
  have h2 : IntegrableOn (fun t => ‖f s t‖ ^ 2) (Icc 0 1) :=
    ((hf.continuous_right s).norm.pow 2).integrableOn_Icc
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hf.norm_loop_sq,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (h2.mono_set Ico_subset_Icc_self)
      (ae_of_all _ fun t => sq_nonneg _)]
  exact lintegral_congr fun t => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem hasCompactSupport_cylinderOperator (hc : HasCompactSupport f) :
    HasCompactSupport (cylinderOperator (fun _ => A) f) := by
  refine hc.mono' fun s hs => ?_
  by_contra h
  have h1 := notMem_tsupport_iff_eventuallyEq.1 h
  refine hs (funext fun t => ?_)
  have h2 : (fun s' => f s' t) =ᶠ[𝓝 s] fun _ => 0 := h1.mono fun s' h => congrFun h t
  rw [cylinderOperator, h2.deriv_eq, h1.self_of_nhds]
  simp

/-- **The energy** of a function with compact support. -/
theorem IsPeriodicField.integral_cylinderOperator_sq (hA : IsSymmetricLoop A)
    (hf : IsPeriodicField f) (hs : HasCompactSupport f) :
    Integrable (fun s => ‖hf.timeDerivative.loop s‖ ^ 2 + ‖loopOperator hA (hf.loop s)‖ ^ 2) ∧
      ∫ s, ‖(hf.cylinderOperator hA).loop s‖ ^ 2 =
        ∫ s, (‖hf.timeDerivative.loop s‖ ^ 2 + ‖loopOperator hA (hf.loop s)‖ ^ 2) := by
  have hL : Continuous fun s => loopOperator hA (hf.loop s) := by
    refine (hf.timeDerivative.continuous_loop.sub
      (hf.cylinderOperator hA).continuous_loop).congr fun s => ?_
    rw [Pi.sub_apply, loop_timeDerivative hA hf, add_sub_cancel_left]
  have hd (s : ℝ) : HasDerivAt (fun s => ⟪hf.loop s, loopOperator hA (hf.loop s)⟫)
      (2 * ⟪hf.timeDerivative.loop s, loopOperator hA (hf.loop s)⟫) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hf.hasDerivAt_loop s)).inner (𝕜 := ℝ)
      ((hL.tendsto s).mono_left nhdsWithin_le_nhds |>.add_const (loopOperator hA (hf.loop s)))
    rw [← two_smul ℝ (loopOperator hA (hf.loop s)), real_inner_smul_right] at h1
    refine h1.congr fun r => ?_
    have h2 := isSymmetric_loopOperator hA (hf.loop r) (hf.loop s)
    rw [slope_def_module, slope_def_field, real_inner_smul_left, inner_sub_left, inner_add_right,
      inner_add_right, ← h2, real_inner_comm (hf.loop s) (loopOperator hA (hf.loop r))]
    ring
  have h0 {s : ℝ} (h : f s = 0) : loopOperator hA (hf.loop s) = 0 := by
    rw [show hf.loop s = 0 from Subtype.ext h, map_zero]
  have hi {w : ℝ → loops} (hw : Continuous w) :
      Integrable fun s => ⟪w s, loopOperator hA (hf.loop s)⟫ :=
    (hw.inner (𝕜 := ℝ) hL).integrable_of_hasCompactSupport
      (hs.mono fun s hs h => hs (by simp only [h0 h, inner_zero_right]))
  have h1 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((hi hf.timeDerivative.continuous_loop).const_mul 2) (hi hf.continuous_loop)
  have hw := (hf.cylinderOperator hA).integrable_norm_loop (hasCompactSupport_cylinderOperator hs)
  have h2 (s : ℝ) : ‖(hf.cylinderOperator hA).loop s‖ ^ 2 +
      2 * ⟪hf.timeDerivative.loop s, loopOperator hA (hf.loop s)⟫ =
        ‖hf.timeDerivative.loop s‖ ^ 2 + ‖loopOperator hA (hf.loop s)‖ ^ 2 := by
    rw [← sub_eq_iff_eq_add.2 (loop_timeDerivative hA hf s), norm_sub_sq_real]
    exact eq_sub_iff_add_eq.1 (sub_add_eq_add_sub _ _ _)
  have h3 := (hi hf.timeDerivative.continuous_loop).const_mul 2
  simp only [← h2]
  exact ⟨hw.add h3, by rw [integral_add hw h3, h1, add_zero]⟩

/-- The bound for the nondegenerate potential itself. -/
private theorem exists_integral_le_cylinderOperator (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) :
    ∃ μ > 0, ∀ {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f), HasCompactSupport f →
      μ * ∫ s, ‖hf.loop s‖ ^ 2 ≤ ∫ s, ‖(hf.cylinderOperator hA).loop s‖ ^ 2 := by
  obtain ⟨μ, hμ, hμ'⟩ := exists_norm_le_loopOperator hA hn
  refine ⟨μ ^ 2, by positivity, fun {f} hf hs => ?_⟩
  obtain ⟨h1, h2⟩ := hf.integral_cylinderOperator_sq hA hs
  rw [h2, ← integral_const_mul]
  refine integral_mono ((hf.integrable_norm_loop hs).const_mul _) h1 fun s => ?_
  have h3 := pow_le_pow_left₀ (by positivity) (hμ' (hf.loop s)) 2
  rw [mul_pow] at h3
  exact h3.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- **The gap in square integrals** at a nondegenerate end, also for potentials near the limit. -/
theorem exists_integral_norm_loop_le (hA : IsSymmetricLoop A) (hn : IsNondegeneratePotential A) :
    ∃ ε > 0, ∃ C, ∀ {f g : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) (hg : IsPeriodicField g),
      HasCompactSupport f → HasCompactSupport g →
      (∀ s t, ‖cylinderOperator (fun _ => A) f s t‖ ≤ ‖g s t‖ + ε * ‖f s t‖) →
        ∫ s, ‖hf.loop s‖ ^ 2 ≤ C * ∫ s, ‖hg.loop s‖ ^ 2 := by
  obtain ⟨μ, hμ, h⟩ := exists_integral_le_cylinderOperator hA hn
  refine ⟨√(μ / 4), by positivity, 4 / μ, fun {f g} hf hg hfc hgc hfg => ?_⟩
  have h1 (s : ℝ) : ‖(hf.cylinderOperator hA).loop s‖ ^ 2 ≤
      2 * ‖hg.loop s‖ ^ 2 + μ / 2 * ‖hf.loop s‖ ^ 2 := by
    have hi {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) :
        IntervalIntegrable (fun t => ‖f s t‖ ^ 2) volume 0 1 :=
      ((hf.continuous_right s).norm.pow 2).intervalIntegrable 0 1
    rw [IsPeriodicField.norm_loop_sq, IsPeriodicField.norm_loop_sq, IsPeriodicField.norm_loop_sq,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi hg).const_mul 2) ((hi hf).const_mul (μ / 2))]
    refine intervalIntegral.integral_mono_on zero_le_one (hi (hf.cylinderOperator hA))
      (((hi hg).const_mul 2).add ((hi hf).const_mul (μ / 2))) fun t _ => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (hfg s t) 2).trans ?_
    have h2 : √(μ / 4) ^ 2 = μ / 4 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (‖g s t‖ - √(μ / 4) * ‖f s t‖)]
  have h2 := integral_mono
    ((hf.cylinderOperator hA).integrable_norm_loop (hasCompactSupport_cylinderOperator hfc))
    (((hg.integrable_norm_loop hgc).const_mul 2).add
      ((hf.integrable_norm_loop hfc).const_mul (μ / 2))) h1
  rw [integral_add' ((hg.integrable_norm_loop hgc).const_mul 2)
    ((hf.integrable_norm_loop hfc).const_mul (μ / 2)), integral_const_mul, integral_const_mul] at h2
  have h3 := h hf hfc
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  linarith

end FarFloer.Taubes

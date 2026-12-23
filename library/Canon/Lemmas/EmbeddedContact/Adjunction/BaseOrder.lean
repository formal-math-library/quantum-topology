/-
The order of the base curve of a holomorphic curve in a flow box.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.EmbeddedContact.Adjunction.BoxCurve
import Canon.Lemmas.RiemannSurface.Similarity.PlaneCurves

/-!
# The order of the base curve

The base of a holomorphic curve in a flow box is a holomorphic curve in the plane for a field of
complex structures which depends on the point.  So its derivative vanishes near the point, or it has
an order there.

## Main results

* `CauchyTransform.IsCurveAt.eventually_eq_zero_or_exists_pow`: the derivative of a curve in the
  plane.
* `EmbeddedContact.IsFlowBoxCurve.exists_hasOrder`: the order of the base curve.
-/

open Complex Filter Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CauchyTransform

/-- The frame of a positive structure turns no vector by more than a right angle. -/
theorem frame_re_pos {T : ℂ →L[ℝ] ℂ} {a : ℂ} (ha : 0 < (conj a * T a).im) :
    0 < (a / frame T a).re := by
  have h1 : 0 < (conj a * frame T a).re := by
    have h2 : conj a * frame T a = ((normSq a : ℂ) - I * (conj a * T a)) / 2 := by
      rw [frame_apply, normSq_eq_conj_mul_self]
      ring
    have h3 : (((normSq a : ℂ) - I * (conj a * T a)) / 2).re =
        (normSq a + (conj a * T a).im) / 2 := by
      rw [Complex.div_ofNat_re, sub_re, ofReal_re, I_mul_re]
      ring
    rw [h2, h3]
    linarith [normSq_nonneg a]
  have h2 : frame T a ≠ 0 := fun h => by simp [h] at h1
  have h3 : a / frame T a = conj (conj a * frame T a) / (normSq (frame T a) : ℂ) := by
    rw [normSq_eq_conj_mul_self, map_mul, conj_conj, mul_comm a, mul_div_mul_left _ _
      ((map_ne_zero _).2 h2)]
  rw [h3, div_ofReal_re, conj_re]
  exact div_pos h1 (normSq_pos.2 h2)

/-- The frame of a continuous field of structures is continuous. -/
theorem continuousAt_frame {X : Type*} [TopologicalSpace X] {j : X → ℂ →L[ℝ] ℂ} {x : X}
    (hj : ContinuousAt j x) : ContinuousAt (fun y => frame (j y)) x := by
  unfold frame
  exact ((continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ)).sub
    ((continuousAt_const (y := ContinuousLinearMap.mul ℝ ℂ I)).clm_comp hj)).const_smul (1 / 2 : ℝ)

/-- A field of structures that is positive at a point is positive near it. -/
theorem eventually_pos {X : Type*} [TopologicalSpace X] {j : X → ℂ →L[ℝ] ℂ} {x : X}
    (hj : ContinuousAt j x) (hpos : ∀ a ≠ 0, 0 < (conj a * j x a).im) :
    ∀ᶠ y in 𝓝 x, ∀ a ≠ 0, 0 < (conj a * j y a).im := by
  have hc : Continuous fun a : ℂ => (conj a * j x a).im :=
    continuous_im.comp (continuous_conj.mul (j x).continuous)
  obtain ⟨b, hb, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc.continuousOn
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hb' := hpos b hb0
  set κ := (conj b * j x b).im
  filter_upwards [Metric.continuousAt_iff'.1 hj κ hb'] with y hy a ha
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : κ * ‖a‖ ^ 2 ≤ (conj a * j x a).im := by
    have h2 : κ ≤ (conj ((‖a‖⁻¹ : ℝ) • a) * j x ((‖a‖⁻¹ : ℝ) • a)).im :=
      hmin (by simp [hn.ne'])
    have h3 : (conj ((‖a‖⁻¹ : ℝ) • a) * j x ((‖a‖⁻¹ : ℝ) • a)).im =
        (‖a‖⁻¹) ^ 2 * (conj a * j x a).im := by
      rw [(j x).map_smul, Complex.real_smul, Complex.real_smul, map_mul, conj_ofReal,
        show (‖a‖⁻¹ : ℝ) * conj a * ((‖a‖⁻¹ : ℝ) * j x a) = ((‖a‖⁻¹ ^ 2 : ℝ) : ℂ) *
          (conj a * j x a) by push_cast; ring, im_ofReal_mul]
    rw [h3] at h2
    calc κ * ‖a‖ ^ 2 ≤ (‖a‖⁻¹ ^ 2 * (conj a * j x a).im) * ‖a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by field_simp
  have h2 : |(conj a * (j y - j x) a).im| ≤ ‖j y - j x‖ * ‖a‖ ^ 2 := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [(j y - j x).le_opNorm a, norm_nonneg a]
  have h3 : (conj a * j y a).im = (conj a * j x a).im + (conj a * (j y - j x) a).im := by
    rw [← add_im, ← mul_add, FunLike.coe_sub, Pi.sub_apply, add_sub_cancel]
  rw [dist_eq_norm] at hy
  have h4 := mul_lt_mul_of_pos_right hy (show 0 < ‖a‖ ^ 2 by positivity)
  linarith [(abs_le.1 h2).1]

/-- The derivative of a curve in the plane vanishes near the point or is a power in the frame of the
structures. -/
theorem IsCurveAt.eventually_eq_zero_or_exists_pow {J : ℂ × ℂ → ℂ →L[ℝ] ℂ} {Q : ℂ → ℂ} {ζ₀ : ℂ}
    (h : IsCurveAt J Q ζ₀) :
    (∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ Q ζ = 0) ∨ ∃ (m : ℕ) (q : ℂ → ℂ), q ζ₀ ≠ 0 ∧
      (∀ᶠ ζ in 𝓝 ζ₀, ContinuousAt q ζ) ∧ (∀ᶠ ζ in 𝓝 ζ₀,
        frame (J (ζ, Q ζ)) (fderiv ℝ Q ζ 1) = (ζ - ζ₀) ^ m * q ζ) ∧
      HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m := by
  obtain ⟨c, hce⟩ := exists_equation_fderiv h
  have hv : ∀ᶠ z in 𝓝 ζ₀, ContDiffAt ℝ 2 (fun z => fderiv ℝ Q z 1) z := by
    filter_upwards [h.smooth.eventually (by simp)] with z hz
    exact (hz.fderiv_right (m := 2) le_rfl).clm_apply contDiffAt_const
  refine (eventually_eq_zero_or_exists_pow_of_field h.contDiffAt_field h.sq_field h.positive hv
    hce).imp (fun h0 => ?_) fun ⟨m, q, hq, hqc, hqm⟩ => ⟨m, q, hq, hqc, hqm, ?_⟩
  · filter_upwards [h0, h.equation] with z h1 hz
    ext a
    rw [show a = a.re • (1 : ℂ) + a.im • I by simp [Complex.real_smul, Complex.re_add_im], map_add,
      map_smul, map_smul, hz, h1, map_zero]
    simp
  · have h1 : HasOrder (fun ζ => frame (J (ζ, Q ζ)) (fderiv ℝ Q ζ 1)) ζ₀ m := by
      have h2 := (BorderedFloer.Strips.Adjunction.hasOrder_sub_pow ζ₀ m).mul
        (BorderedFloer.Strips.Adjunction.hasOrder_zero_of_ne hqc hq)
      rw [add_zero] at h2
      exact h2.congr (eventually_nhdsWithin_of_eventually_nhds hqm)
    refine h1.of_re_div_pos (eventually_nhdsWithin_of_eventually_nhds
      (hv.mono fun z hz => hz.continuousAt)) ?_
    filter_upwards [h1.eventually_ne_zero, eventually_nhdsWithin_of_eventually_nhds
      (eventually_pos h.contDiffAt_field.continuousAt h.positive)] with z h2 h3
    exact frame_re_pos (h3 _ fun h4 => h2 (by rw [h4, map_zero]))

end CauchyTransform

namespace EmbeddedContact

open CauchyTransform

variable {j : ℝ × ℂ → ℂ →L[ℝ] ℂ} {l : ℂ → ℂ →L[ℝ] ℝ} {W Q : ℂ → ℂ} {ζ₀ : ℂ}

/-- The base curve is holomorphic for a field of structures of the plane. -/
theorem IsFlowBoxCurve.isCurveAt (h : IsFlowBoxCurve j l W Q ζ₀) :
    IsCurveAt (fun p : ℂ × ℂ => j ((W p.1).im, p.2)) Q ζ₀ := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ((W p.1).im, p.2)) (ζ₀, Q ζ₀) :=
    (Complex.imCLM.contDiff.contDiffAt.comp _
      (ContDiffAt.comp (ζ₀, Q ζ₀) h.contDiffAt contDiffAt_fst)).prodMk contDiffAt_snd
  exact {
    smooth := h.contDiffAt_base.of_le ENat.LEInfty.out
    field := (ContDiffAt.comp (g := j) (ζ₀, Q ζ₀) h.contDiffAt_field h1).of_le ENat.LEInfty.out
    sq := h1.continuousAt.eventually h.apply_apply
    positive := h.pos
    equation := h.equation_base }

/-- The derivative of the base curve vanishes near the point or is a power in the frame of the
structures. -/
theorem IsFlowBoxCurve.eventually_eq_zero_or_exists_pow (h : IsFlowBoxCurve j l W Q ζ₀) :
    (∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ Q ζ = 0) ∨ ∃ (m : ℕ) (q : ℂ → ℂ), q ζ₀ ≠ 0 ∧
      (∀ᶠ ζ in 𝓝 ζ₀, ContinuousAt q ζ) ∧ (∀ᶠ ζ in 𝓝 ζ₀,
        frame (j ((W ζ).im, Q ζ)) (fderiv ℝ Q ζ 1) = (ζ - ζ₀) ^ m * q ζ) ∧
      HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m :=
  h.isCurveAt.eventually_eq_zero_or_exists_pow

/-- **The order of the base curve.** -/
theorem IsFlowBoxCurve.exists_hasOrder (h : IsFlowBoxCurve j l W Q ζ₀) :
    (∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ Q ζ = 0) ∨ ∃ m : ℕ, HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m :=
  h.eventually_eq_zero_or_exists_pow.imp_right fun ⟨m, _, _, _, _, hm⟩ => ⟨m, hm⟩

end EmbeddedContact

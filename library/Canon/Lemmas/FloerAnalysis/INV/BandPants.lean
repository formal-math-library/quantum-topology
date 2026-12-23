/-
A round pair of pants between the core of a band and a translate, with a narrow hole.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Pants in a band

The round annulus between the radii `1 / 4` and `3` is wrapped round a band, the angle squeezed
towards the positive axis, so that the outer circle covers the core and the inner one a translate.
The round hole about `1` then lies in an arbitrarily narrow sector, and is the image of the left
circle of a disc in that sector whose centre lies over the angle zero.

## Main results

* `FloerAnalysis.INV.exists_isDisc_of_immersion`: an immersed disc or its mirror is a disc.
* `FloerAnalysis.INV.exists_bandPants`: the pants and the disc.
-/

open Set Function Metric Topology Filter Complex
open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

noncomputable section

namespace FloerAnalysis.INV

open Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- An injective immersion of a connected open set symmetric about the real axis is a disc,
directly or after conjugation. -/
theorem exists_isDisc_of_immersion {Q : ℂ → S} {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O)
    (hsym : ∀ z ∈ O, conj z ∈ O) (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q O) (hinj : InjOn Q O)
    (hd : ∀ z ∈ O, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z)) :
    ∃ κ : ℂ → ℂ, (κ = id ∨ κ = fun z => conj z) ∧ BP.IsDisc (Q ∘ κ) O := by
  set D : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z : ℂ →L[ℝ] ℂ).det with hD
  have hne : ∀ z ∈ O, D z ≠ 0 := fun z hz h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hd z hz (hv.trans (map_zero _).symm))
  set Op : Set ℂ := {z ∈ O | 0 < D z}
  set Om : Set ℂ := {z ∈ O | D z < 0}
  have hopen : IsOpen Op ∧ IsOpen Om := by
    refine ⟨isOpen_iff_mem_nhds.2 fun z hz => ?_, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · filter_upwards [HS.eventually_det_sign hO hQ hd hz.1, hO.mem_nhds hz.1] with w hw hwO
      exact ⟨hwO, hw.2 hz.2⟩
    · filter_upwards [HS.eventually_det_sign hO hQ hd hz.1, hO.mem_nhds hz.1] with w hw hwO
      exact ⟨hwO, (hne w hwO).lt_or_gt.resolve_right fun h => not_lt.2 (hw.1 h).le hz.2⟩
  have hcases : O ⊆ Op ∨ O ⊆ Om := hc.subset_or_subset hopen.1 hopen.2
    (disjoint_left.2 fun z hz hz' => not_lt.2 hz.2.le hz'.2)
    fun z hz => (hne z hz).lt_or_gt.symm.imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  rcases hcases with hp | hm
  · exact ⟨id, Or.inl rfl, ⟨hO, hQ, hinj, fun z hz => (hp hz).2⟩⟩
  · set κ : ℂ → ℂ := fun z => conj z
    have hlin : κ = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) := rfl
    refine ⟨κ, Or.inr rfl, ⟨hO, hQ.comp ?_ hsym,
      hinj.comp (fun a _ b _ h => RingHom.injective _ h) hsym, fun z hz => ?_⟩⟩
    · rw [hlin]
      exact (ContinuousLinearMap.contMDiff _).contMDiffOn
    · have hm1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q (κ z) :=
        (hQ.contMDiffAt (hO.mem_nhds (hsym z hz))).mdifferentiableAt (by simp)
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ z := by
        rw [hlin]; exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt
      rw [mfderiv_comp z hm1 hm2, mfderiv_eq_fderiv, hlin, ContinuousLinearMap.fderiv]
      have key : ∀ f : ℂ →ₗ[ℝ] ℂ, LinearMap.det f < 0 →
          0 < LinearMap.det (f ∘ₗ Complex.conjAe.toLinearMap) := fun f hf => by
        rw [LinearMap.det_comp, Complex.det_conjAe]
        linarith
      exact key _ (hm (hsym z hz)).2

/-- The plane shrunk by the factor `lam` towards the real axis. -/
def squeezeIm (lam : ℝ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (1 : ℂ) + (lam • imCLM).smulRight I

@[simp] theorem squeezeIm_re (lam : ℝ) (z : ℂ) : (squeezeIm lam z).re = z.re := by
  simp [squeezeIm]

@[simp] theorem squeezeIm_im (lam : ℝ) (z : ℂ) : (squeezeIm lam z).im = lam * z.im := by
  simp [squeezeIm]

/-- The squeeze is injective. -/
theorem injective_squeezeIm {lam : ℝ} (hlam : lam ≠ 0) : Injective (squeezeIm lam) := fun a b h =>
  Complex.ext (by simpa using congrArg Complex.re h)
    (mul_left_cancel₀ hlam (by simpa using congrArg Complex.im h))

variable {G : ℝ × ℝ → S}

/-- The band read in squeezed polar coordinates, the radii `1 / 4` and `3` going to the heights
`σ` and `0`. -/
def bandPolar (G : ℝ × ℝ → S) (σ lam : ℝ) (z : ℂ) : S :=
  G (arg (squeezeIm lam z), σ * (3 - ‖z‖) / (11 / 4))

omit [RiemannSurface S] in
/-- Band coordinates see an angle through its point of the circle only. -/
theorem band_eq_of_exp (hG : IsBand G) {θ θ' t : ℝ} (h : Circle.exp θ = Circle.exp θ') :
    G (θ, t) = G (θ', t) := by
  obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 h
  exact hG.periodic_int k θ' t

omit [RiemannSurface S] in
/-- Near a point other than the origin the polar map is the band after a smooth map of the plane
with injective derivative. -/
theorem bandPolar_spec (hG : IsBand G) {σ lam : ℝ} (hσ : σ ≠ 0) (hlam : lam ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ ≠ 0) :
    ∃ Ψ : ℂ → ℝ × ℝ, ∃ L : ℂ →L[ℝ] ℝ × ℝ, ContDiffAt ℝ ∞ Ψ z₀ ∧ HasFDerivAt Ψ L z₀ ∧
      Injective L ∧ (Ψ z₀).2 = σ * (3 - ‖z₀‖) / (11 / 4) ∧
      bandPolar G σ lam =ᶠ[𝓝 z₀] G ∘ Ψ := by
  set T := squeezeIm lam
  have hT0 : T z₀ ≠ 0 := fun h => hz₀ (injective_squeezeIm hlam (h.trans (map_zero T).symm))
  set w₀ := T z₀
  have hone : T z₀ * w₀⁻¹ ∈ slitPlane := by
    rw [mul_inv_cancel₀ hT0]; exact one_mem_slitPlane
  set a : ℂ → ℝ := fun z => (log (T z * w₀⁻¹)).im + arg w₀ with ha
  have hmul : HasFDerivAt (fun z => T z * w₀⁻¹) ((w₀⁻¹ : ℂ) • T) z₀ := by
    simpa [mul_comm] using T.hasFDerivAt.const_mul w₀⁻¹
  have hlog : HasFDerivAt (fun z => log (T z * w₀⁻¹)) ((w₀⁻¹ : ℂ) • T) z₀ := by
    have h1 : HasFDerivAt log (ContinuousLinearMap.id ℝ ℂ) (T z₀ * w₀⁻¹) := by
      have := (hasStrictDerivAt_log hone).hasDerivAt.complexToReal_fderiv
      rw [mul_inv_cancel₀ hT0, inv_one, one_smul] at this
      rw [mul_inv_cancel₀ hT0]
      exact this
    have h2 := h1.comp z₀ hmul
    rw [ContinuousLinearMap.id_comp] at h2
    exact h2
  have hda : HasFDerivAt a (imCLM.comp ((w₀⁻¹ : ℂ) • T)) z₀ :=
    (imCLM.hasFDerivAt.comp z₀ hlog).add_const _
  have hca : ContDiffAt ℝ ∞ a z₀ :=
    ((imCLM.contDiff.contDiffAt.comp z₀ (((contDiffAt_log hone).restrict_scalars ℝ).comp z₀
      (T.contDiff.contDiffAt.mul contDiffAt_const)))).add contDiffAt_const
  set b : ℂ → ℝ := fun z => σ * (3 - ‖z‖) / (11 / 4) with hb
  obtain ⟨Ln, hLn, hLn'⟩ : ∃ Ln : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z : ℂ => ‖z‖) Ln z₀ ∧
      ∀ v, Ln v = 0 → ⟪z₀, v⟫ = 0 := by
    have h := (hasStrictFDerivAt_norm_sq z₀).hasFDerivAt.sqrt (by positivity)
    refine ⟨_, h.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      (Real.sqrt_sq (norm_nonneg z)).symm), fun v hv => ?_⟩
    simp [hz₀] at hv ⊢
    linarith
  have hdb : HasFDerivAt b ((σ / (11 / 4)) • -Ln) z₀ := by
    have := (hLn.const_sub 3).const_mul (σ / (11 / 4))
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [hb]; ring)
  have hcb : ContDiffAt ℝ ∞ b z₀ := by
    have := contDiffAt_norm ℝ (n := (∞ : ℕ∞ω)) hz₀
    simp only [hb]
    fun_prop
  refine ⟨fun z => (a z, b z), _, hca.prodMk hcb, hda.prodMk hdb, ?_, rfl, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : (w₀⁻¹ * T v).im = 0 := by simpa using congrArg Prod.fst hv
    have h2 : Ln v = 0 := by
      have := congrArg Prod.snd hv
      simpa [hσ] using this
    set c := (w₀⁻¹ * T v).re
    have hc : w₀⁻¹ * T v = (c : ℂ) := Complex.ext rfl (by simp [h1])
    have hv' : v = c • z₀ := injective_squeezeIm hlam (by
      rw [map_smul, real_smul, ← hc]
      field_simp
      rfl)
    have h3 := hLn' v h2
    rw [hv', inner_smul_right, real_inner_self_eq_norm_sq] at h3
    have : c = 0 := by simpa [hz₀] using h3
    rw [hv', this, zero_smul]
  · have hnear : ∀ᶠ z in 𝓝 z₀, T z ≠ 0 :=
      T.continuous.continuousAt.eventually_ne hT0
    filter_upwards [hnear] with z hz
    refine band_eq_of_exp hG ?_
    apply Circle.ext
    have hexp : ∀ w : ℂ, w ≠ 0 → exp (arg w * I) = w / (‖w‖ : ℂ) := fun w hw =>
      (eq_div_iff (by simpa using hw)).2 ((mul_comm _ _).trans (norm_mul_exp_arg_mul_I w))
    simp only [Circle.coe_exp, ha, log_im]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp _ hz,
      hexp _ (mul_ne_zero hz (inv_ne_zero hT0)), hexp _ hT0, norm_mul, norm_inv]
    push_cast
    have h0 : (‖w₀‖ : ℂ) ≠ 0 := by simpa using hT0
    field_simp

/-- The round ball which the hole's disc occupies. -/
theorem narrowBall_bounds {z : ℂ} (hz : z ∈ closedBall (9 / 8 : ℂ) (1 / 2)) :
    5 / 8 ≤ z.re ∧ z ≠ 0 ∧ ‖z‖ ≤ 13 / 8 := by
  rw [mem_closedBall_iff_norm] at hz
  have h1 := (abs_re_le_norm (z - 9 / 8)).trans hz
  have h2 : (z - 9 / 8 : ℂ).re = z.re - 9 / 8 := by simp
  rw [h2, abs_le] at h1
  refine ⟨by linarith, fun h => by rw [h] at h1; simp at h1; linarith, ?_⟩
  have h3 := norm_le_norm_add_norm_sub' z (9 / 8 : ℂ)
  norm_num at h3
  linarith

/-- A small squeeze brings the ball of the hole within any sector about the positive axis. -/
theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ z ∈ closedBall (9 / 8 : ℂ) (1 / 2), |arg (squeezeIm lam z)| < δ := by
  set K : Set ℂ := closedBall (9 / 8) (1 / 2)
  have hev : ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ z ∈ K, |arg (squeezeIm lam z)| < δ := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : Continuous fun q : ℝ × ℂ => squeezeIm q.1 q.2 := by
      simp only [squeezeIm, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
      fun_prop
    have h0 : squeezeIm 0 z = (z.re : ℂ) := Complex.ext (by simp) (by simp)
    have hslit : squeezeIm 0 z ∈ slitPlane := by
      rw [h0, ofReal_mem_slitPlane]; linarith [(narrowBall_bounds hz).1]
    have hca : ContinuousAt (fun q : ℝ × ℂ => |arg (squeezeIm q.1 q.2)|) (0, z) :=
      (ContinuousAt.comp (f := fun q : ℝ × ℂ => squeezeIm q.1 q.2) (x := (0, z))
        (continuousAt_arg hslit) hc.continuousAt).abs
    refine hca.eventually_lt continuousAt_const ?_
    rw [h0, arg_ofReal_of_nonneg (by linarith [(narrowBall_bounds hz).1]), abs_zero]
    exact hδ
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ρ / 2, half_pos hρ, hρ' (by
    rw [dist_zero_right, Real.norm_of_nonneg (half_pos hρ).le]; linarith)⟩

omit [RiemannSurface S] in
/-- Within the heights of a band the polar map is injective. -/
theorem injOn_bandPolar (hG : IsBand G) {σ lam : ℝ} (hσ : σ ≠ 0) (hlam : lam ≠ 0) {U : Set ℂ}
    (hne : ∀ z ∈ U, z ≠ 0) (hh : ∀ z ∈ U, |σ * (3 - ‖z‖) / (11 / 4)| < 1) :
    InjOn (bandPolar G σ lam) U := fun z hz z' hz' he => by
  have hunit : ∀ w : ℂ, w ≠ 0 → (Circle.exp (arg w) : ℂ) = w / (‖w‖ : ℂ) := fun w hw => by
    rw [Circle.coe_exp]
    exact (eq_div_iff (by simpa using hw)).2 ((mul_comm _ _).trans (norm_mul_exp_arg_mul_I w))
  have hsq0 : ∀ z : ℂ, z ≠ 0 → squeezeIm lam z ≠ 0 := fun z hz h =>
    hz (injective_squeezeIm hlam (h.trans (map_zero (squeezeIm lam)).symm))
  obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hh z hz) (hh z' hz') he
  have hn : ‖z‖ = ‖z'‖ := by
    field_simp at h2
    linarith
  have he' : Circle.exp (arg (squeezeIm lam z)) = Circle.exp (arg (squeezeIm lam z')) :=
    Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  have hw := congrArg (Subtype.val : Circle → ℂ) he'
  rw [hunit _ (hsq0 z (hne z hz)), hunit _ (hsq0 z' (hne z' hz'))] at hw
  set c : ℝ := ‖squeezeIm lam z'‖ / ‖squeezeIm lam z‖
  have hz'z : z' = c • z := injective_squeezeIm hlam (by
    rw [map_smul, real_smul]
    have h1 : (‖squeezeIm lam z‖ : ℂ) ≠ 0 := by simpa using hsq0 z (hne z hz)
    have h1' : (‖squeezeIm lam z'‖ : ℂ) ≠ 0 := by simpa using hsq0 z' (hne z' hz')
    simp only [c, ofReal_div]
    field_simp at hw ⊢
    linear_combination -hw)
  have hc0 : 0 ≤ c := by positivity
  have : c = 1 := by
    have h3 := congrArg norm hz'z
    rw [norm_smul, Real.norm_of_nonneg hc0, ← hn] at h3
    nlinarith [norm_pos_iff.2 (hne z hz)]
  rw [hz'z, this, one_smul]

omit [RiemannSurface S] in
/-- The polar map carries a round circle about the origin onto a translate of the core. -/
theorem image_sphere_bandPolar (hG : IsBand G) {σ lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    bandPolar G σ lam '' sphere 0 r = range fun θ => G (θ, σ * (3 - r) / (11 / 4)) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨arg (squeezeIm lam z), by simp [bandPolar, hz]⟩
  · rintro _ ⟨θ, rfl⟩
    set u : ℂ := squeezeIm lam⁻¹ (Circle.exp θ)
    have hu : squeezeIm lam u = Circle.exp θ :=
      Complex.ext (by simp [u]) (by simp [u, hlam.ne'])
    have hu0 : u ≠ 0 := fun h => by
      rw [h, map_zero] at hu
      exact Circle.coe_ne_zero _ hu.symm
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    refine ⟨(r / ‖u‖) • u, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    · have hn : ‖(r / ‖u‖) • u‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      simp only [bandPolar, hn]
      refine band_eq_of_exp hG ?_
      rw [map_smul, hu, real_smul, arg_real_mul _ (by positivity), Circle.exp_arg]

omit [RiemannSurface S] in
/-- The polar map is an immersion within the heights of the band. -/
theorem contMDiffOn_bandPolar (hG : IsBand G) {σ lam : ℝ} (hσ : σ ≠ 0) (hlam : lam ≠ 0)
    {U : Set ℂ} (hne : ∀ z ∈ U, z ≠ 0) (hh : ∀ z ∈ U, |σ * (3 - ‖z‖) / (11 / 4)| < 1) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (bandPolar G σ lam) U ∧
      ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (bandPolar G σ lam) z) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;>
    obtain ⟨Ψ, L, hΨ, hL, hLi, h2, heq⟩ := bandPolar_spec hG hσ hlam (hne z hz)
  · exact ((hG.contMDiff.contMDiffAt.comp z hΨ.contMDiffAt).congr_of_eventuallyEq
      heq).contMDiffWithinAt
  · rw [heq.mfderiv_eq, mfderiv_comp z (hG.contMDiff.mdifferentiableAt (by simp))
      hL.differentiableAt.mdifferentiableAt, hL.hasMFDerivAt.mfderiv]
    exact (hG.bandDeriv_injective (by rw [h2]; exact hh z hz)).comp hLi

/-- **Pants in a band.**  For a height `σ` and a width `δ` there are pants between the core and
the translate at height `σ` whose hole is the left circle of a disc that lies over the angles of
absolute value at most `δ`, with centre over the angle zero. -/
theorem exists_bandPants [CompactSpace S] (hG : IsBand G) {σ δ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1 / 4)
    (hδ : 0 < δ) :
    ∃ (U : Set ℂ) (P : ℂ → S) (ψ : ℂ → S) (O : Set ℂ),
      IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn P U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U ∧
      (∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) ∧
      P '' sphere 0 3 = range (fun θ => G (θ, 0)) ∧
      P '' sphere 0 (1 / 4) = range (fun θ => G (θ, σ)) ∧
      P '' sphere 1 (1 / 4) = range (BP.discCircle ψ (-(1 / 2))) ∧
      P '' Manifold3.discWithHoles 2 ⊆ G '' (univ ×ˢ Icc 0 σ) ∧
      ψ 0 ∉ P '' Manifold3.discWithHoles 2 ∧
      BP.IsDisc ψ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧
      ψ '' closedBall (0 : ℂ) 2 ⊆ G '' (Icc (-δ) δ ×ˢ Ioo 0 σ) ∧
      ψ 0 = G (0, σ * (15 / 22)) := by
  set K : Set ℂ := closedBall (9 / 8) (1 / 2)
  obtain ⟨lam, hlam, harg⟩ := exists_squeeze hδ
  set P : ℂ → S := bandPolar G σ lam with hP
  set U : Set ℂ := {z | 1 / 8 < ‖z‖ ∧ ‖z‖ < 4}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by norm_num [U, h] at hz
  have hh : ∀ z ∈ U, |σ * (3 - ‖z‖) / (11 / 4)| < 1 := fun z hz => by
    rw [abs_lt]
    constructor <;> nlinarith [hz.1, hz.2]
  obtain ⟨hPsm, hPd⟩ := contMDiffOn_bandPolar hG hσ.ne' hlam.ne' hne hh
  have hinj : InjOn P U := injOn_bandPolar hG hσ.ne' hlam.ne' hne hh
  have hpants : ∀ z ∈ Manifold3.discWithHoles 2, 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 := fun z hz => by
    refine ⟨?_, hz.1.trans (by norm_num)⟩
    simpa using hz.2 0 two_pos
  have hsubU : Manifold3.discWithHoles 2 ⊆ U := fun z hz =>
    ⟨by linarith [(hpants z hz).1], by linarith [(hpants z hz).2]⟩
  -- the disc
  set A : ℂ → ℂ := fun ζ => 9 / 8 + (1 / 4 : ℂ) * ζ with hA
  set O : Set ℂ := ball 0 (12 / 5)
  have hAO : ∀ ζ ∈ O, A ζ ∈ U := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    have h1 := norm_le_norm_add_norm_sub' (9 / 8 : ℂ) (A ζ)
    have h2 := norm_le_norm_add_norm_sub' (A ζ) (9 / 8 : ℂ)
    have h3 : ‖A ζ - 9 / 8‖ = ‖ζ‖ / 4 := by simp [hA]; ring
    rw [norm_sub_rev, h3] at h1
    rw [h3] at h2
    norm_num at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hA' : ∀ ζ, HasFDerivAt A ((1 / 4 : ℂ) • ContinuousLinearMap.id ℝ ℂ) ζ := fun ζ => by
    simpa [hA] using ((hasFDerivAt_id ζ).const_mul (1 / 4 : ℂ)).const_add (9 / 8 : ℂ)
  have hAsm : ContDiff ℝ ∞ A := by simp only [hA]; fun_prop
  have hAi : Injective A := fun a b h => by simpa [hA] using h
  obtain ⟨κ, hκ, hψ⟩ := exists_isDisc_of_immersion (Q := P ∘ A) (O := O) isOpen_ball
    (convex_ball _ _).isPreconnected (fun z hz => by simpa [O] using hz)
    (hPsm.comp hAsm.contMDiff.contMDiffOn hAO) (hinj.comp hAi.injOn hAO) fun ζ hζ => by
      rw [mfderiv_comp ζ ((hPsm.contMDiffAt (hU.mem_nhds (hAO ζ hζ))).mdifferentiableAt (by simp))
        (hA' ζ).differentiableAt.mdifferentiableAt, (hA' ζ).hasMFDerivAt.mfderiv]
      refine (hPd _ (hAO ζ hζ)).comp fun (a b : ℂ) h => ?_
      have h' : (1 / 4 : ℂ) • a = (1 / 4 : ℂ) • b := h
      exact (mul_left_cancel₀ (a := (1 / 4 : ℂ)) (by norm_num) h' : @Eq ℂ a b)
  have hκ0 : ∀ z, ‖κ z‖ = ‖z‖ := fun z => by rcases hκ with rfl | rfl <;> simp
  have hκc : κ '' sphere (-(1 / 2)) 1 = sphere (-(1 / 2) : ℂ) 1 := by
    rcases hκ with rfl | rfl
    · exact image_id _
    · ext z
      refine ⟨?_, fun hz => ⟨conj z, ?_, by simp⟩⟩
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_iff_norm] at hw ⊢
        rw [← norm_conj]
        simpa [map_ofNat] using hw
      · rw [mem_sphere_iff_norm] at hz ⊢
        rw [← norm_conj]
        simpa [map_ofNat] using hz
  have hball : closedBall (0 : ℂ) 2 ⊆ O := closedBall_subset_ball (by norm_num)
  have hAκ : ∀ ζ ∈ closedBall (0 : ℂ) 2, A (κ ζ) ∈ K := fun ζ hζ => by
    rw [mem_closedBall_zero_iff] at hζ
    rw [mem_closedBall_iff_norm]
    have : ‖A (κ ζ) - 9 / 8‖ = ‖κ ζ‖ / 4 := by simp [hA]; ring
    rw [this, hκ0]
    linarith
  have h98 : P (A (κ 0)) = G (0, σ * (15 / 22)) := by
    have h0 : κ 0 = 0 := norm_eq_zero.1 (by rw [hκ0]; simp)
    have hz : A 0 = ((9 / 8 : ℝ) : ℂ) := by simp [hA]
    have hs : squeezeIm lam ((9 / 8 : ℝ) : ℂ) = ((9 / 8 : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp)
    rw [h0, hz]
    simp only [hP, bandPolar, hs, arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8),
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8)]
    exact congrArg G (Prod.ext rfl (by ring))
  refine ⟨U, P, P ∘ A ∘ κ, O, hU, hsubU, hinj, hPsm, hPd, ?_, ?_, ?_, ?_, ?_, hψ, hball, ?_, h98⟩
  · rw [hP, image_sphere_bandPolar hG hlam (by norm_num)]; norm_num
  · rw [hP, image_sphere_bandPolar hG hlam (by norm_num)]
    refine congrArg range (funext fun θ => congrArg G (Prod.ext rfl ?_))
    ring
  · rw [BP.range_discCircle, image_comp, image_comp, hκc]
    refine congrArg (P '' ·) (Subset.antisymm (fun w hw => ⟨4 * (w - 9 / 8), ?_, ?_⟩) ?_)
    · rw [mem_sphere_iff_norm] at hw ⊢
      rw [show 4 * (w - 9 / 8 : ℂ) - -(1 / 2) = 4 * (w - 1) by ring, norm_mul, hw]
      norm_num
    · simp only [hA]; ring
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_sphere_iff_norm] at hw ⊢
      rw [show A w - 1 = (1 / 4 : ℂ) * (w - -(1 / 2)) by simp [hA]; ring, norm_mul, hw]
      norm_num
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(arg (squeezeIm lam z), σ * (3 - ‖z‖) / (11 / 4)),
      ⟨mem_univ _, by constructor <;> nlinarith [(hpants z hz).1, (hpants z hz).2]⟩, rfl⟩
  · rintro ⟨z, hz, he⟩
    have h0 : κ 0 = 0 := norm_eq_zero.1 (by rw [hκ0]; simp)
    have hzz : z = A (κ 0) := hinj (hsubU hz) (hAO _ (by simp [h0, O])) he
    have := hz.2 1 one_lt_two
    rw [hzz, h0] at this
    norm_num [hA] at this
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hzK := hAκ ζ hζ
    have hn : 5 / 8 ≤ ‖A (κ ζ)‖ := (narrowBall_bounds hzK).1.trans (re_le_norm _)
    refine ⟨(arg (squeezeIm lam (A (κ ζ))), σ * (3 - ‖A (κ ζ)‖) / (11 / 4)),
      ⟨?_, ?_, ?_⟩, rfl⟩
    · exact ⟨(abs_lt.1 (harg _ hzK)).1.le, (abs_lt.1 (harg _ hzK)).2.le⟩
    · nlinarith [(narrowBall_bounds hzK).2.2]
    · nlinarith

end FloerAnalysis.INV

end

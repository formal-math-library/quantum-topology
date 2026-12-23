/-
Coordinates along a circle on a surface that straighten a multiple of its velocity.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.WirtingerMap
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening

/-!
# Directions along a circle

Near each point of a smoothly embedded circle of a Riemann surface there are coordinates that make
the circle real and whose derivative along it is complex linear and takes a given constant real
multiple of the velocity to one.  With them framings of tori glued from the circle extend.

## Main results

* `FarFloer.Signs.exists_directionStraightening`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {c : Circle → S}

omit [RiemannSurface S] in
/-- A smooth closed curve is smooth in the angle from each of its parameters. -/
theorem contMDiff_shifted_angle (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (s : Circle) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (s * Circle.exp θ) := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  simp_rw [← Circle.exp_add]
  exact hc.comp (contDiff_const.add contDiff_id).contMDiff

/-- In the chart at one point the derivative of the curve at another is a multiple of its velocity
there, by the factor of the chart. -/
theorem deriv_chartAt_comp_eq_mul
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) {p : S} {s : Circle}
    (hs : c s ∈ (chartAt ℂ p).source) {μ : ℂ}
    (hμ : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (c s) v = μ * v) :
    deriv (fun t : ℝ => chartAt ℂ p (c (s * Circle.exp t))) 0 = μ * velocity c s := by
  set f : ℝ → S := fun t => c (s * Circle.exp t) with hf
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f 0 :=
    (contMDiff_shifted_angle hc s).mdifferentiable (by simp) 0
  have hf0 : f 0 = c s := by simp [hf]
  have h := HasMFDerivAt.comp (0 : ℝ) (show HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (f 0)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (c s)) by
      rw [hf0]
      exact (FloerAnalysis.Beltrami.mfderiv_chartAt_apply hs).1.hasMFDerivAt) hfd.hasMFDerivAt
  let L : ℝ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (c s)).comp
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f 0)
  have h' : HasFDerivAt (chartAt ℂ p ∘ f) L 0 := hasMFDerivAt_iff_hasFDerivAt.1 h
  show deriv (chartAt ℂ p ∘ f) 0 = _
  rw [h'.hasDerivAt.deriv, FloerAnalysis.MOV.velocity_eq_mfderiv hfd]
  exact hμ _

/-- **Coordinates for a direction along a circle.**  Near a point of an embedded circle there are
coordinates in which it is real and whose derivative at its points takes a given real multiple of
the velocity to one and is complex linear. -/
theorem exists_directionStraightening
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) (hcc : Continuous c)
    (hinj : Function.Injective c) (hv : ∀ s, velocity c s ≠ 0) {r : ℝ} (hr : r ≠ 0) {ξ : S → ℂ}
    (hξ : ∀ s, ξ (c s) = (r : ℂ) * velocity c s) {p : S} (hp : p ∈ range c) :
    ∃ ψ : OpenPartialHomeomorph S ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ range c, ∀ v : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ range c ↔ (ψ q).im = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex S
  obtain ⟨s₀, rfl⟩ := hp
  set z := chartAt ℂ (c s₀) with hz
  obtain ⟨W, hWo, hW0, hγ⟩ :=
    FloerAnalysis.TorusChart.exists_contDiffOn_chartAt_comp (s := s₀) hc
  set γ : ℝ → ℂ := fun θ => z (c (s₀ * Circle.exp θ)) with hγdef
  set G : ℂ → ℂ := fun w => γ w.re + w.im • (Complex.I * deriv γ w.re) with hG
  set U : Set ℂ := Complex.re ⁻¹' W with hU
  have hUo : IsOpen U := hWo.preimage Complex.continuous_re
  have hU0 : (0 : ℂ) ∈ U := by simpa [hU] using hW0
  have hγ' : ContDiffOn ℝ ∞ (deriv γ) W :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hWo).1 hγ).2
  have hGs : ContDiffOn ℝ ∞ G U :=
    (hγ.comp Complex.reCLM.contDiff.contDiffOn fun w hw => hw).add
      (Complex.imCLM.contDiff.contDiffOn.smul
        (contDiffOn_const.mul (hγ'.comp Complex.reCLM.contDiff.contDiffOn fun w hw => hw)))
  -- along the real axis the derivative is the velocity of the curve read in the chart
  have hGd : ∀ θ ∈ W, HasFDerivAt G
      ((deriv γ θ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (θ : ℂ) := fun θ hθ => by
    have h1 : HasFDerivAt (fun w : ℂ => γ w.re)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ θ)).comp Complex.reCLM) (θ : ℂ) := by
      have hd : HasDerivAt γ (deriv γ θ) (Complex.reCLM (θ : ℂ)) := by
        simpa using ((hγ.contDiffAt (hWo.mem_nhds hθ)).differentiableAt (by simp)).hasDerivAt
      exact hd.hasFDerivAt.comp (θ : ℂ) Complex.reCLM.hasFDerivAt
    have hd2 : HasFDerivAt (fun w : ℂ => Complex.I * deriv γ w.re)
        (fderiv ℝ (fun w : ℂ => Complex.I * deriv γ w.re) (θ : ℂ)) (θ : ℂ) :=
      (((contDiffOn_const.mul
        (hγ'.comp Complex.reCLM.contDiff.contDiffOn fun w hw => hw)).contDiffAt
          (hUo.mem_nhds (show (θ : ℂ) ∈ U by simpa [hU] using hθ))).differentiableAt
            (by simp)).hasFDerivAt
    have h2 := Complex.imCLM.hasFDerivAt.smul hd2
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.ofReal_im, Complex.ofReal_re, zero_smul, zero_add, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.id_apply, Complex.real_smul, smul_eq_mul]
    linear_combination (deriv γ θ) * (Complex.re_add_im v)
  have hγne : ∀ θ ∈ W, c (s₀ * Circle.exp θ) ∈ z.source → deriv γ θ ≠ 0 ∧
      ∃ μ : ℂ, μ ≠ 0 ∧
        (∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (c (s₀ * Circle.exp θ)) v = μ * v) ∧
        deriv γ θ = μ * velocity c (s₀ * Circle.exp θ) := fun θ _ hsrc => by
    obtain ⟨μ, hμ0, hμ⟩ := (FloerAnalysis.Beltrami.mfderiv_chartAt_apply hsrc).2
    have he : deriv γ θ = μ * velocity c (s₀ * Circle.exp θ) := by
      rw [← deriv_chartAt_comp_eq_mul hc hsrc hμ]
      have h := deriv_comp_const_add γ θ 0
      rw [add_zero] at h
      rw [← h]
      refine congrArg (fun f => deriv f 0) (funext fun t => ?_)
      simp [hγdef, hz, Circle.exp_add, mul_assoc]
    exact ⟨he ▸ mul_ne_zero hμ0 (hv _), μ, hμ0, hμ, he⟩
  have hsrc₀ : c (s₀ * Circle.exp 0) ∈ z.source := by simp [hz]
  have hinjG : Function.Injective (fderiv ℝ G (0 : ℂ)) := by
    have h := hGd 0 hW0
    rw [Complex.ofReal_zero] at h
    rw [h.fderiv]
    exact fun v w hvw => mul_left_cancel₀ (hγne 0 hW0 hsrc₀).1 (by simpa using hvw)
  obtain ⟨H, hH0, hHU, hHG, hHs, hHs'⟩ :=
    FloerAnalysis.TorusChart.exists_localDiffeo hUo hU0 hGs hinjG
  have hline : ∀ a : ℝ, H (a * 1 : ℂ) = z (c (s₀ * Circle.exp a)) := fun a => by
    simp [hHG, hG, hγdef]
  have hH0' : H 0 = z (c s₀) := by simpa using hline 0
  have hiff := FloerAnalysis.TorusChart.eventually_mem_range_iff hcc hinj s₀ hH0 hH0' (u := 1)
    (by simp) (Eventually.of_forall hline)
  have hback : ∀ᶠ w : ℂ in 𝓝 0, c (s₀ * Circle.exp w.re) ∈ z.source :=
    (Continuous.continuousAt (by fun_prop)).eventually_mem
      (z.open_source.mem_nhds (by simp [hz]))
  obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 ((hiff.and
    ((H.continuousAt hH0).preimage_mem_nhds (z.open_target.mem_nhds
      (hH0' ▸ z.map_source (mem_chart_source ℂ (c s₀)))))).and hback)
  set H' := H.restrOpen O hOo
  set m : OpenPartialHomeomorph ℂ ℂ :=
    (Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (by simpa using hr)).toOpenPartialHomeomorph
  set ψ := (z.trans H'.symm).trans m with hψ
  have hms : ∀ w : ℂ, m w = (r : ℂ)⁻¹ * w := fun _ => rfl
  have hmd : ContDiff ℝ ∞ (fun w : ℂ => (r : ℂ)⁻¹ * w) := contDiff_const.mul contDiff_id
  have hsub : ψ.source ⊆ (z.trans H'.symm).source := fun q hq => hq.1
  refine ⟨ψ, ⟨⟨mem_chart_source ℂ (c s₀), ?_⟩, mem_univ _⟩, ?_, ?_, fun q hq v => ?_,
    fun q hq => ?_⟩
  · show z (c s₀) ∈ H'.target
    rw [← hH0']
    exact H'.map_source ⟨hH0, hO0⟩
  · refine (hmd.contMDiff.comp_contMDiffOn (f := fun q => H'.symm (z q)) ?_).mono hsub
    exact (hHs'.mono (show H'.target ⊆ H.target from fun w hw => hw.1)).contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).mono fun q hq => hq.1) fun q hq => hq.2
  · have hinv : ContDiff ℝ ∞ (fun w : ℂ => (r : ℂ) * w) := contDiff_const.mul contDiff_id
    have hval : ∀ w ∈ ψ.target, (r : ℂ) * w = m.symm w := fun w _ => by
      have : (r : ℂ)⁻¹⁻¹ * w = m.symm w := rfl
      rwa [inv_inv] at this
    intro w hw
    have hw' : m.symm w ∈ (z.trans H'.symm).target := hw.2
    refine ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := c s₀)).comp
      (hHs.mono (show H'.source ⊆ H.source from fun w hw => hw.1)).contMDiffOn ?_).comp
      (s := ψ.target)
      hinv.contMDiff.contMDiffOn (fun v hv => ?_) w hw |>.congr (fun v hv => ?_) ?_
    · exact fun v hv => (hO v hv.2).1.2
    · show (r : ℂ) * v ∈ H'.source
      rw [hval v hv]
      exact hv.2.1
    · show z.symm (H' (m.symm v)) = z.symm (H ((r : ℂ) * v))
      rw [hval v hv]
      rfl
    · show z.symm (H' (m.symm w)) = z.symm (H ((r : ℂ) * w))
      rw [hval w hw]
      rfl
  · obtain ⟨⟨⟨hqz, hqt⟩, -⟩, hqA⟩ := hq
    set w := H'.symm (z q) with hw
    have hws : w ∈ H'.source := H'.map_target hqt
    have hHw : H w = z q := H'.right_inv hqt
    obtain ⟨a, ha⟩ := ((hO w hws.2).1.1).1 (by rw [hHw, z.left_inv hqz]; exact hqA)
    rw [mul_one] at ha
    have haW : a ∈ W := by simpa [hU, ha] using hHU hws.1
    have hqc : q = c (s₀ * Circle.exp a) := by
      have h1 := hline a
      rw [mul_one, ← ha, hHw] at h1
      exact z.injOn hqz (by simpa [ha] using (hO w hws.2).2) h1
    subst hqc
    obtain ⟨hne, μ, -, hμ, hμv⟩ := hγne a haW hqz
    have hd : HasFDerivAt H'.symm ((deriv γ a)⁻¹ • ContinuousLinearMap.id ℂ ℂ |>.restrictScalars ℝ)
        (z (c (s₀ * Circle.exp a))) := by
      let e : ℂ ≃L[ℝ] ℂ :=
        (LinearEquiv.smulOfNeZero ℂ ℂ (deriv γ a) hne).toContinuousLinearEquiv.restrictScalars ℝ
      have he : HasFDerivAt H (e : ℂ →L[ℝ] ℂ) (H'.symm (z (c (s₀ * Circle.exp a)))) := by
        rw [← hw, ha, hHG]
        exact (hGd a haW).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
      refine (H'.hasFDerivAt_symm hqt he).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      refine e.injective ?_
      show e (e.symm v) = deriv γ a * ((deriv γ a)⁻¹ * v)
      rw [e.apply_symm_apply, mul_inv_cancel_left₀ hne]
    have hfd : HasFDerivAt (fun w => m (H'.symm w))
        ((((r : ℂ)⁻¹ * (deriv γ a)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        (z (c (s₀ * Circle.exp a))) := by
      refine ((hasFDerivAt_id _).const_mul ((r : ℂ)⁻¹) |>.comp _ hd).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      simp [mul_assoc]
    have hm := HasMFDerivAt.comp (c (s₀ * Circle.exp a))
      (hasMFDerivAt_iff_hasFDerivAt.2 hfd)
      (FloerAnalysis.Beltrami.mfderiv_chartAt_apply hqz).1.hasMFDerivAt
    rw [show (ψ : S → ℂ) = (fun w => m (H'.symm w)) ∘ z from rfl, hm.mfderiv]
    refine (congrArg (fun u : ℂ => ((r : ℂ)⁻¹ * (deriv γ a)⁻¹) * u) (hμ _)).trans ?_
    rw [hξ, hμv]
    have := mul_ne_zero (show (r : ℂ) ≠ 0 by exact_mod_cast hr) (hμv ▸ hne)
    field_simp
    rw [div_eq_iff (by simpa [mul_assoc] using this)]
    ring
  · obtain ⟨⟨hqz, hqt⟩, -⟩ := hq
    have hws : H'.symm (z q) ∈ H'.source := H'.map_target hqt
    have hHw : H (H'.symm (z q)) = z q := H'.right_inv hqt
    have h := (hO _ hws.2).1.1
    rw [hHw, z.left_inv hqz] at h
    show _ ↔ (m (H'.symm (z q))).im = 0
    rw [h, hms]
    constructor
    · rintro ⟨a, ha⟩
      simp [ha, Complex.inv_im]
    · intro h0
      have : ((r : ℂ)⁻¹ * H'.symm (z q)).im = r⁻¹ * (H'.symm (z q)).im := by
        rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
      refine ⟨(H'.symm (z q)).re, ?_⟩
      rw [mul_one]
      refine Complex.ext (by simp) ?_
      rw [this] at h0
      simpa using (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hr)

end FarFloer.Signs

end

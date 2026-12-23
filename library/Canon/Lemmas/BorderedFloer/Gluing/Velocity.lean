/-
Velocities of curves with one image and their transport by biholomorphic pieces.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SurfaceChange
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Tangent lines of embedded curves

A curve that runs on an embedded curve near a point has its velocity there on the tangent line of
that curve, and a biholomorphic piece multiplies all velocities at a point by one number.  So
transversality is a property of the images, kept by such pieces.

## Main results

* `BorderedFloer.Gluing.exists_real_mul_velocity`: the velocity lies on the tangent line.
* `BorderedFloer.Gluing.crossing_comp`: pieces keep transversality.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Asymptotics HeegaardFloer

noncomputable section

namespace BorderedFloer.Gluing

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

omit [RiemannSurface X] in
/-- The velocity of a smooth curve is its derivative in the chart at its point. -/
theorem hasDerivAt_velocity {c : Circle → X} {s : Circle}
    (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) :
    HasDerivAt (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) (velocity c s) 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 :=
    ((show ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c (s * Circle.exp 0) by simpa using hc).comp 0
      ((contMDiff_const.mul contMDiff_circleExp).contMDiffAt)).mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 := by
    have := (mdifferentiableAt_iff _ _).1 h1 |>.2
    simpa [writtenInExtChartAt, Function.comp_def, differentiableWithinAt_univ, chartAt_self_eq]
      using this
  exact h2.hasDerivAt

/-- The velocity of a curve that runs on an embedded curve is a real multiple of its velocity. -/
theorem exists_real_mul_velocity {c c' : Circle → X} {s t : Circle}
    (hc' : Topology.IsEmbedding c') (ht : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' t)
    (hv : velocity c' t ≠ 0) (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) (h : c s = c' t)
    (hsub : ∀ᶠ u in 𝓝 s, c u ∈ range c') :
    ∃ r : ℝ, velocity c s = r * velocity c' t := by
  obtain ⟨F, -, hF', hF0, hFC⟩ := DomainFiniteness.exists_arc hc' ht
  rw [← h] at hF0 hFC
  set v := velocity c' t
  set φ : ℝ → Circle := fun θ => s * Circle.exp θ with hφdef
  have hφ : ContinuousAt φ 0 := (continuous_const.mul Circle.exp.continuous).continuousAt
  have hφ0 : φ 0 = s := by simp [hφdef]
  set G : ℝ → ℂ := fun θ => chartAt ℂ (c s) (c (φ θ)) with hG
  have hG' : HasDerivAt G (velocity c s) 0 := hasDerivAt_velocity hc
  have hev : ∀ r > 0, ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ σ, |σ| < r ∧ G θ = F σ := by
    intro r hr
    have hs' : Tendsto φ (𝓝 0) (𝓝 s) := hφ0 ▸ hφ
    have hcs : Tendsto (fun θ => c (φ θ)) (𝓝 0) (𝓝 (c s)) := hc.continuousAt.tendsto.comp hs'
    filter_upwards [hcs.eventually (hFC r hr), hs'.eventually hsub] with θ h1 h2
    exact h1 h2
  -- the component off the line of `v` is small
  have hG0 : G 0 = F 0 := by simp [hG, hφ0, hF0]
  have hlin : (fun θ => (conj v * (G θ - G 0)).im) =o[𝓝 0] fun θ => θ := by
    refine isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨K, hK0, hK⟩ := hG'.isBigO_sub.exists_pos
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    set η := min (‖v‖ / 2) (ε / (2 * K))
    have hη : 0 < η := lt_min (by linarith) (by positivity)
    obtain ⟨r, hr, hFr⟩ := Metric.eventually_nhds_iff.1
      ((hasDerivAt_iff_isLittleO.1 hF').bound hη)
    filter_upwards [hev r hr, hK.bound] with θ ⟨σ, hσ, hGσ⟩ hb
    have hb' := @hFr σ (by simpa [Real.dist_eq] using hσ)
    simp only [sub_zero, Complex.real_smul, Real.norm_eq_abs] at hb' hb ⊢
    rw [hGσ, hG0] at hb
    rw [hGσ, hG0]
    have h1 : |σ| * ‖v‖ ≤ 2 * (K * |θ|) := by
      have h3 := norm_sub_norm_le ((σ : ℂ) * v) (F σ - F 0)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev ((σ : ℂ) * v)] at h3
      nlinarith [min_le_left (‖v‖ / 2) (ε / (2 * K)), abs_nonneg σ]
    have h2 : (conj v * (F σ - F 0)).im = (conj v * (F σ - F 0 - (σ : ℂ) * v)).im := by
      simp only [mul_sub, Complex.sub_im]
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h2]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    calc ‖v‖ * ‖F σ - F 0 - (σ : ℂ) * v‖ ≤ ‖v‖ * (η * |σ|) :=
          mul_le_mul_of_nonneg_left hb' hv0.le
      _ = η * (|σ| * ‖v‖) := by ring
      _ ≤ ε / (2 * K) * (2 * (K * |θ|)) :=
          mul_le_mul (min_le_right _ _) h1 (by positivity) (by positivity)
      _ = ε * |θ| := by field_simp
  have h0 : (conj v * velocity c s).im = 0 := by
    have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hG'.sub_const (G 0)).const_mul (conj v))
    have hd0 : HasDerivAt (fun θ => (conj v * (G θ - G 0)).im) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa using hlin
    simpa using hd.unique hd0
  refine ⟨(conj v * velocity c s).re / Complex.normSq v, ?_⟩
  have hn : (Complex.normSq v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 hv).ne'
  have hre : ((conj v * velocity c s).re : ℂ) = conj v * velocity c s :=
    Complex.ext (by simp) (by rw [Complex.ofReal_im, h0])
  rw [Complex.ofReal_div, hre, div_mul_eq_mul_div, eq_div_iff hn,
    Complex.normSq_eq_conj_mul_self]
  ring

omit [RiemannSurface X] [RiemannSurface Y] in
/-- A biholomorphic piece multiplies the velocities at a point by one non-zero number. -/
theorem exists_mul_velocity_comp (e : OpenPartialHomeomorph X Y)
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) {x : X} (hx : x ∈ e.source) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (c : Circle → X) (s : Circle), c s = x →
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s → velocity (e ∘ c) s = a * velocity c s := by
  refine ⟨FloerAnalysis.Transport.derivFactor e x, fun h0 => ?_, fun c s hcs hc => ?_⟩
  · exact (one_ne_zero : (1 : ℂ) ≠ 0) (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
      (e := e) ⟨he, he'⟩ hx (h0.trans (map_zero _).symm))
  · have hcont : ContinuousAt (fun θ : ℝ => c (s * Circle.exp θ)) 0 :=
      ContinuousAt.comp (g := c) (by simpa using hc.continuousAt)
        (continuous_const.mul Circle.exp.continuous).continuousAt
    have hd : HasDerivAt (fun θ : ℝ => chartAt ℂ x (c (s * Circle.exp θ))) (velocity c s) 0 :=
      hcs ▸ hasDerivAt_velocity hc
    have h := (FloerAnalysis.Transport.hasFDerivAt_chart_comp
      (he.mdifferentiableAt (e.open_source.mem_nhds hx)) (by simp [hcs]) hcont
      hd.hasFDerivAt).hasDerivAt
    have := h.deriv
    simp only [velocity, Function.comp_apply, hcs] at this ⊢
    rw [this]
    simp

/-- Multiples of a pair of independent velocities are independent. -/
theorem im_conj_mul_ne_zero {a u v : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0)
    (h : (conj u * v).im ≠ 0) : (conj (a * (r * u)) * (a * v)).im ≠ 0 := by
  have : conj (a * (r * u)) * (a * v) = ((Complex.normSq a * r : ℝ) : ℂ) * (conj u * v) := by
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [this, Complex.im_ofReal_mul]
  exact mul_ne_zero (mul_ne_zero (Complex.normSq_pos.2 ha).ne' hr) h

/-- A piece keeps crossings: a smooth circle of the target that follows the image of an embedded
curve near a crossing of this curve crosses the image of the other curve. -/
theorem crossing_comp (e : OpenPartialHomeomorph X Y)
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) {C : Circle → Y} {a b : Circle → X}
    {s u t : Circle} (hC : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ C)
    (ha : Topology.IsEmbedding a) (hau : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a u)
    (hv : velocity a u ≠ 0) (hb : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ b t) (hx : a u ∈ e.source)
    (hub : a u = b t) (hCs : C s = e (a u))
    (hsub : ∀ᶠ w in 𝓝 s, C w ∈ e '' (range a ∩ e.source))
    (h : (conj (velocity a u) * velocity b t).im ≠ 0) :
    (conj (velocity C s) * velocity (e ∘ b) t).im ≠ 0 := by
  obtain ⟨m, hm, hmul⟩ := exists_mul_velocity_comp e he he' hx
  set c : Circle → X := e.symm ∘ C
  have hcs : c s = a u := (congrArg e.symm hCs).trans (e.left_inv hx)
  have hsm := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_target he'
  have hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s :=
    (hsm.contMDiffAt (e.open_target.mem_nhds (hCs ▸ e.map_source hx))).comp s (hC.contMDiff s)
  obtain ⟨r, hr⟩ := exists_real_mul_velocity ha hau hv hc hcs (hsub.mono fun w hw => by
    obtain ⟨y, hy, hyw⟩ := hw
    rw [show c w = y from (congrArg e.symm hyw.symm).trans (e.left_inv hy.2)]
    exact hy.1)
  have hCv : velocity C s = velocity (e ∘ c) s := by
    have heq : ∀ᶠ θ in 𝓝 (0 : ℝ), C (s * Circle.exp θ) = (e ∘ c) (s * Circle.exp θ) := by
      have ht : Tendsto (fun θ : ℝ => s * Circle.exp θ) (𝓝 0) (𝓝 s) :=
        (continuous_const.mul Circle.exp.continuous).tendsto' 0 s (by simp)
      filter_upwards [ht.eventually hsub] with θ ⟨y, hy, hyθ⟩
      simp only [c, Function.comp_apply, ← hyθ, e.left_inv hy.2]
    have h0 : C s = (e ∘ c) s := by simpa using heq.self_of_nhds
    simp only [velocity]
    rw [← h0]
    exact Filter.EventuallyEq.deriv_eq (heq.mono fun θ hθ => by simp only [hθ])
  have hCne := DomainFiniteness.velocity_ne_zero hC s
  rw [hCv, hmul c s hcs hc, hr] at hCne
  rw [hCv, hmul c s hcs hc, hmul b t hub.symm hb, hr]
  exact im_conj_mul_ne_zero hm
    (fun h0 => hCne (by rw [h0, Complex.ofReal_zero, zero_mul, mul_zero])) h

end BorderedFloer.Gluing

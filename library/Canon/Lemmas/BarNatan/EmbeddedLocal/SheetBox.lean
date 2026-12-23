/-
Coordinates in which a surface in space is flat and given lines are graphs over the same axis.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Boxes with one sheet

Let a linear function `l` be the parameter of lines in space.  Near a point of a surface whose
tangent plane is not a level of `l` the surface becomes flat after a diffeomorphism of the space
that keeps `l`, so that lines remain graphs over the axis of `l`.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_sheetBox`: the diffeomorphism.
* `RefinedNotions.EmbeddedLocal.exists_sheetWindow`: a window in which the surface is a plane and which
  agrees with the diffeomorphism near the origin.
-/

open Set Function Metric Topology Filter FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Two linear functions on space have a common zero other than the origin. -/
theorem exists_ne_zero_of_two (l A : ℂ × ℝ →L[ℝ] ℝ) : ∃ w ≠ 0, l w = 0 ∧ A w = 0 := by
  have h1 : ¬ Injective ((l.prod A : ℂ × ℝ →L[ℝ] ℝ × ℝ) : ℂ × ℝ →ₗ[ℝ] ℝ × ℝ) := fun h => by
    have h2 := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self] at h2
    omega
  simp only [injective_iff_map_eq_zero, not_forall] at h1
  obtain ⟨w, hw, hw0⟩ := h1
  exact ⟨w, hw0, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

/-- **A box with one sheet.**  Near a point `x` of a surface, at which some vector on which `l` is
`1` does not cross the surface, a diffeomorphism of the space that respects `l` makes the surface
flat. -/
theorem exists_sheetBox {U Ω : Set (ℂ × ℝ)} {x v : ℂ × ℝ} {l : ℂ × ℝ →L[ℝ] ℝ} (hΩ : IsOpen Ω)
    (hxΩ : x ∈ Ω) (hxU : x ∈ U) (hs : IsSurfaceAt U x) (hv : l v = 1) (h : ¬ CrossesAt U v x) :
    ∃ Φ Ψ : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧ LeftInverse Ψ Φ ∧ RightInverse Ψ Φ ∧
      Φ 0 = x ∧ (∀ q, l (Φ q) = l x + q.1.im) ∧
        ∃ r > 0, ∀ q ∈ ball (0 : ℂ × ℝ) r, Φ q ∈ Ω ∧ (Φ q ∈ U ↔ q.2 = 0) := by
  obtain ⟨V, f, hV, hxV, hf, hUf, hdf⟩ := hs
  set A := fderiv ℝ f x with hA
  have hAv : A v = 0 := by
    by_contra h1
    exact h ⟨V, f, hV, hxV, hf, hUf, h1⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h1
    exact hdf (ContinuousLinearMap.ext h1)
  set w₂ := w₀ - l w₀ • v with hw₂
  have hlw₂ : l w₂ = 0 := by simp [hw₂, hv]
  have hAw₂ : A w₂ ≠ 0 := by simpa [hw₂, hAv] using hw₀
  obtain ⟨w₁, hw₁, hlw₁, hAw₁⟩ := exists_ne_zero_of_two l A
  -- linear coordinates
  let L₀ : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight w₁ +
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight v +
        (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight w₂
  have hL₀ : Injective L₀ := (injective_iff_map_eq_zero L₀).2 fun q hq => by
    have h0 : q.1.re • w₁ + q.1.im • v + q.2 • w₂ = 0 := hq
    have h1 : q.1.im = 0 := by simpa [hlw₁, hlw₂, hv] using congrArg l h0
    have h2 : q.2 = 0 := by simpa [hAw₁, hAv, hAw₂] using congrArg A h0
    have h3 : q.1.re = 0 := by simpa [h1, h2, hw₁] using h0
    exact Prod.ext (Complex.ext h3 h1) h2
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (L₀ : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) hL₀).toContinuousLinearEquiv
  have hL : ∀ q, L q = q.1.re • w₁ + q.1.im • v + q.2 • w₂ := fun _ => rfl
  have hlL : ∀ q, l (L q) = q.1.im := fun q => by simp [hL, hlw₁, hlw₂, hv]
  -- the surface is a graph
  have hg : ContDiffOn ℝ ∞ (fun q => f (x + L q)) ((fun q => x + L q) ⁻¹' V) :=
    hf.comp (contDiff_const.add L.contDiff).contDiffOn fun q hq => hq
  have hc : Continuous fun q => x + L q := continuous_const.add L.continuous
  have h0V : (0 : ℂ × ℝ) ∈ (fun q => x + L q) ⁻¹' V := by simpa using hxV
  have hgd : HasFDerivAt (fun q => f (x + L q)) (A.comp (L : ℂ × ℝ →L[ℝ] ℂ × ℝ)) 0 := by
    have h1 : HasFDerivAt f A (x + L 0) := by
      rw [map_zero, add_zero]
      exact ((hf.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp 0 (L.hasFDerivAt.const_add x)
  obtain ⟨u, hu0, hus, hu⟩ := exists_graph_of_fderiv_ne_zero (p := (0 : ℂ × ℝ)) (hV.preimage hc)
    h0V hg (by simpa using (hUf x hxV).1 hxU) (by
      rw [hgd.fderiv]
      simpa [hL] using hAw₂)
  obtain ⟨φ, hφ, hφu⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hus
  have hφ0 : φ 0 = 0 := hφu.self_of_nhds.trans hu0
  have hφ1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => φ q.1 := hφ.comp contDiff_fst
  refine ⟨fun q => x + L (q.1, q.2 + φ q.1), fun p => ((L.symm (p - x)).1,
    (L.symm (p - x)).2 - φ (L.symm (p - x)).1), ?_, ?_, fun q => ?_, fun p => ?_, ?_, fun q => ?_,
    ?_⟩
  · exact contDiff_const.add (L.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add hφ1)))
  · have h1 : ContDiff ℝ ∞ fun p => L.symm (p - x) :=
      L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.fst.prodMk (h1.snd.sub (hφ.comp h1.fst))
  · simp
  · simp only [sub_add_cancel, Prod.mk.eta, L.apply_symm_apply, add_sub_cancel]
  · simp [hφ0]
  · simp [hlL]
  · have hΦ : ContinuousAt (fun q : ℂ × ℝ => (q.1, q.2 + φ q.1)) 0 :=
      (continuous_fst.prodMk (continuous_snd.add hφ1.continuous)).continuousAt
    have hΦ0 : Tendsto (fun q : ℂ × ℝ => (q.1, q.2 + φ q.1)) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt, hφ0, Prod.mk_zero_zero] using hΦ
    have hmem : ∀ {W : Set (ℂ × ℝ)}, IsOpen W → x ∈ W → ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), x + L q ∈ W :=
      fun hW hxW => hc.continuousAt.eventually (hW.mem_nhds (by simpa using hxW))
    refine Metric.eventually_nhds_iff_ball.1 ?_
    have hfst : Tendsto (fun q : ℂ × ℝ => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    filter_upwards [hΦ0.eventually (hmem hΩ hxΩ), hΦ0.eventually (hmem hV hxV), hΦ0.eventually hu,
      hfst.eventually hφu] with q h1 h2 h3 h4
    refine ⟨h1, ?_⟩
    rw [hUf _ h2, h3, ← h4, eq_comm, add_eq_right]

/-- If a surface is flat near the origin in coordinates of the space, then these agree near the
origin with a window in which the surface is a plane. -/
theorem exists_sheetWindow {U Ω : Set (ℂ × ℝ)} {Φ : ℂ × ℝ → ℂ × ℝ} (hΦ : IsWindow univ Φ) {r : ℝ}
    (hr : 0 < r) (h : ∀ q ∈ ball (0 : ℂ × ℝ) r, Φ q ∈ Ω ∧ (Φ q ∈ U ↔ q.2 = 0)) :
    ∃ e, IsWindow Ω e ∧ (∀ q, e q ∈ U ↔ q.2 = 0) ∧
      ∀ q ∈ closedBall (0 : ℂ × ℝ) (r / 2), e q = Φ q := by
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨σ, hσ, hσi, hσd, hσR, hσr⟩ := exists_embedding_ball (0 : ℂ) hr2 (half_lt_self hr)
  obtain ⟨s, hs, hs', hs1, hs2⟩ := exists_bounded_eq_self
  set T : ℂ × ℝ → ℝ := fun q => r / 2 * s (q.2 / (r / 2)) with hT
  have hTc : ContDiff ℝ ∞ T := contDiff_const.mul (hs.comp (contDiff_snd.div_const _))
  have hTd : ∀ q, 0 < fderiv ℝ T q (0, 1) := fun q => by
    have h1 : HasDerivAt (fun t : ℝ => r / 2 * s (t / (r / 2)))
        (r / 2 * (deriv s (q.2 / (r / 2)) * (1 / (r / 2)))) q.2 :=
      ((hs.differentiable (by simp) _).hasDerivAt.comp q.2
        ((hasDerivAt_id q.2).div_const _)).const_mul _
    rw [(hasDerivAt_vertical q.1 (hTc.differentiable (by simp) q)).unique h1]
    have := hs' (q.2 / (r / 2))
    positivity
  have hT0 : ∀ q, T q = 0 ↔ q.2 = 0 := fun q => by
    have h1 := (strictMono_of_deriv_pos hs').injective.eq_iff (a := q.2 / (r / 2)) (b := 0)
    rw [hs1 0 (by simp)] at h1
    rw [hT, mul_eq_zero, or_iff_right hr2.ne', h1, div_eq_zero_iff, or_iff_left hr2.ne']
  have hb : ∀ q, (σ q.1, T q) ∈ ball (0 : ℂ × ℝ) r := fun q => by
    rw [mem_ball_zero_iff, Prod.norm_def, sup_lt_iff]
    refine ⟨mem_ball_zero_iff.1 (hσR ⟨_, rfl⟩), ?_⟩
    rw [Real.norm_eq_abs, hT, abs_mul, abs_of_pos hr2]
    nlinarith [hs2 (q.2 / (r / 2))]
  have hw : IsWindow (ball (0 : ℂ × ℝ) r) fun q : ℂ × ℝ => (σ q.1, T q) :=
    isWindow_of_fderiv_pos hσ hσi hσd hTc hTd hb
  refine ⟨_, ComparisonTheorems.WehrliEmbedded.isWindow_comp hw isOpen_ball hΦ.contDiff.contDiffOn
    hΦ.injective.injOn (fun x _ => hΦ.bijective_fderiv x) fun q hq => (h q hq).1, fun q => ?_,
    fun q hq => congrArg Φ (Prod.ext ?_ ?_)⟩
  · exact ((h _ (hb q)).2).trans (hT0 q)
  · rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff] at hq
    exact hσr _ (mem_closedBall_zero_iff.2 hq.1)
  · rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs] at hq
    have h1 : |q.2 / (r / 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hr2]
      exact (div_le_one hr2).2 hq.2
    show r / 2 * s (q.2 / (r / 2)) = q.2
    rw [hs1 _ (abs_le.1 h1), mul_div_cancel₀ _ hr2.ne']

end RefinedNotions.EmbeddedLocal

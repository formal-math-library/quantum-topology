/-
The speed of a holomorphic function along the boundary.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.BareCurves.HolomorphicFunctions
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.InteriorDerivative

/-!
# The speed along the boundary

A function on a surface that is holomorphic near the boundary turns in one direction along each
circle on which its absolute value is largest.

## Main results

* `BareCurves.eq_of_eventually_eq`: the identity theorem.
* `BareCurves.exists_symmetric_log`: the logarithm at a boundary maximum.
* `BareCurves.exists_partialDeriv_eq`: the speed at a boundary maximum.
* `BareCurves.eventually_mem_image`: the values near a boundary maximum.
* `BareCurves.norm_mem_and_speed_pos`: functions with boundary values on two circles.
-/

open BorderedRiemannSurface Complex EuclideanHalfSpace Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → ℂ}

/-- The equation of Cauchy and Riemann for all directions. -/
theorem mvfderiv_turn {p : S} (h : partialDeriv f 0 p = I * partialDeriv f 1 p)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡∂ 2) f p (turn v) = I * mvfderiv (𝓡∂ 2) f p v := by
  have key (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
      (h : T (EuclideanSpace.single 0 1) = I * T (EuclideanSpace.single 1 1)) :
      T (turn v) = I * T v := by
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    have ht : turn v = v 1 • EuclideanSpace.single 0 1 - v 0 • EuclideanSpace.single 1 1 := rfl
    conv_rhs => rw [hv]
    rw [ht, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, h]
    simp only [real_smul]
    linear_combination -(v 0 : ℂ) * T (EuclideanSpace.single 1 1) * I_mul_I
  exact key _ h

variable [BorderedRiemannSurface S]

/-- **The identity theorem** for a function that is holomorphic near its points with one value. -/
theorem eq_of_eventually_eq (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) {p : S}
    (hi : ∀ q, f q = f p → ∀ᶠ x in 𝓝 q, partialDeriv f 0 x = I * partialDeriv f 1 x)
    (h : ∀ᶠ x in 𝓝 p, f x = f p) : ∀ q ∈ connectedComponent p, f q = f p := by
  have hA : IsClopen {q | ∀ᶠ x in 𝓝 q, f x = f p} := by
    refine ⟨isClosed_iff_nhds.2 fun q hq => ?_, isOpen_setOfPred_eventually_nhds⟩
    have hqp : f q = f p := by
      refine (isClosed_eq hf.continuous continuous_const).closure_subset_iff.2 ?_
        (mem_closure_iff_nhds.2 hq)
      exact fun x hx => hx.self_of_nhds
    obtain ⟨U, hUN, hUo, hqU, -, e, he, -, A, hA, hAo, hconv, -, hAU, hcl⟩ :=
      exists_halfDisc (hi q hqp)
    obtain ⟨s, hsU, hs⟩ := hq U (hUo.mem_nhds hqU)
    obtain ⟨O, hO, hOo, hsO⟩ := mem_nhds_iff.1 hs
    obtain ⟨_, hO', a, ha, rfl⟩ := mem_closure_iff.1 (hcl hsU) O hOo hsO
    have hW : AnalyticOnNhd ℂ (f ∘ insideParam e) A :=
      DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_comp_symm_of_turn he (hA hw).1
        (hA hw).2 (hf.mdifferentiableAt (by simp)) (mvfderiv_turn (hUN (hAU.subset
          (mem_image_of_mem _ hw)).1))).differentiableWithinAt) hAo
    have hev : (f ∘ insideParam e) =ᶠ[𝓝 a] fun _ => f p := by
      filter_upwards [(continuousAt_insideParam (hA ha).2).preimage_mem_nhds (hOo.mem_nhds hO')]
        with w hw using hO hw
    have hall := hW.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconv.isPreconnected
      ha hev
    filter_upwards [hUo.mem_nhds hqU] with r hr
    refine (isClosed_eq hf.continuous continuous_const).closure_subset_iff.2 ?_ (hcl hr)
    rintro _ ⟨w, hw, rfl⟩
    exact hall hw
  exact fun q hq => (hA.connectedComponent_subset h hq).self_of_nhds

/-- **The logarithm at a boundary maximum.** Where the absolute value of a holomorphic function is
largest and constant along the boundary, the function is constant, or it is `f p * exp (i F z)` in
the coordinate `z` of a chart, with a symmetric holomorphic function `F` that has a positive
derivative. -/
theorem exists_symmetric_log (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (h0 : f p ≠ 0)
    (hi : ∀ q, f q = f p → ∀ᶠ x in 𝓝 q, partialDeriv f 0 x = I * partialDeriv f 1 x)
    (hmax : ∀ᶠ q in 𝓝 p, ‖f q‖ ≤ ‖f p‖)
    (hb : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ‖f q‖ = ‖f p‖) :
    (∀ q ∈ connectedComponent p, f q = f p) ∨ ∃ (x c : ℝ) (F : ℂ → ℂ),
      toComplex (chartAt (EuclideanHalfSpace 2) p p) = x ∧ F x = 0 ∧ 0 < c ∧
        HasStrictDerivAt F c x ∧ ∀ᶠ z in 𝓝 (x : ℂ), F (conj z) = conj (F z) ∧ (0 ≤ z.im →
          0 ≤ (F z).im ∧
            f (insideParam (chartAt (EuclideanHalfSpace 2) p) z) = f p * exp (I * F z)) := by
  let e := chartAt (EuclideanHalfSpace 2) p
  have he : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hz0 : (toComplex (e p)).im = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (e p).2
    have h1 : p ∈ (𝓡∂ 2).interior S := (isInteriorPoint_iff he hpe).2 h
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left h1 hp
  obtain ⟨x, hx⟩ : ∃ x : ℝ, toComplex (e p) = x := ⟨_, Complex.ext rfl hz0⟩
  have hxp : insideParam e x = p := by rw [← hx, insideParam_toComplex hpe]
  have hxt : ofComplex x ∈ e.target := by
    rw [← hx, ofComplex_toComplex]
    exact e.map_source hpe
  have hc : Tendsto (insideParam e) (𝓝 (x : ℂ)) (𝓝 p) := by
    simpa only [ContinuousAt, hxp] using continuousAt_insideParam hxt
  -- a disc in which everything holds
  have hN : ∀ᶠ z in 𝓝 (x : ℂ), ofComplex z ∈ e.target ∧
      partialDeriv f 0 (insideParam e z) = I * partialDeriv f 1 (insideParam e z) ∧
      ‖f (insideParam e z)‖ ≤ ‖f p‖ ∧
      (insideParam e z ∈ (𝓡∂ 2).boundary S → ‖f (insideParam e z)‖ = ‖f p‖) ∧
      f (insideParam e z) / f p ∈ slitPlane := by
    have h1 : ∀ᶠ q in 𝓝 p, f q / f p ∈ slitPlane := by
      refine (hf.continuous.continuousAt.div_const _).eventually_mem (isOpen_slitPlane.mem_nhds ?_)
      rw [div_self h0]
      exact one_mem_slitPlane
    filter_upwards [(e.open_target.preimage continuous_ofComplex).mem_nhds hxt,
      hc.eventually (hi p rfl), hc.eventually hmax, hc.eventually hb,
      hc.eventually h1] with z h2 h3 h4 h5 h6 using ⟨h2, h3, h4, h5, h6⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  let G : ℂ → ℂ := fun z => -I * log (f (insideParam e z) / f p)
  have hGim : ∀ z, (G z).im = -Real.log (‖f (insideParam e z)‖ / ‖f p‖) := fun z => by
    simp [G, log_re]
  have hsym : ∀ z ∈ Metric.ball (x : ℂ) ε, conj z ∈ Metric.ball (x : ℂ) ε :=
    fun z hz => by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rw [← conj_ofReal x, ← map_sub, norm_conj]
      exact hz
  have hGc : ContinuousOn G (Metric.ball (x : ℂ) ε ∩ {z | 0 ≤ z.im}) := fun z hz =>
    (continuousAt_const.mul (((hf.continuous.continuousAt.comp (continuousAt_insideParam
      (hball z hz.1).1)).div_const _).clog (hball z hz.1).2.2.2.2)).continuousWithinAt
  have hGd : ∀ z ∈ Metric.ball (x : ℂ) ε, 0 < z.im → DifferentiableAt ℂ G z := fun z hz hzi =>
    (((differentiableAt_comp_symm_of_turn he hzi (hball z hz).1 (hf.mdifferentiableAt (by simp))
      (mvfderiv_turn (hball z hz).2.1)).div_const _).clog (hball z hz).2.2.2.2).const_mul _
  have hGr : ∀ z ∈ Metric.ball (x : ℂ) ε, z.im = 0 → (G z).im = 0 := fun z hz hzi => by
    have h1 : insideParam e z ∈ (𝓡∂ 2).boundary S := by
      rw [← ModelWithCorners.compl_interior, mem_compl_iff]
      intro h2
      have h3 : toComplex (e (insideParam e z)) = z :=
        (congrArg toComplex (e.right_inv (hball z hz).1)).trans (toComplex_ofComplex hzi.ge)
      exact lt_irrefl _ (h3 ▸ hzi ▸ (isInteriorPoint_iff he (e.map_target (hball z hz).1)).1 h2)
    rw [hGim, (hball z hz).2.2.2.1 h1, div_self (norm_ne_zero_iff.2 h0), Real.log_one, neg_zero]
  obtain ⟨F, hF, hFG, hFc⟩ := RealLineReflection.exists_symmetric_extension Metric.isOpen_ball hsym
    hGc hGd hGr
  have hxb : Metric.ball (x : ℂ) ε ∈ 𝓝 (x : ℂ) := Metric.ball_mem_nhds _ hε
  have hFx : F x = 0 := by
    rw [hFG ⟨mem_of_mem_nhds hxb, by simp⟩]
    simp [G, hxp, div_self h0]
  have hFf : ∀ᶠ z in 𝓝 (x : ℂ), F (conj z) = conj (F z) ∧ (0 ≤ z.im → 0 ≤ (F z).im ∧
      f (insideParam e z) = f p * exp (I * F z)) := by
    filter_upwards [hxb] with z hz
    refine ⟨hFc z hz, fun hzi => ?_⟩
    rw [hFG ⟨hz, hzi⟩, hGim]
    refine ⟨neg_nonneg.2 (Real.log_nonpos (by positivity)
      (div_le_one_of_le₀ (hball z hz).2.2.1 (norm_nonneg _))), ?_⟩
    simp only [G]
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, exp_log (slitPlane_ne_zero
      (hball z hz).2.2.2.2), mul_div_cancel₀ _ h0]
  by_cases hne : ∀ᶠ z in 𝓝 (x : ℂ), F z = F x
  · refine .inl (eq_of_eventually_eq hf hi ?_)
    have h1 : Tendsto (fun q => toComplex (e q)) (𝓝 p) (𝓝 (x : ℂ)) := by
      rw [← hx]
      exact continuous_toComplex.continuousAt.comp (e.continuousAt hpe)
    filter_upwards [h1.eventually hne, h1.eventually hFf, e.open_source.mem_nhds hpe] with q h2 h3
      h4
    have h5 := (h3.2 (e q).2).2
    rwa [insideParam_toComplex h4, h2, hFx, mul_zero, exp_zero, mul_one] at h5
  · have hFa := hF.analyticAt hxb
    obtain ⟨c, hc0, hFd⟩ := RealLineReflection.deriv_pos_of_mapsTo hFa (by rw [hFx, zero_im])
      (hFf.mono fun z hz hzi => (hz.2 hzi).1) hne
    exact .inr ⟨x, c, F, hx, hFx, hc0, hFd.deriv ▸ hFa.hasStrictDerivAt, hFf⟩

/-- **The speed at a boundary maximum.** Where the absolute value of a holomorphic function is
largest and constant along the boundary, the function turns in the direction of the boundary, or it
is constant. -/
theorem exists_partialDeriv_eq (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (h0 : f p ≠ 0)
    (hi : ∀ q, f q = f p → ∀ᶠ x in 𝓝 q, partialDeriv f 0 x = I * partialDeriv f 1 x)
    (hmax : ∀ᶠ q in 𝓝 p, ‖f q‖ ≤ ‖f p‖)
    (hb : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ‖f q‖ = ‖f p‖) :
    (∀ q ∈ connectedComponent p, f q = f p) ∨
      ∃ c : ℝ, 0 < c ∧ partialDeriv f 1 p = c * I * f p := by
  refine (exists_symmetric_log hf hp h0 hi hmax hb).imp_right ?_
  rintro ⟨x, c, F, hx, hFx, hc0, hFc, hFf⟩
  set e := chartAt (EuclideanHalfSpace 2) p
  refine ⟨c, hc0, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => f p * exp (I * F ((x : ℂ) + t))) (c * I * f p) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => F ((x : ℂ) + t)) c 0 := by
      have h3 : HasDerivAt (fun z : ℂ => F (x + z)) c ((0 : ℝ) : ℂ) :=
        HasDerivAt.comp_const_add _ _ (by rw [ofReal_zero, add_zero]; exact hFc.hasDerivAt)
      exact h3.comp_ofReal
    refine (((h2.const_mul I).cexp).const_mul (f p)).congr_deriv ?_
    rw [ofReal_zero, add_zero, hFx, mul_zero, exp_zero]
    ring
  have h2 : HasDerivAt (fun t : ℝ => f (insideParam e ((x : ℂ) + t))) (partialDeriv f 1 p) 0 := by
    obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin 2), y = extChartAt (𝓡∂ 2) p p := ⟨_, rfl⟩
    have h3 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 1 (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add y
    have h4 : y 0 = 0 := hy ▸ congrArg im hx
    have h5 : y 1 = x := hy ▸ congrArg re hx
    have h6 : HasFDerivWithinAt (fun y => f (e.symm ((𝓡∂ 2).symm y)))
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)
        (range (𝓡∂ 2)) (y + (0 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) := by
      rw [zero_smul, add_zero, hy]
      exact (hf.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt.2
    refine (h6.comp_hasDerivAt (0 : ℝ) h3 (.of_forall fun t => ?_)).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    · rw [range_modelWithCornersEuclideanHalfSpace]
      simp [h4]
    · refine congrArg (fun y => f (e.symm ((𝓡∂ 2).symm y))) ?_
      ext i
      fin_cases i <;> simp [h4, h5]
  refine h2.unique (h1.congr_of_eventuallyEq ?_)
  have h3 : Tendsto (fun t : ℝ => (x : ℂ) + t) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => (x : ℂ) + t := by fun_prop
    simpa using this.tendsto 0
  exact (h3.eventually hFf).mono fun t ht => (ht.2 (by simp)).2

/-- **The values near a boundary maximum** are all values nearby that are not larger. -/
theorem eventually_mem_image (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (h0 : f p ≠ 0)
    (hi : ∀ q, f q = f p → ∀ᶠ x in 𝓝 q, partialDeriv f 0 x = I * partialDeriv f 1 x)
    (hmax : ∀ᶠ q in 𝓝 p, ‖f q‖ ≤ ‖f p‖)
    (hb : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ‖f q‖ = ‖f p‖)
    (hne : ∃ q ∈ connectedComponent p, f q ≠ f p) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∀ᶠ w in 𝓝 (f p), ‖w‖ ≤ ‖f p‖ → w ∈ f '' U := by
  obtain ⟨x, c, F, hx, hFx, hc0, hFc, hFf⟩ :=
    (exists_symmetric_log hf hp h0 hi hmax hb).resolve_left fun h => by
      obtain ⟨q, hq, hqp⟩ := hne
      exact hqp (h q hq)
  set e := chartAt (EuclideanHalfSpace 2) p
  have hpe : p ∈ e.source := mem_chart_source _ p
  have h1 : ∀ᶠ z in 𝓝 (x : ℂ), insideParam e z ∈ U := by
    refine (continuousAt_insideParam ?_).eventually_mem ?_
    · rw [← hx, ofComplex_toComplex]
      exact e.map_source hpe
    · rwa [← hx, insideParam_toComplex hpe]
  have h2 : Tendsto conj (𝓝 (x : ℂ)) (𝓝 x) := by
    simpa using continuous_conj.tendsto (x : ℂ)
  have h3 := hFc.map_nhds_eq (ofReal_ne_zero.2 hc0.ne') ▸
    image_mem_map (hFf.and (h1.and (h2.eventually (hFf.and h1))))
  have h4 : Tendsto (fun w => -I * log (w / f p)) (𝓝 (f p)) (𝓝 (F x)) := by
    have h5 : ContinuousAt (fun w => -I * log (w / f p)) (f p) :=
      continuousAt_const.mul ((continuousAt_id.div_const _).clog (by
        rw [id, div_self h0]
        exact one_mem_slitPlane))
    simpa [ContinuousAt, hFx, div_self h0] using h5
  filter_upwards [h4.eventually_mem h3, isOpen_ne.mem_nhds h0] with w hw hw0 hwp
  obtain ⟨z, ⟨hz, hzU, hz', hzU'⟩, hzw⟩ := hw
  have h5 : f p * exp (I * F z) = w := by
    rw [hzw, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, exp_log (div_ne_zero hw0 h0),
      mul_div_cancel₀ _ h0]
  rcases le_total 0 z.im with h6 | h6
  · exact ⟨_, hzU, (hz.2 h6).2.trans h5⟩
  · have h7 := hz'.2 (by simpa using h6)
    have h8 : 0 ≤ (F z).im := by
      rw [hzw]
      simpa [log_re] using Real.log_nonpos (by positivity)
        (div_le_one_of_le₀ hwp (norm_nonneg _))
    have h9 : F (conj z) = F z := by
      rw [hz.1, conj_eq_iff_im]
      have h9 := h7.1
      rw [hz.1, conj_im] at h9
      linarith
    exact ⟨_, hzU', h7.2.trans (h9 ▸ h5)⟩

omit [BorderedRiemannSurface S] in
/-- The derivatives of the inverse of a function without zeros. -/
theorem partialDeriv_inv (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) {p : S} (h0 : f p ≠ 0) (j : Fin 2) :
    partialDeriv (fun p => (f p)⁻¹) j p = -partialDeriv f j p / f p ^ 2 := by
  have h1 := (hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ
  rw [partialDeriv_comp_fderiv h1.differentiableAt (hf.mdifferentiableAt (by simp)), h1.fderiv]
  simp [div_eq_mul_inv]

/-- **Functions with boundary values on two circles.** Let a smooth function without zeros be
holomorphic near the boundary, where its values lie on two circles. Then it stays between them, and
along the boundary it turns forwards on the outer circle and backwards on the inner one. -/
theorem norm_mem_and_speed_pos [CompactSpace S] (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (h0 : ∀ p, f p ≠ 0) {r R δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hrR : r + δ ≤ R - δ)
    (hol : ∀ p, ‖f p‖ ∉ Icc (r + δ) (R - δ) → partialDeriv f 0 p = I * partialDeriv f 1 p)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = r ∨ ‖f p‖ = R) :
    (∀ p, ‖f p‖ ∈ Icc r R ∨ ∀ q ∈ connectedComponent p, f q = f p) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, (∀ q ∈ connectedComponent p, f q = f p) ∨
        ∃ c > 0, partialDeriv f 1 p = (if ‖f p‖ = R then c else -c : ℝ) * I * f p := by
  have h1 := norm_mem_Icc_or_eq_of_forall hf h0 hr (by linarith : r ≤ R)
    (fun p hp => hol p fun h => hp ⟨by linarith [h.1], by linarith [h.2]⟩)
    fun p hp => (hb p hp).symm.imp_right .inl
  refine ⟨h1, fun p hp => or_iff_not_imp_left.2 fun hne => ?_⟩
  have hi (q : S) (hq : ‖f q‖ ∉ Icc (r + δ) (R - δ)) :
      ∀ᶠ x in 𝓝 q, partialDeriv f 0 x = I * partialDeriv f 1 x :=
    (hf.continuous.norm.continuousAt.eventually_mem (isClosed_Icc.isOpen_compl.mem_nhds hq)).mono
      fun x hx => hol x hx
  have h2 : ∀ᶠ q in 𝓝 p, ‖f q‖ ∈ Icc r R := by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with q hq
    refine (h1 q).resolve_right fun h => hne fun x hx => ?_
    rw [← connectedComponent_eq hq] at h
    rw [h x hx, h p mem_connectedComponent]
  rcases hb p hp with h3 | h3
  · have h4 : ‖f p‖ ≠ R := by linarith
    have h5 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (f p)⁻¹ := fun q =>
      ((contDiffAt_inv ℂ (h0 q)).restrict_scalars ℝ).contMDiffAt.comp q (hf q)
    have h6 (q : S) (hq : (f q)⁻¹ = (f p)⁻¹) : ∀ᶠ x in 𝓝 q,
        partialDeriv (fun p => (f p)⁻¹) 0 x = I * partialDeriv (fun p => (f p)⁻¹) 1 x := by
      have h7 := hi q (by
        rw [inv_injective hq, h3]
        exact fun h => by linarith [h.1])
      filter_upwards [h7] with x hx
      rw [partialDeriv_inv hf (h0 x), partialDeriv_inv hf (h0 x), hx]
      ring
    have h7 : ∀ᶠ q in 𝓝 p, ‖(f q)⁻¹‖ ≤ ‖(f p)⁻¹‖ := by
      filter_upwards [h2] with q hq
      rw [norm_inv, norm_inv, h3]
      exact inv_anti₀ hr hq.1
    have h8 : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ‖(f q)⁻¹‖ = ‖(f p)⁻¹‖ := by
      filter_upwards [hf.continuous.norm.continuousAt.eventually_lt continuousAt_const
        (by linarith : ‖f p‖ < R)] with q hq hqb
      rw [norm_inv, norm_inv, h3, (hb q hqb).resolve_right hq.ne]
    obtain ⟨c, hc, h9⟩ := (exists_partialDeriv_eq h5 hp (inv_ne_zero (h0 p)) h6 h7 h8).resolve_left
      fun h => hne fun q hq => inv_injective (h q hq)
    refine ⟨c, hc, ?_⟩
    rw [if_neg h4]
    rw [partialDeriv_inv hf (h0 p)] at h9
    have := h0 p
    field_simp at h9
    push_cast
    linear_combination -h9
  · have h4 (q : S) (hq : f q = f p) := hi q (by
      rw [hq, h3]
      exact fun h => by linarith [h.2])
    have h5 : ∀ᶠ q in 𝓝 p, ‖f q‖ ≤ ‖f p‖ := h2.mono fun q hq => h3 ▸ hq.2
    have h6 : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → ‖f q‖ = ‖f p‖ := by
      filter_upwards [continuousAt_const.eventually_lt hf.continuous.norm.continuousAt
        (by linarith : r < ‖f p‖)] with q hq hqb
      rw [h3, (hb q hqb).resolve_left hq.ne']
    obtain ⟨c, hc, h7⟩ := (exists_partialDeriv_eq hf hp (h0 p) h4 h5 h6).resolve_left hne
    exact ⟨c, hc, by rw [h7, if_pos h3]⟩

end BareCurves

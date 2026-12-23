/-
The chart of the orbit space at a regular disc of index two.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SliceArc
import Canon.Lemmas.FloerAnalysis.GLUB.ChartCentre
import Canon.Lemmas.FloerAnalysis.GLUB.PieceOfDisc
import Canon.Lemmas.FloerAnalysis.TR.NearbySections
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# The chart of the orbit space at a regular disc

Let a holomorphic disc be a small section of a chart family at which the linearised equation is
onto with a kernel of dimension two, and suppose that the zeros of the equation near it are
sections of discs of its class.  The velocity of its translates lies in the kernel, a centre
functional of the chart is a linear constraint not vanishing on it, and nearby discs are nearby
zeros; so the zeros on the constraint are an arc that gives a chart of `M(φ) / ℝ` at the orbit.

## Main results

* `FloerAnalysis.GLUB.exists_zero_of_disc`: a disc inside a chart is a zero of the equation, with
  the velocity of its translates in the kernel.
* `FloerAnalysis.GLUB.exists_centre_functional`, `FloerAnalysis.GLUB.exists_small_shift`: the
  linear constraint and the small translation onto it.
* `FloerAnalysis.GLUB.exists_chart_of_regular_disc`: the chart of the orbit space.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip IsAlmostComplexPath IsWhitneyDisk IsHolomorphicDisk WhitneyClass
  moduliSpace)

noncomputable section

namespace FloerAnalysis.GLUB

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A section is determined by its continuous representative. -/
theorem eq_of_rep_eqOn (hp : 2 < p) (hp' : p ≠ ⊤) {ξ η : TR.StripSections d p}
    (h : EqOn (CR.rep ξ) (CR.rep η) strip) : ξ = η := by
  obtain ⟨Jt, hinj, hJt⟩ := TR.exists_stripJets (d := d) hp hp'
  refine hinj (Lp.ext ?_)
  filter_upwards [hJt ξ, hJt η, CR.rep_ae_eq ξ, CR.rep_ae_eq η,
    (ae_restrict_mem CR.measurableSet_strip : ∀ᵐ q ∂volume.restrict strip, q ∈ strip)]
    with q h₁ h₂ h₃ h₄ hq
  rw [h₁.1, h₂.1, h₃, h₄, h hq]

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {c : P}

/-- A holomorphic disc with exponential ends and small coordinates is the image of a zero of the
equation, at which the velocity of its translates is in the kernel of the linearisation. -/
theorem exists_zero_of_disc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hab : TR.IsStripCoeff univ ρ R' (TR.chartLead Φ fun _ : P => J)
      (TR.chartZero Φ fun _ : P => J))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {r : ℝ} (hr : 2 * r < ρ)
    (hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r) :
    ∃ ξ k : TR.StripSections d p, TR.IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
      TR.stripMap (TR.chartLead Φ fun _ : P => J) (TR.chartZero Φ fun _ : P => J) (c, ξ) = 0 ∧
      fderiv ℝ (fun η => TR.stripMap (TR.chartLead Φ fun _ : P => J)
        (TR.chartZero Φ fun _ : P => J) (c, η)) ξ k = 0 ∧
      CR.rep k =ᵐ[volume.restrict strip] chartVelocity Ψ (stripForm u) := by
  have hr0 : 0 ≤ r :=
    (norm_nonneg _).trans (hnear ((0 : ℝ), 0) ⟨by norm_num, mem_univ _⟩).2
  obtain ⟨C, hCr, hCa, hCb, -⟩ := TR.exists_coefficients_of_isStripCoeff p hab (mem_univ c)
    (r := (2 * r + ρ) / 2) (by linarith [hD.radius_pos]) (by linarith)
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  obtain ⟨sol, k, hball, hjet, -, -, -, hop, hk, hkv⟩ := exists_zero_and_kernel_of_disc hD hJ hu
    hhol hsm hends hW C (by rw [hCr]; linarith) (fun q _ v _ => hCa q v)
    (fun q _ v _ => hCb q v)
    fun q hq => ⟨(hnear q hq).1, (hnear q hq).2.trans (by rw [hCr]; linarith)⟩
  have hcont : ContinuousOn (fun q => Ψ (q, stripForm u q)) strip :=
    hD.contMDiffOn_inverse.continuousOn.comp
      (continuousOn_id.prodMk (StripDisc.continuousOn_stripForm u)) fun q hq => (hnear q hq).1
  have hrep : EqOn (CR.rep sol) (fun q => Ψ (q, stripForm u q)) strip :=
    CR.rep_eqOn sol hcont (hjet.mono fun q hq => congrArg Prod.fst hq)
  have hle : ∀ q, ‖CR.rep sol q‖ ≤ r := fun q => by
    by_cases hq : q ∈ strip
    · rw [hrep hq]
      exact (hnear q hq).2
    · rw [CR.rep_of_notMem sol hq, norm_zero]
      exact hr0
  have hval : ∀ η : TR.StripSections d p,
      ∀ᵐ q ∂volume.restrict strip, hW.jets.val η q = CR.rep η q := fun η => by
    filter_upwards [hW.coeFn_jets η, CR.rep_ae_eq η] with q h₁ h₂
    exact h₁.1.trans h₂
  refine ⟨sol, k, ⟨⟨r, by linarith, hle⟩, fun q hq => ?_⟩, hle, ?_, ?_, ?_⟩
  · rw [hrep hq]
    exact ((hD.right_inv _ (hnear q hq).1).2).symm
  · rw [← TR.op_eq_stripMap hW.jets (fun η => hW.coeFn_jets η) hCa hCb hball]
    exact hop
  · rw [(TR.fderiv_stripMap_slice hW.jets (fun η => hW.coeFn_jets η) hCa hCb hball
      (m := (ρ - 2 * r) / 2) (by linarith) ?_).fderiv]
    · exact hk
    filter_upwards [hval sol] with q hq
    calc _ = ‖CR.rep sol q‖ + (ρ - 2 * r) / 2 := congrArg (fun v => ‖v‖ + _) hq
      _ ≤ _ := by rw [hCr]; linarith [hle q]
  · filter_upwards [hval k, hkv] with q h₁ h₂
    exact h₁.symm.trans h₂

/-- A disc that is not constant moves in time on some line inside the strip. -/
theorem exists_stripForm_ne {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hne : ∃ z z', u z ≠ u z') :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t t' : ℝ, stripForm u (s, t) ≠ stripForm u (s, t') := by
  by_contra! h
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, stripForm u (s, t) = x := fun s hs t => by
    by_contra hst
    obtain ⟨T, hT⟩ := (hasLimits_apply_stripPointIn hu).atBot _ (dist_pos.2 hst)
    have h' := hT ⟨s, Ioo_subset_Icc_self hs⟩ T le_rfl
    rw [apply_stripPointIn, h s hs T t] at h'
    exact lt_irrefl _ h'
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, stripForm u (s, t) = x := fun s hs t => by
    have hline : ContinuousOn (fun s : ℝ => stripForm u (s, t)) (Icc 0 1) :=
      (StripDisc.continuousOn_stripForm u).comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs, mem_univ _⟩
    exact EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) (fun s hs => hin s hs t) hline
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one]) hs
  have hu' : ⇑u = fun _ => x := StripPath.denseRange_stripPoint.equalizer u.continuous
    continuous_const (funext fun q => (apply_stripPointIn u q.2 q.1).trans (hall _ q.2.2 q.1))
  obtain ⟨z, z', hz⟩ := hne
  exact hz (by rw [hu'])

/-- The centre functional of a chart along a disc, read on the sections: a linear form not
vanishing on the velocity of the translates. -/
theorem exists_centre_functional (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {S : Set C(closedBall (0 : ℂ) 1, X)} {u₀ : S}
    (hu : IsWhitneyDisk Tα Tβ x y u₀.1) (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u₀.1)
    (hne : ∃ z z', u₀.1 z ≠ u₀.1 z') {ξ₀ : TR.StripSections d p}
    (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u₀.1) :
    ∃ (Φc : S → ℝ → ℝ) (l : TR.StripSections d p →L[ℝ] ℝ) (ε : ℝ), 0 < ε ∧
      IsCentre (fun (v : S) s t => v.1 (stripPointIn s t))
        (fun s t => u₀.1 (stripPointIn s t)) (fun _ _ => y) (fun a _ => a) Φc ∧
      (∀ k, CR.rep k =ᵐ[volume.restrict strip] chartVelocity Ψ (stripForm u₀.1) → l k ≠ 0) ∧
      ∀ (v : S) (η : TR.StripSections d p), TR.IsSectionOf Φ ρ η v.1 → dist v.1 u₀.1 < ε →
        Φc v 0 = l (η - ξ₀) := by
  set f := stripForm u₀.1
  have hfo : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, f q) ∈ W := fun q hq =>
    (hξ₀.eq_inverse hD (q := q) ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  have hfs := StripDisc.contMDiffOn_stripForm hhol.1
  obtain ⟨s₁, hs₁, t₁, t₁', ht₁⟩ := exists_stripForm_ne hu hne
  obtain ⟨p₀, hp₀, hv₀⟩ := exists_chartVelocity_ne_zero hD.isOpen_target hD.contMDiffOn_inverse
    hfs hfo hD.isOpen_source hD.contMDiffOn hD.right_inv hs₁ ht₁
  have hfc : Continuous fun q : ℝ × I => f ((q.2 : ℝ), q.1) :=
    (StripDisc.continuousOn_stripForm u₀.1).comp_continuous (by fun_prop)
      fun q => ⟨q.2.2, mem_univ _⟩
  have hUc : Continuous fun q : (S × ℝ) × I => q.1.1.1 (stripPointIn q.2 q.1.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_stripPointIn.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  obtain ⟨ψ, R₁, ε₁, Φc, hε₁, -, -, hψ, hpos, hcen, -, hΦc⟩ := exists_chartCentre
    (U := fun (v : S) s t => v.1 (stripPointIn s t))
    hD.isOpen_target hD.contMDiffOn_inverse hfs hfc hfo hp₀ hv₀ hUc
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  have hval : ∀ η : TR.StripSections d p,
      ∀ᵐ q ∂volume.restrict strip, hW.jets.val η q = CR.rep η q := fun η => by
    filter_upwards [hW.coeFn_jets η, CR.rep_ae_eq η] with q h₁ h₂
    exact h₁.1.trans h₂
  refine ⟨Φc, GLUA.localPairing hW.jets ψ hψ, ε₁, hε₁, ?_, fun k hk => ?_, fun v η hη hv => ?_⟩
  · rw [show (fun s t => u₀.1 (stripPointIn s t)) = fun (s : I) t => f ((s : ℝ), t) from
      funext₂ fun s t => apply_stripPointIn u₀.1 s t]
    exact hcen _
  · refine ne_of_gt (hpos.trans_eq (integral_congr_ae ?_))
    filter_upwards [hval k, hk] with q h₁ h₂
    rw [h₁, h₂]
  · rw [hΦc v 0 (stripForm v.1)
      (fun s t => by rw [add_zero]; exact (apply_stripPointIn _ s t).symm)
      (fun s t _ => by
        rw [← apply_stripPointIn, ← apply_stripPointIn]
        exact (ContinuousMap.dist_apply_le_dist _).trans_lt hv)]
    refine integral_congr_ae ?_
    filter_upwards [hval (η - ξ₀),
      (ae_restrict_mem CR.measurableSet_strip : ∀ᵐ q ∂volume.restrict strip, q ∈ strip)]
      with q hq hqs
    rw [hq]
    simp only [map_sub, Pi.sub_apply, (hη.eq_inverse hD hqs).2, (hξ₀.eq_inverse hD hqs).2]

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A centre functional of a disc with the constant piece vanishes, on every nearby disc, at
exactly one small time. -/
theorem exists_small_shift {S : Set C(closedBall (0 : ℂ) 1, X)}
    (hS : ∀ τ, ∀ v ∈ S, translate τ v ∈ S) {u₀ : S} (hu : IsWhitneyDisk Tα Tβ x y u₀.1)
    {Φc : S → ℝ → ℝ} (hc : IsCentre (fun (v : S) s t => v.1 (stripPointIn s t))
      (fun s t => u₀.1 (stripPointIn s t)) (fun _ _ => y) (fun a _ => a) Φc) :
    (∃ η > 0, ∀ᶠ v in 𝓝 u₀, ∀ τ, |τ| < η → Φc v 0 = 0 →
      Φc ⟨translate τ v.1, hS τ _ v.2⟩ 0 = 0 → τ = 0) ∧
      ∀ μ > 0, ∀ᶠ v in 𝓝 u₀, ∃ τ, |τ| < μ ∧ Φc ⟨translate τ v.1, hS τ _ v.2⟩ 0 = 0 := by
  have hshift : ∀ (v : S) (τ : ℝ), Φc ⟨translate τ v.1, hS τ _ v.2⟩ 0 = Φc v τ := fun v τ => by
    rw [hc.shift v ⟨translate τ v.1, hS τ _ v.2⟩ τ
      (fun s t => translate_stripPointIn τ v.1 s t) 0, zero_add]
  have hspl : ∀ ε > 0, ∀ᶠ v : S in 𝓝 u₀, ∃ b, IsSplicedAt (fun s t => u₀.1 (stripPointIn s t))
      (fun _ _ => y) ε 0 b (fun s t => v.1 (stripPointIn s t)) := by
    intro ε hε
    obtain ⟨T, hT⟩ := (hasLimits_apply_stripPointIn hu).atTop (ε / 2) (half_pos hε)
    filter_upwards [(continuous_subtype_val.tendsto u₀).eventually
      (ball_mem_nhds u₀.1 (half_pos hε))] with v hv
    refine ⟨2 * |T| + ε⁻¹ + 1, by linarith [abs_nonneg T], fun s t => ?_⟩
    have hvs : dist (v.1 (stripPointIn s t)) (u₀.1 (stripPointIn s t)) < ε / 2 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt hv
    simp only [splice]
    split_ifs with ht
    · rw [sub_zero]
      linarith
    · have h := hT s t (by linarith [le_abs_self T, inv_pos.2 hε])
      linarith [dist_triangle (v.1 (stripPointIn s t)) (u₀.1 (stripPointIn s t)) y]
  obtain ⟨δ, hδ, hex⟩ := hc.exists_unique
  refine ⟨⟨δ, hδ, ?_⟩, fun μ hμ => ?_⟩
  · obtain ⟨ε, hε, hu'⟩ := hex δ hδ
    filter_upwards [hspl ε hε] with v ⟨b, hb⟩ τ hτ h₀ hτ₀
    obtain ⟨r', -, -, huniq⟩ := hu' v 0 b hb
    rw [hshift] at hτ₀
    exact (huniq τ (by simpa using hτ.le) hτ₀).trans (huniq 0 (by simpa using hδ.le) h₀).symm
  · obtain ⟨ε, hε, hu'⟩ := hex (μ / 2) (half_pos hμ)
    filter_upwards [hspl ε hε] with v ⟨b, hb⟩
    obtain ⟨r', hr', hr'0, -⟩ := hu' v 0 b hb
    exact ⟨r', by rw [sub_zero] at hr'; linarith, by rw [hshift]; exact hr'0⟩

variable {φ : WhitneyClass Tα Tβ x y}

/-- **The chart of the orbit space at a regular disc.**  At a small section with linearisation
onto and kernel of dimension two, near which every zero is the section of a disc of the class,
the orbit space has a chart on the line. -/
theorem exists_chart_of_regular_disc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hne : ∀ u ∈ (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ), ∃ z z', u z ≠ u z')
    (hdiscs : ∀ u ∈ (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ),
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) [FiniteDimensional ℝ P]
    (hab : TR.IsStripCoeff univ ρ R' (TR.chartLead Φ fun _ : P => J)
      (TR.chartZero Φ fun _ : P => J))
    {u₀ : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)} {ξ₀ : TR.StripSections d p}
    (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u₀.1) {r : ℝ} (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖CR.rep ξ₀ q‖ ≤ r)
    (hreg : TR.IsRegularZero (TR.chartLead Φ fun _ : P => J)
      (TR.chartZero Φ fun _ : P => J) (c, ξ₀))
    (hdim : Module.finrank ℝ (fderiv ℝ (fun η => TR.stripMap (TR.chartLead Φ fun _ : P => J)
      (TR.chartZero Φ fun _ : P => J) (c, η)) ξ₀).ker = 2)
    (hzero : ∀ᶠ ξ in 𝓝 ξ₀, TR.stripMap (TR.chartLead Φ fun _ : P => J)
        (TR.chartZero Φ fun _ : P => J) (c, ξ) = 0 →
      ∃ v : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ), TR.IsSectionOf Φ ρ ξ v.1) :
    ∃ θ : OpenPartialHomeomorph
        (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) ℝ,
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ u₀ ∈ θ.source := by
  classical
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  set a := TR.chartLead Φ fun _ : P => J
  set b := TR.chartZero Φ fun _ : P => J
  set N : TR.StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip) :=
    fun η => TR.stripMap a b (c, η)
  have hW₀ : ∀ v : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ),
      IsWhitneyDisk Tα Tβ x y v.1 ∧ IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J v.1 :=
    fun v => ⟨v.2.2.1, v.2.2.2.2⟩
  -- the map
  set U₁ : Set (TR.StripSections d p) :=
    (fun η => (c, η)) ⁻¹' TR.stripDomain (univ : Set P) ρ
  have hU₁ : IsOpen U₁ :=
    (TR.isOpen_stripDomain hp hp' isOpen_univ ρ).preimage (continuous_const.prodMk continuous_id)
  have hξU₁ : ξ₀ ∈ U₁ := ⟨mem_univ _, hξ₀.1⟩
  have hN : ContDiffOn ℝ 1 N U₁ :=
    ((TR.contDiffOn_stripMap hp hp' hab).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun η hη => hη).of_le
        (by exact_mod_cast le_top)
  have hdf : fderiv ℝ N ξ₀ = (fderiv ℝ (TR.stripMap a b) (c, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ P (TR.StripSections d p)) :=
    ((((TR.contDiffOn_stripMap hp hp' hab).contDiffAt
      ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hξU₁)).differentiableAt
        (by simp)).hasFDerivAt.comp ξ₀ (hasFDerivAt_prodMk_right c ξ₀)).fderiv
  have hsurj : Function.Surjective (fderiv ℝ N ξ₀) := by rw [hdf]; exact hreg.2
  -- the disc, its zero and the velocity
  set f := stripForm u₀.1
  have hfW : ∀ q ∈ strip, (q, f q) ∈ W ∧ ‖Ψ (q, f q)‖ ≤ r := fun q hq =>
    ⟨(hξ₀.eq_inverse hD hq).1, (hξ₀.eq_inverse hD hq).2.symm ▸ hsmall q⟩
  obtain ⟨ξ', k, hξ', -, -, hk, hkv⟩ := exists_zero_of_disc (c := c) hp hp' hD hJ hab (hW₀ u₀).1
    (hW₀ u₀).2 (hdiscs _ u₀.2).1 (hdiscs _ u₀.2).2 hr hfW
  obtain rfl : ξ₀ = ξ' := eq_of_rep_eqOn hp hp' fun q hq =>
    (hξ₀.eq_inverse hD hq).2.symm.trans (hξ'.eq_inverse hD hq).2
  -- the centre
  obtain ⟨Φc, l, ε₁, hε₁, hcen, hlk', hΦc⟩ := exists_centre_functional hp hp' hD (hW₀ u₀).1
    (hW₀ u₀).2 (hne _ u₀.2) hξ₀
  have hlk := hlk' k hkv
  -- zeros as discs
  let mk : TR.StripSections d p → (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) := fun η =>
    if h : ∃ v : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ), TR.IsSectionOf Φ ρ η v.1
    then h.choose else u₀
  have hmk : ∀ (η : TR.StripSections d p) (v : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)),
      TR.IsSectionOf Φ ρ η v.1 → mk η = v := by
    intro η v hv
    have h : ∃ v : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ), TR.IsSectionOf Φ ρ η v.1 :=
      ⟨v, hv⟩
    simp only [mk, dif_pos h]
    exact Subtype.ext (TR.IsSectionOf.disc_unique (hW₀ _).1 (hW₀ _).1 h.choose_spec hv)
  have hcontmk : ∀ η₁, TR.IsSectionOf Φ ρ η₁ (mk η₁).1 → ∀ S : Set (TR.StripSections d p),
      (∀ η ∈ S, TR.IsSectionOf Φ ρ η (mk η).1) → Tendsto mk (𝓝[S] η₁) (𝓝 (mk η₁)) := by
    intro η₁ h₁ S hS
    refine tendsto_subtype_rng.2 (TR.tendsto_of_tendsto_repBounded hD hp hp' (hW₀ _).1 h₁ ?_
      (((TR.repBounded hp hp').continuous.tendsto η₁).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with η hη using ⟨(hW₀ _).1, hS η hη⟩
  obtain ⟨U₂, hU₂z, hU₂, hξU₂⟩ := _root_.eventually_nhds_iff.1 hzero
  have hsec : ∀ η ∈ U₂, N η = 0 → TR.IsSectionOf Φ ρ η (mk η).1 := fun η hη h0 => by
    obtain ⟨v, hv⟩ := hU₂z η hη h0
    rwa [hmk η v hv]
  have hmk₀ : mk ξ₀ = u₀ := hmk ξ₀ u₀ hξ₀
  -- the zeros near `ξ₀` are near the disc
  obtain ⟨U₃, hU₃d, hU₃, hξU₃⟩ : ∃ U₃ : Set (TR.StripSections d p),
      (∀ η ∈ U₃, η ∈ U₂ → N η = 0 → dist (mk η).1 u₀.1 < ε₁) ∧ IsOpen U₃ ∧ ξ₀ ∈ U₃ := by
    refine _root_.eventually_nhds_iff.1 ?_
    have h := hcontmk ξ₀ (hmk₀.symm ▸ hξ₀) {η | η ∈ U₂ ∧ N η = 0} fun η hη => hsec η hη.1 hη.2
    rw [hmk₀] at h
    have h' := ((continuous_subtype_val.tendsto u₀).comp h).eventually (ball_mem_nhds u₀.1 hε₁)
    filter_upwards [eventually_nhdsWithin_iff.1 h'] with η hη h₂ h₀ using hη ⟨h₂, h₀⟩
  set Ω := U₁ ∩ U₂ ∩ U₃
  -- discs as zeros
  let rd : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) → TR.StripSections d p := fun v =>
    if h : ∃ η, TR.IsSectionOf Φ ρ η v.1 then h.choose else ξ₀
  have hrd : ∀ (v : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)) η,
      TR.IsSectionOf Φ ρ η v.1 → rd v = η := by
    intro v η hη
    have h : ∃ η, TR.IsSectionOf Φ ρ η v.1 := ⟨η, hη⟩
    simp only [rd, dif_pos h]
    exact eq_of_rep_eqOn hp hp' fun q hq =>
      (h.choose_spec.eq_inverse hD hq).2.symm.trans (hη.eq_inverse hD hq).2
  have hnear : ∀ᶠ v in 𝓝 u₀, TR.IsSectionOf Φ ρ (rd v) v.1 ∧ N (rd v) = 0 := by
    filter_upwards [(continuous_subtype_val.tendsto u₀).eventually
      (TR.eventually_forall_inverse_close hD hp hp' (hW₀ u₀).1 hξ₀
        (ε := (ρ - 2 * r) / 4) (by linarith))] with v hv
    obtain ⟨η, -, hη, -, hη0, -⟩ := exists_zero_of_disc (c := c) hp hp' hD hJ hab (hW₀ v).1
      (hW₀ v).2 (hdiscs _ v.2).1 (hdiscs _ v.2).2 (r := (ρ + 2 * r) / 4) (by linarith)
      fun q hq => ⟨(hv q hq).1, by
        have := norm_le_norm_add_norm_sub' (Ψ (q, stripForm v.1 q)) (CR.rep ξ₀ q)
        linarith [(hv q hq).2, hsmall q]⟩
    exact ⟨(hrd v η hη).symm ▸ hη, (hrd v η hη).symm ▸ hη0⟩
  have : FiniteDimensional ℝ (fderiv ℝ N ξ₀).ker :=
    Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hrdt : Tendsto rd (𝓝 u₀) (𝓝 ξ₀) := by
    refine TR.tendsto_section_of_stripMap_eq_zero hp hp' hab (an := fun _ => a) (bn := fun _ => b)
      (fun _ => hab) (mem_univ c) (r := (ρ + r) / 2)
      (by linarith [(norm_nonneg _).trans (hsmall (0, 0))]) (r₀ := (ρ - r) / 2)
      (by linarith [(norm_nonneg _).trans (hsmall (0, 0))])
      (fun q _ => by linarith [hsmall q]) hreg.1 (by rw [hsurj.range_eq]; exact isClosed_univ)
      (fun e he => Eventually.of_forall fun _ q _ v _ => by simp [he.le])
      (fun m hm => ?_) (hnear.mono fun v hv => hv.2)
    filter_upwards [hnear, (continuous_subtype_val.tendsto u₀).eventually
      (TR.eventually_norm_repBounded_sub_le hD hp hp' (hW₀ u₀).1 hξ₀ hm)] with v hv hle q hq
    have h := ((TR.repBounded hp hp' (rd v) - TR.repBounded hp hp' ξ₀).norm_coe_le_norm
      ⟨q, hq⟩).trans (hle _ hv.1)
    simpa using h
  -- the centre functional on the zeros
  have hcl : ∀ η ∈ Ω, N η = 0 → Φc (mk η) 0 = l (η - ξ₀) := fun η hη h0 =>
    hΦc (mk η) η (hsec η hη.1.2 h0) (hU₃d η hη.2 hη.1.2 h0)
  obtain ⟨huniq, hexist⟩ :=
    exists_small_shift (fun τ v hv => translate_mem_moduliSpace hv τ) (hW₀ u₀).1 hcen
  refine GLUA.exists_chart_of_regular hne ((hU₁.inter hU₂).inter hU₃)
    (hN.mono fun η hη => hη.1.1) ⟨⟨hξU₁, hξU₂⟩, hξU₃⟩ hreg.1 hsurj hdim hk hlk
    (mk := mk) (fun η hη => ?_) hmk₀ hrdt ?_ (fun η hη η' hη' he => ?_)
    (c := fun v => Φc v 0) hcl huniq hexist
  · exact (hcontmk η (hsec η hη.1.1.2 hη.2) {ζ | ζ ∈ Ω ∧ N ζ = 0}
      fun ζ hζ => hsec ζ hζ.1.1.2 hζ.2 : ContinuousWithinAt mk {ζ | ζ ∈ Ω ∧ N ζ = 0} η)
  · filter_upwards [hnear, hrdt.eventually (((hU₁.inter hU₂).inter hU₃).mem_nhds
      ⟨⟨hξU₁, hξU₂⟩, hξU₃⟩)] with v hv hvΩ
    exact ⟨hvΩ, hv.2, hmk _ _ hv.1⟩
  · refine eq_of_rep_eqOn hp hp' fun q hq => ?_
    rw [← ((hsec η hη.1.1.2 hη.2).eq_inverse hD hq).2, he,
      ((hsec η' hη'.1.1.2 hη'.2).eq_inverse hD hq).2]

end FloerAnalysis.GLUB

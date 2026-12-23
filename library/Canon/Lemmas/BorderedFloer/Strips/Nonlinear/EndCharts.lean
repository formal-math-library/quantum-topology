/-
A simple curve in the half strips at the punctures at the two ends.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.EndDecay
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveCharts

/-!
# Decay at the ends

At a puncture at `∓∞` the projection to the strip is a coordinate on a half strip, and in a flat
chart the two sets of curves are the axes at the crossing.  The reading of a simple curve there
decays exponentially with all derivatives.

## Main results

* `BorderedFloer.Strips.exists_high_top`, `BorderedFloer.Strips.exists_high_bot`: high values of a
  chart at a puncture come from near it.
* `BorderedFloer.Strips.IsSimpleCurve.exists_reading_decay`: the decay.
* `BorderedFloer.Strips.IsSimpleCurve.exists_reading_bounds`: bounds within the strip and the
  static limit of the coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}

/-- In a chart at a puncture at the upper end the high values come from near the puncture. -/
theorem exists_high_top (hv : IsStripMap v P Q) {q : X} (hq : q ∈ Q) (c : StripChart v)
    (hnb : insert q c.source ∈ 𝓝 q) (hcv : EqOn c.toFun v c.source) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ R : ℝ, ∀ w ∈ closedStrip, R < w.im → w ∈ c.target ∧ c.invFun w ∈ N := by
  obtain ⟨U, hUN, -, -, -, R, hsurj⟩ := hv.exists_injOn_top hq (inter_mem hN hnb)
  refine ⟨R, fun w hw hR => ?_⟩
  obtain ⟨p, hp, -, rfl⟩ := hsurj w hw hR
  have hps : p ∈ c.source := (hUN hp.1).2.resolve_left hp.2
  refine ⟨hcv hps ▸ c.map_source' hps, ?_⟩
  rw [← hcv hps, c.left_inv' hps]
  exact (hUN hp.1).1

/-- In a chart at a puncture at the lower end the low values come from near the puncture. -/
theorem exists_high_bot (hv : IsStripMap v P Q) {q : X} (hq : q ∈ P) (c : StripChart v)
    (hnb : insert q c.source ∈ 𝓝 q) (hcv : EqOn c.toFun v c.source) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ R : ℝ, ∀ w ∈ closedStrip, w.im < R → w ∈ c.target ∧ c.invFun w ∈ N := by
  obtain ⟨U, hUN, -, -, -, R, hsurj⟩ := hv.exists_injOn_bot hq (inter_mem hN hnb)
  refine ⟨R, fun w hw hR => ?_⟩
  obtain ⟨p, hp, -, rfl⟩ := hsurj w hw hR
  have hps : p ∈ c.source := (hUN hp.1).2.resolve_left hp.2
  refine ⟨hcv hps ▸ c.map_source' hps, ?_⟩
  rw [← hcv hps, c.left_inv' hps]
  exact (hUN hp.1).1

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}

/-- **Decay at an end.**  In a chart at a puncture whose high values, for `ε = 1`, or low ones, for
`ε = -1`, come from near the puncture, the reading in a flat chart at the crossing is zero there
and decays exponentially with all derivatives along the half strip. -/
theorem IsSimpleCurve.exists_reading_decay
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ Pm ∪ Pp) (c : StripChart v)
    (hc : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ c.target ∧ c.invFun w ∈ N)
    {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b) (hqb : u q ∈ b.source) :
    let π := fun p : ℝ × ℝ => c.invFun (Complex.equivRealProdCLM.symm (p.1, ε * p.2))
    let f := fun p => b (u (π p))
    b (u q) = 0 ∧ ∃ R : ℝ, (∀ p ∈ halfStrip R,
        Complex.equivRealProdCLM.symm (p.1, ε * p.2) ∈ c.target ∧ u (π p) ∈ b.source) ∧
      ContDiffOn ℝ ∞ f (halfStrip R) ∧ ∃ δ > 0, ∀ n : ℕ, ∃ D : ℝ, ∀ p ∈ halfStrip R,
        ‖iteratedFDerivWithin ℝ n f (halfStrip R) p‖ ≤ D * Real.exp (-δ * p.2) := by
  intro π f
  have := h.source.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hba : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    b.mem_maximalAtlas_of_contMDiffOn hb.smooth hb.smooth_symm
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- the two sets are the axes at the crossing
  have hgen : u q ∈ H.alphaSet ∧ u q ∈ H.betaSet := by
    rcases hq with hm | hp
    · have h1 := x.2.1 (h.asymptotic.1.2.subset (mem_image_of_mem u hm))
      exact ⟨h1.1.1, h1.2⟩
    · have h1 := y.2.1 (h.asymptotic.2.2.subset (mem_image_of_mem u hp))
      exact ⟨h1.1.1, h1.2⟩
  have hα : ∀ a ∈ b.source, a ∈ H.alphaSet ↔ (b a).im = 0 :=
    hb.alpha.resolve_left fun hd => disjoint_left.1 hd hqb hgen.1
  have hβ : ∀ a ∈ b.source, a ∈ H.betaSet ↔ (b a).re = 0 :=
    hb.beta.resolve_left fun hd => disjoint_left.1 hd hqb hgen.2
  have hb0 : b (u q) = 0 := Complex.ext ((hβ _ hqb).1 hgen.2) ((hα _ hqb).1 hgen.1)
  refine ⟨hb0, ?_⟩
  set ℓ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨hf₀, -, -, heq₀⟩ := h.reading_equation hJ c hc hba
  set f₀ := fun a : ℝ × ℝ => b (u (c.invFun (Complex.equivRealProdCLM.symm a)))
  set S := {a : ℝ × ℝ | Complex.equivRealProdCLM.symm a ∈ c.target ∧
    c.invFun (Complex.equivRealProdCLM.symm a) ∉ E ∧
      u (c.invFun (Complex.equivRealProdCLM.symm a)) ∈ b.source}
  obtain ⟨R₀, hR₀⟩ :=
    hhigh _ (h.continuous.1.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hqb))
  set R := R₀ + 1
  have hstrip : ∀ a : ℝ × ℝ, a.1 ∈ Icc (0 : ℝ) 1 →
      Complex.equivRealProdCLM.symm a ∈ closedStrip := fun a ha => by
    simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using ha
  have hpoint : ∀ a : ℝ × ℝ, a.1 ∈ Icc (0 : ℝ) 1 → R₀ < ε * a.2 → a ∈ S := fun a ha hR => by
    obtain ⟨h1, h2⟩ := hR₀ _ (hstrip a ha) (by simpa [Complex.equivRealProdCLM_symm_apply] using hR)
    exact ⟨h1, fun hE => hb.puncture_notMem ((h.eq_puncture_iff _).2 hE ▸ h2), h2⟩
  have hmaps : MapsTo ℓ (halfStrip R) S := fun p hp => hpoint _ hp.1 (by
    show R₀ < ε * (ε * p.2)
    have h2 : R₀ + 1 ≤ p.2 := hp.2
    rw [← mul_assoc, hεε, one_mul]
    linarith)
  have hfs : ContDiffOn ℝ ∞ f (halfStrip R) := hf₀.comp ℓ.contDiff.contDiffOn hmaps
  have hσ : ∀ a ∈ S, (v (c.invFun (Complex.equivRealProdCLM.symm a))).re = a.1 := fun a ha => by
    rw [← hcv (c.map_target' ha.1), c.right_inv' ha.1]
    simp [Complex.equivRealProdCLM_symm_apply]
  have hend : IsEndSolution Complex.reCLM b.target
      (fun z => ε • chartCoeff b (fun _ => J z.1) (0, z.2)) R f := by
    refine ⟨b.open_target, hb0 ▸ b.map_source hqb,
      (CurveBootstrap.contDiffOn_chartPath hba hJ.1).const_smul ε, fun z hz v => ?_,
      fun s hs v hv hAv => ?_, hfs.continuousOn,
      hfs.mono (prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self), fun z hz => ?_,
      fun t ht => ?_, fun η hη => ?_⟩
    · simp only [_root_.smul_apply, map_smul, smul_smul, hεε, one_smul]
      exact chartCoeff_sq hba hz.2 (fun w => hJ.1.1 _ hz.1 _ w) v
    · by_contra hne
      simp only [_root_.smul_apply, Complex.reCLM_apply, Complex.smul_re, smul_eq_mul,
        mul_eq_zero] at hv hAv
      refine CurveBootstrap.area_apply_ne_zero (fun w => chartCoeff_sq (J := fun _ => J s) (z := 0)
        hba (hb0 ▸ b.map_source hqb) (fun e => hJ.1.1 _ hs _ e) w) hne ?_
      have hAv' := hAv.resolve_left fun e => by simp [e] at hεε
      simp [CurveBootstrap.area, hv, hAv']
    · set U := Ioo (0 : ℝ) 1 ×ˢ {t : ℝ | R < ε * t}
      have hzU : ℓ z ∈ U := ⟨hz.1, by
        show R < ε * (ε * z.2)
        rw [← mul_assoc, hεε, one_mul]
        exact hz.2⟩
      have hSn : S ∈ 𝓝 (ℓ z) := mem_of_superset
        ((isOpen_Ioo.prod (isOpen_lt continuous_const (by fun_prop))).mem_nhds hzU)
        fun a ha => hpoint a (Ioo_subset_Icc_self ha.1) (lt_trans (lt_add_one R₀) ha.2)
      have hd : DifferentiableAt ℝ f₀ (ℓ z) :=
        ((hf₀ _ (mem_of_mem_nhds hSn)).contDiffAt hSn).differentiableAt (by simp)
      have hfd : fderiv ℝ f z = (fderiv ℝ f₀ (ℓ z)).comp ℓ :=
        (hd.hasFDerivAt.comp z ℓ.hasFDerivAt).fderiv
      have heq := heq₀ (ℓ z) (mem_of_mem_nhds hSn)
      rw [fderivWithin_of_mem_nhds hSn] at heq
      have hc₀ : CurveBootstrap.chartAlong b J
          (fun a => (v (c.invFun (Complex.equivRealProdCLM.symm a))).re) (ℓ z, f z) =
          chartCoeff b (fun _ => J z.1) (0, f z) := by
        show chartCoeff b (fun _ => J ((v (c.invFun (Complex.equivRealProdCLM.symm (ℓ z)))).re))
          (0, f z) = _
        rw [hσ _ (mem_of_mem_nhds hSn)]
        rfl
      have h1 : ℓ (1, 0) = (1, 0) := by simp [ℓ]
      have h2 : ℓ (0, 1) = ε • ((0 : ℝ), (1 : ℝ)) := by simp [ℓ]
      simp only [dirDeriv, hfd, ContinuousLinearMap.comp_apply, h1, h2, map_smul,
        _root_.smul_apply, smul_smul, hεε, one_smul]
      rw [← hc₀]
      exact heq
    · obtain ⟨hT, hE, hbs⟩ := hmaps (x := (0, t)) ⟨⟨le_rfl, zero_le_one⟩, ht⟩
      have hre := hσ _ ⟨hT, hE, hbs⟩
      rcases h.boundary _ ⟨(c.symm_mem_boundary_iff hT).2 fun ho => by
          simpa [openStrip, ℓ, Complex.equivRealProdCLM_symm_apply] using ho.1,
        fun h' => h'.elim (disjoint_left.1 hc (c.map_target' hT)) hE⟩ with h1 | h1
      · exact absurd (h1.1.symm.trans hre) (by simp [ℓ])
      · exact (hβ _ hbs).1 h1.2
    · obtain ⟨R', hR'⟩ := hhigh _ (h.continuous.1.continuousAt.preimage_mem_nhds
        ((b.continuousAt hqb).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hη)))
      refine ⟨R' + 1, fun p hp => ?_⟩
      obtain ⟨-, h2⟩ := hR' (Complex.equivRealProdCLM.symm (p.1, ε * p.2)) (hstrip _ hp.1) (by
        have h3 : R' + 1 ≤ p.2 := hp.2
        simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
          zero_add, add_zero, ← mul_assoc, hεε, one_mul]
        linarith)
      rw [mem_preimage, mem_preimage, hb0, mem_closedBall_zero_iff] at h2
      exact h2
  obtain ⟨R', hR', hfs', δ, hδ, hdec⟩ :=
    CurveBootstrap.exists_exp_decay_axes hend fun t ht => by
    obtain ⟨hT, hE, hbs⟩ := hmaps (x := (1, t)) ⟨⟨zero_le_one, le_rfl⟩, ht⟩
    have hre := hσ _ ⟨hT, hE, hbs⟩
    rcases h.boundary _ ⟨(c.symm_mem_boundary_iff hT).2 fun ho => by
        simpa [openStrip, ℓ, Complex.equivRealProdCLM_symm_apply] using ho.2,
      fun h' => h'.elim (disjoint_left.1 hc (c.map_target' hT)) hE⟩ with h1 | h1
    · exact (hα _ hbs).1 h1.2
    · exact absurd (h1.1.symm.trans hre) (by simp [ℓ])
  refine ⟨R', fun p hp => ?_, hfs', δ, hδ, hdec⟩
  obtain ⟨hT, -, hbs⟩ := hmaps (x := p) ⟨hp.1, hR'.trans hp.2⟩
  exact ⟨hT, hbs⟩

/-- **Bounds at an end.**  In the coordinate of the strip the reading and its differential within
the strip decay, and the coefficients of the structures along it tend uniformly to those at the
crossing. -/
theorem IsSimpleCurve.exists_reading_bounds
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ Pm ∪ Pp) (c : StripChart v)
    (hc : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ c.target ∧ c.invFun w ∈ N)
    {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b) (hqb : u q ∈ b.source) :
    let g := fun a : ℝ × ℝ => b (u (c.invFun (Complex.equivRealProdCLM.symm a)))
    b (u q) = 0 ∧ (∃ R : ℝ, ∃ δ > 0, ∃ D : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
        Complex.equivRealProdCLM.symm a ∈ c.target ∧
          u (c.invFun (Complex.equivRealProdCLM.symm a)) ∈ b.source ∧
          ‖g a‖ ≤ D * Real.exp (-δ * |a.2|) ∧
          ‖fderivWithin ℝ g HeegaardFloer.strip a‖ ≤ D * Real.exp (-δ * |a.2|)) ∧
      ∀ η > 0, ∃ R : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
        ‖chartCoeff b (fun _ => J a.1) (0, g a) - chartCoeff b (fun _ => J a.1) (0, 0)‖ ≤ η := by
  intro g
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨hb0, R, hmem, hfs, δ, hδ, hdec⟩ :=
    h.exists_reading_decay hJ hq c hc hcv hε hhigh hb hqb
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set ℓ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  set f := fun p : ℝ × ℝ => b (u (c.invFun (Complex.equivRealProdCLM.symm (p.1, ε * p.2))))
  have hℓℓ : ∀ a, ℓ (ℓ a) = a := fun a => by
    simp [ℓ, ← mul_assoc, hεε]
  have hgf : g = f ∘ ℓ := funext fun a => by
    simp only [g, f, Function.comp_apply]
    exact congrArg (fun z => b (u (c.invFun (Complex.equivRealProdCLM.symm z)))) (hℓℓ a).symm
  have hℓn : ‖ℓ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul]
    refine max_le (norm_fst_le a) ((norm_mul ε a.2).trans_le ?_)
    rcases hε with rfl | rfl <;> simpa using norm_snd_le a
  obtain ⟨D₀, hD₀⟩ := hdec 0
  obtain ⟨D₁, hD₁⟩ := hdec 1
  refine ⟨hb0, ⟨max R 0, δ, hδ, max D₀ D₁, fun a ha haR => ?_⟩, fun η hη => ?_⟩
  · have hp : R < (ℓ a).2 := (le_max_left _ _).trans_lt haR
    have habs : |a.2| = (ℓ a).2 := by
      have h0 : 0 < ε * a.2 := (le_max_right _ _).trans_lt haR
      show |a.2| = ε * a.2
      rcases hε with rfl | rfl
      · rw [abs_of_pos (by linarith), one_mul]
      · rw [abs_of_neg (by linarith)]
        ring
    have hpm : ℓ a ∈ halfStrip R := ⟨ha.1, hp.le⟩
    obtain ⟨hT, hbs⟩ := hmem _ hpm
    have he : ((ℓ a).1, ε * (ℓ a).2) = a := hℓℓ a
    simp only [he] at hT hbs
    refine ⟨hT, hbs, ?_, ?_⟩
    · have h0 := hD₀ _ hpm
      rw [norm_iteratedFDerivWithin_zero] at h0
      rw [hgf, habs]
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hu : UniqueDiffWithinAt ℝ HeegaardFloer.strip a :=
        (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ a ha
      have hu' : UniqueDiffWithinAt ℝ HeegaardFloer.strip (ℓ a) :=
        (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ (ℓ a) ⟨ha.1, trivial⟩
      have hnhds : halfStrip R ∈ 𝓝[HeegaardFloer.strip] (ℓ a) := by
        refine mem_nhdsWithin.2 ⟨{p | R < p.2}, isOpen_lt continuous_const continuous_snd, hp, ?_⟩
        rintro p ⟨hp1, hp2⟩
        replace hp1 : R < p.2 := hp1
        exact ⟨hp2.1, hp1.le⟩
      have hd : DifferentiableWithinAt ℝ f HeegaardFloer.strip (ℓ a) :=
        (hfs.differentiableOn (by simp) _ hpm).mono_of_mem_nhdsWithin hnhds
      have hchain : fderivWithin ℝ g HeegaardFloer.strip a =
          (fderivWithin ℝ f HeegaardFloer.strip (ℓ a)).comp ℓ := by
        rw [hgf]
        exact (hd.hasFDerivWithinAt.comp a ℓ.hasFDerivAt.hasFDerivWithinAt
          fun p hp' => ⟨hp'.1, trivial⟩).fderivWithin hu
      have h1 : ‖fderivWithin ℝ f HeegaardFloer.strip (ℓ a)‖ ≤ D₁ * Real.exp (-δ * |a.2|) := by
        rw [habs, ← norm_iteratedFDerivWithin_one f hu']
        have h1 := hD₁ _ hpm
        rwa [iteratedFDerivWithin_halfStrip f 1 hp] at h1
      rw [hchain]
      calc ‖(fderivWithin ℝ f HeegaardFloer.strip (ℓ a)).comp ℓ‖
          ≤ ‖fderivWithin ℝ f HeegaardFloer.strip (ℓ a)‖ * 1 :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hℓn (norm_nonneg _))
        _ ≤ max D₀ D₁ * Real.exp (-δ * |a.2|) := by
            rw [mul_one]
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · have hba : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
      b.mem_maximalAtlas_of_contMDiffOn hb.smooth hb.smooth_symm
    obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (b.open_target.mem_nhds (hb0 ▸ b.map_source hqb : (0 : ℂ) ∈ b.target))
    have huc :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r)).uniformContinuousOn_of_continuous
      ((CurveBootstrap.contDiffOn_chartPath hba hJ.1).continuousOn.mono (prod_mono Subset.rfl hrt))
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff_le.1 huc η hη
    obtain ⟨R', hR'⟩ := hhigh _ (h.continuous.1.continuousAt.preimage_mem_nhds
      ((b.continuousAt hqb).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (lt_min hd hr))))
    refine ⟨R', fun a ha haR => ?_⟩
    obtain ⟨-, h2⟩ := hR' (Complex.equivRealProdCLM.symm a)
      (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using ha.1)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using haR)
    rw [mem_preimage, mem_preimage, hb0, mem_closedBall_zero_iff] at h2
    rw [← dist_eq_norm]
    exact hd' (a.1, g a) ⟨ha.1, mem_closedBall_zero_iff.2 (h2.trans (min_le_right _ _))⟩ (a.1, 0)
      ⟨ha.1, Metric.mem_closedBall_self hr.le⟩
      (by simpa [Prod.dist_eq, hd.le, g] using h2.trans (min_le_left _ _))

end BorderedFloer.Strips

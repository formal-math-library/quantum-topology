/-
The maps of finite energy of a bordered diagram extend to curves.
-/
import Canon.Lemmas.BorderedFloer.FiniteEnergy.OfCurve
import Canon.Lemmas.FloerAnalysis.EN.Conformal
import Canon.Lemmas.RiemannSurface.Similarity.Composition

/-!
# Maps of finite energy are curves

In a half disc about a puncture `-` or `+` a map with the ten conditions of the source takes one
half of the edge to the α-curves and the other to the β-curves, since its projection to the strip
takes every value far down or far up just once.  So finite energy gives it a limit at the puncture,
a point in which an α-curve and a β-curve meet.  With these limits it is a curve.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.IsFiniteEnergyCurve.exists_tendsto`: the limits.
* `BorderedFloer.AnalyticBorderedDiagram.isFiniteEnergyCurve_iff`: the ten conditions of the source
  describe the curves of the library.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace BorderedFloer

/-- **Removal of a corner** for a curve, which may be constant. -/
theorem FiniteEnergy.exists_tendsto_of_isSurfaceCurveOn {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {A B : Set S} (hA : IsClosed A) (hB : IsClosed B) (hAB : (A ∩ B).Finite)
    (hint : interior (A ∪ B) = ∅)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ (A ∪ B)) ∧ U \ (A ∪ B) ⊆ ⋃₀ P) {R : ℝ} (hR : 0 < R)
    {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a} {f : ℂ → S} {W : ℂ → ℂ}
    (hf : CauchyTransform.IsSurfaceCurveOn J f W (halfDisc R))
    (hc : ContinuousOn f (edgedHalfDisc R)) (hE : FloerAnalysis.energy g (halfDisc R) f ≠ ⊤)
    (hp : ∀ x : ℝ, x ∈ Ioo 0 R → f x ∈ A) (hn : ∀ x : ℝ, x ∈ Ioo 0 R → f (-x) ∈ B) :
    ∃ a ∈ A ∩ B, Tendsto f (𝓝[edgedHalfDisc R] 0) (𝓝 a) := by
  by_cases ho : ∀ z ∈ halfDisc R, ∀ N ∈ 𝓝 z, f '' N ∈ 𝓝 (f z)
  · exact exists_tendsto hg hA hB hAB hint hloc hR hc (fun z hz => ((hf.smooth z hz).contMDiffAt
      (hf.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)) ho hE hp hn
  push Not at ho
  obtain ⟨z, hz, N, hN, hfN⟩ := ho
  have hev := (CauchyTransform.surface_trichotomy hf hz).resolve_right fun h' => hfN (h'.2.1 N hN)
  have hconv : Convex ℝ (halfDisc R) := (convex_ball 0 R).inter
    (convex_halfSpace_gt (f := Complex.im) Complex.imLm.isLinear 0)
  have hin := hf.eqOn_const hconv.isPreconnected hz hev
  have hall : EqOn f (fun _ => f z) (edgedHalfDisc R) :=
    hin.of_subset_closure hc continuousOn_const (fun w hw => ⟨⟨hw.1, (le_of_lt hw.2 : 0 ≤ w.im)⟩,
      fun h0 => lt_irrefl (0 : ℝ) (by simpa [mem_singleton_iff.1 h0] using hw.2)⟩)
      (edgedHalfDisc_spec hR).2
  have hx : ∀ x : ℝ, |x| = R / 2 → (x : ℂ) ∈ edgedHalfDisc R := fun x hx =>
    ⟨⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, hx]; linarith,
      (Complex.ofReal_im x).ge⟩, fun h0 => by
        rw [mem_singleton_iff, Complex.ofReal_eq_zero] at h0
        rw [h0, abs_zero] at hx
        linarith⟩
  have hR2 : |R / 2| = R / 2 := abs_of_pos (half_pos hR)
  have hmem : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  refine ⟨f z, ⟨?_, ?_⟩, tendsto_const_nhds.congr' ?_⟩
  · have h1 := hp _ hmem
    rwa [hall (hx _ hR2)] at h1
  · have h1 := hn _ hmem
    rwa [← Complex.ofReal_neg, hall (hx _ (by rw [abs_neg, hR2]))] at h1
  · filter_upwards [self_mem_nhdsWithin] with w hw using (hall hw).symm

namespace AnalyticBorderedDiagram.IsFiniteEnergyCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : H.admissibleStructures} {S : DecoratedSource k}
  [ChartedSpace (EuclideanHalfSpace 2) S.Surface] {u : S.Surface → H.Surface} {v : S.Surface → ℂ}
  (h : H.IsFiniteEnergyCurve g J S u v)
include h

/-- With the punctures at east infinity filled in the projections are continuous. -/
theorem continuousOn : ContinuousOn u (S.minus ∪ S.plus)ᶜ ∧ ContinuousOn v (S.minus ∪ S.plus)ᶜ := by
  have := S.surface_spec.1
  have := h.source.1
  have hc := ((isProperMap_restrict_iff h.mapsTo_filled).1 h.proper_filled).1
  exact ⟨continuous_fst.comp_continuousOn hc, continuous_snd.comp_continuousOn hc⟩

/-- Exactly the punctures at east infinity go to the puncture. -/
theorem eq_puncture_iff {q : S.Surface} (hq : q ∉ S.minus ∪ S.plus) :
    u q = H.puncture ↔ q ∈ S.east := by
  have := S.surface_spec.1
  have := h.source.1
  refine ⟨fun he => ?_, fun hE => ?_⟩
  · by_contra hE
    exact (h.mapsTo (x := q) fun h' => h'.elim hq hE).1 he
  by_contra hne
  have hq' : q ∉ (S.minus ∪ S.plus ∪ S.east)ᶜ := fun h' => h' (.inr hE)
  refine ((isProperMap_restrict_iff h.mapsTo).1 h.proper).2 q hq' (u q, v q)
    ⟨hne, (h.mapsTo_filled hq).2⟩ ?_
  have hopen : IsOpen (S.minus ∪ S.plus)ᶜ :=
    (S.label_spec.1.subset subset_union_left).isClosed.isOpen_compl
  have hne' : (𝓝[(S.minus ∪ S.plus ∪ S.east)ᶜ] q).NeBot := by
    have := StripCover.IsStripMap.neBot_punctured q
    refine this.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
    exact S.label_spec.1.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite q)
  exact (((h.continuousOn.1.continuousAt (hopen.mem_nhds hq)).prodMk
    (h.continuousOn.2.continuousAt (hopen.mem_nhds hq))).mono_left nhdsWithin_le_nhds).mapClusterPt

/-- The second projection is a map to the strip in the sense of `StripCover`. -/
theorem isStripMap : StripCover.IsStripMap v S.minus S.plus := by
  have := S.surface_spec.1
  have := h.source.1
  refine StripCover.IsProperStripMap.isStripMap {
    finite := S.label_spec.1.subset subset_union_left
    subset_boundary := subset_union_left.trans h.source.2
    disjoint := S.label_spec.2.1
    continuousOn := h.continuousOn.2
    holomorphic := fun e he z hz => (h.holomorphic e he z hz).1.differentiableWithinAt
    strip := fun q hq => (h.mapsTo_filled hq).2
    boundary := fun q hb hq => ?_
    tendsto_bot := h.tendsto_bot
    tendsto_top := h.tendsto_top } fun q c =>
      let ⟨r, hr, hrc⟩ := h.branchedCover.1 q c
      ⟨r, ⟨hr.1, fun h' => hr.2 (.inl h')⟩, hrc⟩
  by_contra hne
  have hopen : IsOpen (S.minus ∪ S.plus)ᶜ :=
    (S.label_spec.1.subset subset_union_left).isClosed.isOpen_compl
  have hv : ∀ᶠ r in 𝓝 q, ¬((v r).re = 0 ∨ (v r).re = 1) :=
    (Complex.continuous_re.continuousAt.comp
      (h.continuousOn.2.continuousAt (hopen.mem_nhds hq))).eventually_mem
      ((toFinite ({0, 1} : Set ℝ)).isClosed.isOpen_compl.mem_nhds hne)
  have hpunct : ∀ᶠ r in 𝓝 q, r ≠ q → r ∉ S.minus ∪ S.plus ∪ S.east :=
    eventually_nhdsWithin_iff.1
      (S.label_spec.1.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite q))
  obtain ⟨r, hr, e, -, x₀, h0, -, -, hmaps, hinj, hb', -⟩ :=
    EastInfinity.exists_halfDisc hb (hv.and hpunct)
  have hD : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} := by
    refine ⟨?_, show (0 : ℝ) ≤ Complex.im ((r / 2 : ℝ) : ℂ) from (Complex.ofReal_im _).ge⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨h1, h2⟩ := hmaps hD
  refine h1 ((h.boundary _ ⟨(hb' _ hD).2 (Complex.ofReal_im _), h2 fun h' => ?_⟩).elim
    (fun h' => .inr h'.1) fun h' => .inl h'.1)
  have h4 := hinj hD ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩ (h'.trans h0.symm)
  exact (by positivity : r / 2 ≠ 0) (by exact_mod_cast h4)

/-- In a chart the surface projection is a curve into the surface. -/
theorem isSurfaceCurveOn {e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S.Surface) :
    CauchyTransform.IsSurfaceCurveOn J.1 (u ∘ insideParam e) (v ∘ insideParam e)
      (insideTarget e) := by
  have := h.source.1
  obtain ⟨V, hV, hJ⟩ := J.2
  have hb : ∀ z ∈ insideTarget e, insideParam e z ∉ (𝓡∂ 2).boundary S.Surface := fun z hz =>
    (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (insideParam_mem_interior he hz)
  exact {
    path := hJ.1
    positive := fun t ht a w hw => (hJ.2 t ht).1 a w hw
    isOpen := isOpen_insideTarget e
    smooth := fun z hz => ((h.smooth _ fun h' => hb z hz (h.source.2 h')).1.comp z
      ((Strips.contMDiffWithinAt_param he ⟨hz.1.le, hz.2⟩).contMDiffAt
        (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz.1)
          fun w hw => (show 0 < w.im from hw).le))).contMDiffWithinAt
    holomorphic := fun z hz => (h.holomorphic e he z hz).1.differentiableWithinAt
    strip := fun z hz => h.isStripMap.re_mem_Ioo (hb z hz)
    equation := fun z hz => (h.holomorphic e he z hz).2 }

/-- The energy of the surface projection is finite in each chart. -/
theorem energy_ne_top (hg : IsInvariantI g)
    {e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S.Surface) :
    FloerAnalysis.energy g (insideTarget e) (u ∘ insideParam e) ≠ ⊤ := by
  have hs := h.isSurfaceCurveOn he
  obtain ⟨T, hT0, hT⟩ := CurveArea.exists_uniform_taming hs.path hs.positive
  obtain ⟨C, hC, hCe, -⟩ := h.energy e he
  refine ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := T)) hC)
    (le_trans (setLIntegral_mono' hs.isOpen.measurableSet fun z hz => ?_)
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul_right hCe _))))
  set f := u ∘ insideParam e
  have hI : (derivAt f z Complex.I : ℂ) =
    (J.1 ((v ∘ insideParam e) z).re (f z) (derivAt f z (1 : ℂ)) : ℂ) := hs.equation z hz
  obtain ⟨-, h2⟩ := hT _ (Ioo_subset_Icc_self (hs.strip z hz)) (f z) (derivAt f z 1)
  replace h2 : Complex.normSq (derivAt f z 1) + Complex.normSq (derivAt f z Complex.I) ≤
    T * (conj (derivAt f z 1) * derivAt f z Complex.I).im := by rw [hI]; exact h2
  show ENNReal.ofReal (metricAt g (f z) (derivAt f z 1) (derivAt f z 1) +
    metricAt g (f z) (derivAt f z Complex.I) (derivAt f z Complex.I)) ≤ _
  rw [inner_self_eq hg (f z) (derivAt f z 1), inner_self_eq hg (f z) (derivAt f z Complex.I),
    areaJacobian, inner_I_mul_eq hg, ← mul_add, ← ENNReal.ofReal_mul hT0.le, mul_left_comm T]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (inner_one_pos (f z)).le)

/-- **Limits at the punctures.**  At a puncture `-` or `+` the surface projection tends to a point
in which an α-curve and a β-curve meet. -/
theorem exists_tendsto (hg : IsInvariantI g) {q : S.Surface} (hq : q ∈ S.minus ∪ S.plus) :
    ∃ a ∈ H.alphaSet ∩ H.betaSet, Tendsto u (𝓝[≠] q) (𝓝 a) := by
  have := S.surface_spec.1
  have := h.source.1
  have hpunct : ∀ᶠ r in 𝓝 q, r ≠ q → r ∉ S.minus ∪ S.plus ∪ S.east :=
    eventually_nhdsWithin_iff.1
      (S.label_spec.1.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite q))
  obtain ⟨r, hr, e, he, x₀, h0, htarget, hψc, hψm, hψi, hψb, hψn⟩ :=
    EastInfinity.exists_halfDisc (h.source.2 (Or.inl hq)) hpunct
  set ψ := fun z : ℂ => e.symm (ofComplex (z + x₀))
  have h0D : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} :=
    ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩
  have hoff : ∀ z ∈ FiniteEnergy.edgedHalfDisc r, ψ z ∉ S.minus ∪ S.plus ∪ S.east := fun z hz =>
    hψm hz.1 fun e => hz.2 (hψi hz.1 h0D (e.trans h0.symm))
  have hψc' : ContinuousOn ψ (FiniteEnergy.edgedHalfDisc r) := hψc.mono sdiff_subset
  have hoff' : MapsTo ψ (FiniteEnergy.edgedHalfDisc r) (S.minus ∪ S.plus)ᶜ :=
    fun z hz h' => hoff z hz (.inl h')
  -- the limit in the half disc is the limit at the puncture
  have hlim : ∀ a, Tendsto (u ∘ ψ) (𝓝[FiniteEnergy.edgedHalfDisc r] 0) (𝓝 a) →
      Tendsto u (𝓝[≠] q) (𝓝 a) := fun a ha N hN => by
    obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhdsWithin_iff.1 (ha hN)
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [hψn _ (lt_min hρ hr) (min_le_right _ _)]
    rintro _ ⟨z, hz, rfl⟩ hne
    exact hρN ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1,
      ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩, fun hz0 => hne
        (by rw [mem_singleton_iff.1 hz0]; exact h0)⟩
  -- the surface projection in the half disc
  have hinside : MapsTo (fun z : ℂ => z + x₀) (FiniteEnergy.halfDisc r) (insideTarget e) :=
    fun z hz => ⟨by simpa using hz.2, htarget z ⟨hz.1, (le_of_lt hz.2 : 0 ≤ z.im)⟩⟩
  have hf : CauchyTransform.IsSurfaceCurveOn J.1 (u ∘ ψ) (v ∘ ψ) (FiniteEnergy.halfDisc r) :=
    (h.isSurfaceCurveOn he).comp_holomorphic (FiniteEnergy.isOpen_halfDisc r)
      (differentiable_id.add_const _).differentiableOn hinside
  have hE : FloerAnalysis.energy g (FiniteEnergy.halfDisc r) (u ∘ ψ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (h.energy_ne_top hg he) (le_trans (le_of_eq
      (EN.energy_comp_of_hasDerivAt (φ := fun z : ℂ => z + x₀) (φ' := fun _ => 1)
        (u := u ∘ insideParam e) (FiniteEnergy.isOpen_halfDisc r).measurableSet
        (fun z _ => (hasDerivAt_id z).add_const _) (fun z _ w _ e => add_right_cancel e)
        fun z hz => ?_)) (mul_le_mul_right (lintegral_mono_set (image_subset_iff.2 hinside)) _))
    have hs := h.isSurfaceCurveOn he
    exact ((hs.smooth _ (hinside hz)).contMDiffAt
      (hs.isOpen.mem_nhds (hinside hz))).mdifferentiableAt (by simp)
  -- the edge goes to the α-curves over the line `1` and to the β-curves over the line `0`
  have hreal : ∀ x : ℝ, x ≠ 0 → |x| < r → (x : ℂ) ∈ FiniteEnergy.edgedHalfDisc r :=
    fun x hx0 hx => ⟨⟨by simpa using hx, (Complex.ofReal_im x).ge⟩, by simpa using hx0⟩
  have hedge : ∀ x : ℝ, x ≠ 0 → |x| < r → ((v (ψ x)).re = 1 ∧ u (ψ x) ∈ H.alphaSet) ∨
      ((v (ψ x)).re = 0 ∧ u (ψ x) ∈ H.betaSet) := fun x hx0 hx =>
    h.boundary _ ⟨(hψb _ (hreal x hx0 hx).1).2 (Complex.ofReal_im x), hoff _ (hreal x hx0 hx)⟩
  have hconst : ∀ I : Set ℝ, IsPreconnected I → (∀ x ∈ I, x ≠ 0 ∧ |x| < r) →
      ∀ x ∈ I, ∀ y ∈ I, (v (ψ x)).re = (v (ψ y)).re := fun I hI hIr x hx y hy => by
    refine hI.constant_of_mapsTo (toFinite ({0, 1} : Set ℝ)).isDiscrete
      (f := fun x : ℝ => (v (ψ x)).re)
      (Complex.continuous_re.comp_continuousOn (h.continuousOn.2.comp (hψc'.comp
        Complex.continuous_ofReal.continuousOn fun x hx => hreal x (hIr x hx).1 (hIr x hx).2)
        fun x hx => hoff' (hreal x (hIr x hx).1 (hIr x hx).2))) (fun x hx => ?_) hx hy
    exact (hedge x (hIr x hx).1 (hIr x hx).2).elim (fun h' => .inr h'.1) fun h' => .inl h'.1
  -- both lines are reached near the puncture
  have htake : ∀ c : ℝ, c = 0 ∨ c = 1 → ∃ x : ℝ, x ≠ 0 ∧ |x| < r ∧ (v (ψ x)).re = c := by
    intro c hc
    have hcI : ∀ t : ℝ, ((c : ℂ) + t * Complex.I).re ∈ Icc (0 : ℝ) 1 := fun t => by
      rcases hc with rfl | rfl <;> simp
    obtain ⟨p, ⟨z, hz, rfl⟩, hpq, hpv⟩ : ∃ p ∈ ψ '' (Metric.ball 0 r ∩ {z | 0 ≤ z.im}),
        p ≠ q ∧ (v p).re = c := by
      rcases hq with hq | hq
      · obtain ⟨U, hU, -, -, -, R, hR⟩ := h.isStripMap.exists_injOn_bot hq (hψn r hr le_rfl)
        obtain ⟨p, hp, -, hpv⟩ := hR _ (hcI (R - 1)) (by simp)
        exact ⟨p, hU hp.1, hp.2, by simp [hpv]⟩
      · obtain ⟨U, hU, -, -, -, R, hR⟩ := h.isStripMap.exists_injOn_top hq (hψn r hr le_rfl)
        obtain ⟨p, hp, -, hpv⟩ := hR _ (hcI (R + 1)) (by simp)
        exact ⟨p, hU hp.1, hp.2, by simp [hpv]⟩
    have hb : ψ z ∈ (𝓡∂ 2).boundary S.Surface := by
      by_contra hb
      have := h.isStripMap.re_mem_Ioo hb
      rw [hpv] at this
      rcases hc with rfl | rfl
      exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using (hψb z hz).1 hb)
    refine ⟨z.re, fun h00 => hpq ?_, ?_, by rw [← hz', hpv]⟩
    · rw [hz', h00]
      exact h0
    · have := hz.1
      rwa [hz', mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at this
  -- so the two halves of the edge go to different lines
  have hpos : ∀ x ∈ Ioo 0 r, x ≠ 0 ∧ |x| < r := fun x hx =>
    ⟨hx.1.ne', by rw [abs_of_pos hx.1]; exact hx.2⟩
  have hneg : ∀ x ∈ Ioo (-r) 0, x ≠ 0 ∧ |x| < r := fun x hx =>
    ⟨hx.2.ne, by rw [abs_of_neg hx.2]; linarith [hx.1]⟩
  have hside : (∀ x ∈ Ioo 0 r, (v (ψ x)).re = 1 ∧ (v (ψ (-x : ℝ))).re = 0) ∨
      ∀ x ∈ Ioo 0 r, (v (ψ x)).re = 0 ∧ (v (ψ (-x : ℝ))).re = 1 := by
    obtain ⟨a, ha0, har, ha⟩ := htake 0 (.inl rfl)
    obtain ⟨b, hb0, hbr, hb⟩ := htake 1 (.inr rfl)
    have hp := hconst _ isPreconnected_Ioo hpos
    have hn := hconst _ isPreconnected_Ioo hneg
    have har' := abs_lt.1 har
    have hbr' := abs_lt.1 hbr
    rcases lt_or_gt_of_ne ha0 with ha1 | ha1 <;> rcases lt_or_gt_of_ne hb0 with hb1 | hb1
    · exact absurd (ha.symm.trans ((hn a ⟨har'.1, ha1⟩ b ⟨hbr'.1, hb1⟩).trans hb)) zero_ne_one
    · exact .inl fun x hx => ⟨(hp x hx b ⟨hb1, hbr'.2⟩).trans hb,
        (hn (-x) ⟨neg_lt_neg hx.2, neg_neg_of_pos hx.1⟩ a ⟨har'.1, ha1⟩).trans ha⟩
    · exact .inr fun x hx => ⟨(hp x hx a ⟨ha1, har'.2⟩).trans ha,
        (hn (-x) ⟨neg_lt_neg hx.2, neg_neg_of_pos hx.1⟩ b ⟨hbr'.1, hb1⟩).trans hb⟩
    · exact absurd (ha.symm.trans ((hp a ⟨ha1, har'.2⟩ b ⟨hb1, hbr'.2⟩).trans hb)) zero_ne_one
  have hα : ∀ x : ℝ, x ≠ 0 ∧ |x| < r → (v (ψ x)).re = 1 → u (ψ x) ∈ H.alphaSet := fun x hx h1 =>
    ((hedge x hx.1 hx.2).resolve_right fun h' => one_ne_zero (h1.symm.trans h'.1)).2
  have hβ : ∀ x : ℝ, x ≠ 0 ∧ |x| < r → (v (ψ x)).re = 0 → u (ψ x) ∈ H.betaSet := fun x hx h1 =>
    ((hedge x hx.1 hx.2).resolve_left fun h' => zero_ne_one (h1.symm.trans h'.1)).2
  have hfc : ContinuousOn (u ∘ ψ) (FiniteEnergy.edgedHalfDisc r) :=
    h.continuousOn.1.comp hψc' hoff'
  have hneg' : ∀ x ∈ Ioo 0 r, -x ≠ 0 ∧ |-x| < r := fun x hx =>
    ⟨neg_ne_zero.2 hx.1.ne', by rw [abs_neg]; exact (hpos x hx).2⟩
  rcases hside with hs | hs
  · obtain ⟨a, ha, hta⟩ := FiniteEnergy.exists_tendsto_of_isSurfaceCurveOn hg
      (DomainFiniteness.isClosed_alphaSet H) (DomainFiniteness.isClosed_betaSet H)
      (finite_crossings H) (Strips.interior_curves_eq_empty H)
      (fun p W hW => DomainFiniteness.exists_cover H p hW) hr hf hfc hE
      (fun x hx => hα x (hpos x hx) (hs x hx).1)
      fun x hx => by simpa using hβ (-x) (hneg' x hx) (hs x hx).2
    exact ⟨a, ha, hlim a hta⟩
  · obtain ⟨a, ha, hta⟩ := FiniteEnergy.exists_tendsto_of_isSurfaceCurveOn hg
      (DomainFiniteness.isClosed_betaSet H) (DomainFiniteness.isClosed_alphaSet H)
      (inter_comm _ _ ▸ finite_crossings H) (union_comm _ _ ▸ Strips.interior_curves_eq_empty H)
      (fun p W hW => union_comm _ _ ▸ DomainFiniteness.exists_cover H p hW) hr hf hfc hE
      (fun x hx => hβ x (hpos x hx) (hs x hx).1)
      fun x hx => by simpa using hα (-x) (hneg' x hx) (hs x hx).2
    exact ⟨a, ha.symm, hlim a hta⟩

/-- **Maps of finite energy are curves**, once the surface projection takes its limits at the
punctures `-` and `+`. -/
theorem existsUnique_isCurve (hg : IsInvariantI g) :
    ∃! u', EqOn u' u (S.minus ∪ S.plus)ᶜ ∧ H.IsCurve J S u' v := by
  classical
  have := S.surface_spec.1
  have := h.source.1
  choose! a ha hta using fun q (hq : q ∈ S.minus ∪ S.plus) => h.exists_tendsto hg hq
  have hopen : IsOpen (S.minus ∪ S.plus)ᶜ :=
    (S.label_spec.1.subset subset_union_left).isClosed.isOpen_compl
  have hnear : ∀ q, ∀ᶠ r in 𝓝[≠] q, r ∈ (S.minus ∪ S.plus)ᶜ := fun q =>
    (S.label_spec.1.subset subset_union_left).eventually_cofinite_notMem.filter_mono
      (nhdsNE_le_cofinite q)
  set u' := (S.minus ∪ S.plus).piecewise a u
  have hu' : EqOn u' u (S.minus ∪ S.plus)ᶜ := fun q hq => piecewise_eq_of_notMem _ _ _ hq
  have ha' : ∀ q ∈ S.minus ∪ S.plus, u' q = a q := fun q hq => piecewise_eq_of_mem _ _ _ hq
  have hev : ∀ q ∉ S.minus ∪ S.plus, u' =ᶠ[𝓝 q] u := fun q hq =>
    hu'.eventuallyEq_of_mem (hopen.mem_nhds hq)
  refine ⟨u', ⟨hu', ?_⟩, fun w hw => ?_⟩
  swap
  · funext q
    by_cases hq : q ∈ S.minus ∪ S.plus
    · have := StripCover.IsStripMap.neBot_punctured q
      rw [ha' q hq]
      refine tendsto_nhds_unique ((hw.2.continuous.1.tendsto q).mono_left nhdsWithin_le_nhds)
        ((hta q hq).congr' ?_)
      filter_upwards [hnear q] with r hr using (hw.1 hr).symm
    · rw [hw.1 hq, hu' hq]
  have hβ : H.puncture ∉ H.betaSet := fun hp => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj H.endChart_spec.1
  have hbase : ∀ b ∈ H.alphaSet ∪ H.betaSet, b ∉ H.baseRegion := fun b hb hb' => by
    obtain ⟨c, -, hc⟩ := mem_iUnion₂.1 hb'
    exact connectedComponentIn_subset _ _ hc hb
  have hE : ∀ q ∈ S.east, q ∉ S.minus ∪ S.plus := fun q hq h' =>
    disjoint_left.1 S.label_spec.2.2 h' hq
  have hcurves : ∀ K : Set H.Surface, Disjoint K H.endChart.source → ∀ (w : ℂ) (q : S.Surface),
      q ∉ S.minus ∪ S.plus ∪ S.east ∧ v q = w ∧ u q ∈ K ↔
        q ∉ S.minus ∪ S.plus ∧ v q = w ∧ u' q ∈ K := fun K hK w q => by
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have hq' : q ∉ S.minus ∪ S.plus := fun h' => hq.1 (.inl h')
      exact ⟨hq', hq.2.1, (hu' hq').symm ▸ hq.2.2⟩
    · have hqK : u q ∈ K := hu' hq.1 ▸ hq.2.2
      refine ⟨fun h' => h'.elim hq.1 fun hqE => disjoint_left.1 hK hqK ?_, hq.2.1, hqK⟩
      rw [(h.eq_puncture_iff hq.1).2 hqE]
      exact H.endChart_spec.1
  exact {
    source := h.source
    holomorphic := ⟨fun q hq => ⟨(h.smooth q hq).1.congr_of_eventuallyEq
      (hev q fun h' => hq (.inl h')), (h.smooth q hq).2⟩, fun e he => by
        intro U W z hz hzt
        have hze : z ∈ insideTarget e := ⟨hz, hzt⟩
        have hq : insideParam e z ∉ S.minus ∪ S.plus := fun h' =>
          (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (insideParam_mem_interior he hze)
            (h.source.2 (.inl h'))
        have hU : U =ᶠ[𝓝 z] u ∘ insideParam e :=
          (continuousAt_insideParam hzt).eventually (hev _ hq)
        exact ⟨(h.holomorphic e he z hze).1, equation_congr hU (h.holomorphic e he z hze).2⟩⟩
    strip := fun q hq => (h.mapsTo_filled hq).2
    boundary := fun q hq => by
      rw [hu' fun h' => hq.2 (.inl h')]
      exact h.boundary q hq
    continuous := ⟨continuous_iff_continuousAt.2 fun q => by
      by_cases hq : q ∈ S.minus ∪ S.plus
      · refine continuousAt_iff_punctured_nhds.2 ?_
        rw [ha' q hq]
        refine (hta q hq).congr' ?_
        filter_upwards [hnear q] with r hr using (hu' hr).symm
      · exact (h.continuousOn.1.continuousAt (hopen.mem_nhds hq)).congr (hev q hq).symm,
      fun q hq => h.continuousOn.2.continuousAt (hopen.mem_nhds (hE q hq))⟩
    eq_puncture_iff := fun q => by
      by_cases hq : q ∈ S.minus ∪ S.plus
      · refine iff_of_false (fun h' => hβ ?_) fun h' => hE q h' hq
        rw [← h', ha' q hq]
        exact (ha q hq).2
      · rw [hu' hq, h.eq_puncture_iff hq]
    branchedCover := ⟨fun q c =>
      let ⟨r, hr, hrc⟩ := h.branchedCover.1 q c
      ⟨r, ⟨hr.1, fun h' => hr.2 (.inl h')⟩, hrc⟩, by
        obtain ⟨B, hB, hcard⟩ := h.branchedCover.2
        refine ⟨B, hB, fun w hw hwB => ?_⟩
        rw [← hcard w hw hwB]
        congr 1
        ext q
        refine ⟨fun hq => ⟨fun h' => h'.elim hq.1 fun hqE => ?_, hq.2⟩,
          fun hq => ⟨fun h' => hq.1 (.inl h'), hq.2⟩⟩
        have := h.isStripMap.boundary q (h.source.2 (.inr hqE)) hq.1
        rw [hq.2] at this
        exact this.elim hw.1.ne' hw.2.ne⟩
    tendsto := ⟨h.tendsto_bot, h.tendsto_top⟩
    hasChord := fun q => (h.hasChord q).congr (hev q (hE q q.2))
    avoids := fun q => by
      by_cases hq : q ∈ S.minus ∪ S.plus
      · rw [ha' q hq]
        exact hbase _ (.inl (ha q hq).1)
      rw [hu' hq]
      by_cases hqE : q ∈ S.east
      · rw [(h.eq_puncture_iff hq).2 hqE]
        exact hbase _ (.inl (.inl (.inl rfl)))
      · exact h.avoids q fun h' => h'.elim hq hqE
    monotone := fun t => ⟨fun j => (existsUnique_congr
      (hcurves _ (H.circle_spec.1 j).2 _)).1 ((h.monotone t).1 j), fun i => (existsUnique_congr
      (hcurves _ (H.circle_spec.2.1 i).2 _)).1 ((h.monotone t).2 i)⟩ }

end AnalyticBorderedDiagram.IsFiniteEnergyCurve

/-- **The ten conditions of the source.**  A map of a punctured surface to `Σ × [0, 1] × ℝ` is
proper and of finite energy, with the other conditions of the source, exactly when it extends to a
curve over the punctures `-` and `+`, and then in one way. -/
theorem AnalyticBorderedDiagram.isFiniteEnergyCurve_iff {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {J : H.admissibleStructures} {S : DecoratedSource k}
    [ChartedSpace (EuclideanHalfSpace 2) S.Surface] {u : S.Surface → H.Surface}
    {v : S.Surface → ℂ} : H.IsFiniteEnergyCurve g J S u v ↔
      ∃! u', EqOn u' u (S.minus ∪ S.plus)ᶜ ∧ H.IsCurve J S u' v :=
  ⟨fun h => h.existsUnique_isCurve hg, fun ⟨_, h, _⟩ => h.2.isFiniteEnergyCurve hg h.1.symm⟩

end BorderedFloer

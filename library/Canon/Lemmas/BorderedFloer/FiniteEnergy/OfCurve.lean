/-
The curves of a bordered diagram have finite energy.
-/
import Canon.Lemmas.BorderedFloer.FiniteEnergy.Curve
import Canon.Lemmas.FloerAnalysis.EN.CoveredArea
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Curves

/-!
# Curves have finite energy

A curve covers each region of the diagram as often as its domain says, and the strip at most as
often as the genus.  By the area formula both parts of its energy are finite.  It is proper since
its height is unbounded at the punctures `-` and `+` and its surface projection tends to the
puncture at the others.

## Main results

* `BorderedFloer.FiniteEnergy.lintegral_height_le`: the energy of the projection to the strip.
* `BorderedFloer.IsWeakCurve.exists_lintegral_areaJacobian_le`: the area of that to the surface.
* `BorderedFloer.AnalyticBorderedDiagram.IsCurve.isFiniteEnergyCurve`: curves have the ten
  conditions of the source.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace BorderedFloer

/-- Let a holomorphic map of a plane domain to the strip take no value more than `d` times.  Then
the integral of `φ(t) ds ∧ dt` is at most `d` for every density `φ` of total mass one. -/
theorem FiniteEnergy.lintegral_height_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : ℂ → ℂ}
    (hW : ∀ z ∈ Ω, DifferentiableAt ℂ W z) (hstrip : ∀ z ∈ Ω, (W z).re ∈ Icc (0 : ℝ) 1) {d : ℕ}
    (hd : ∀ w, (Ω ∩ W ⁻¹' {w}).encard ≤ d) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (h1 : ∫⁻ t, φ t = 1) : ∫⁻ z in Ω, φ (W z).im * ‖deriv W z‖ₑ ^ 2 ≤ d := by
  have hdet : ∀ c : ℂ, ENNReal.ofReal
      |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| = ‖c‖ₑ ^ 2 := fun c => by
    rw [ContinuousLinearMap.det, show
      (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        Algebra.lmul ℝ ℂ c from LinearMap.ext fun v => mul_comm v _,
      ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _),
      Complex.normSq_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hform := lintegral_abs_det_mul_eq_lintegral_encard_mul volume hΩ.measurableSet
    (fun z hz => ((hW z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (hφ.comp Complex.measurable_im)
  simp only [hdet, Function.comp_apply] at hform
  have hle : ∀ w : ℂ, (Ω ∩ W ⁻¹' {w}).encard * φ w.im ≤
      d * ((Icc (0 : ℝ) 1).indicator 1 w.re * φ w.im) := fun w => by
    by_cases hw : w.re ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hw, Pi.one_apply, one_mul]
      exact mul_le_mul_left (by exact_mod_cast hd w) _
    · rw [show Ω ∩ W ⁻¹' {w} = ∅ from eq_empty_of_forall_notMem fun z hz => hw (by
        rw [← mem_singleton_iff.1 hz.2]; exact hstrip z hz.1)]
      simp
  calc ∫⁻ z in Ω, φ (W z).im * ‖deriv W z‖ₑ ^ 2
      = ∫⁻ w : ℂ, (Ω ∩ W ⁻¹' {w}).encard * φ w.im := by rw [← hform]; simp only [mul_comm]
    _ ≤ ∫⁻ w : ℂ, d * ((Icc (0 : ℝ) 1).indicator 1 w.re * φ w.im) := lintegral_mono hle
    _ = d * ∫⁻ p : ℝ × ℝ, (Icc (0 : ℝ) 1).indicator 1 p.1 * φ p.2 := by
        rw [lintegral_const_mul' _ _ (by simp),
          ← Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
        rfl
    _ = d := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul
          (measurable_one.indicator measurableSet_Icc).aemeasurable hφ.aemeasurable, h1,
          lintegral_indicator_one measurableSet_Icc]
        simp

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The area covered by a curve is finite. -/
theorem IsWeakCurve.exists_lintegral_areaJacobian_le {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {V : Set H.Surface}
    {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ} (hg : IsInvariantI g)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsWeakCurve H J Pm Pp E u v) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      ∫⁻ z in insideTarget e, ENNReal.ofReal (areaJacobian g (u ∘ insideParam e) z) ≤ C := by
  have := h.source.1
  have := h.source.2
  obtain ⟨n, hn, -, -⟩ := h.exists_isDomain hJ
  obtain ⟨B, hB, -, hBr⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M := by
    obtain ⟨M, hM⟩ := (hB.image n).bddAbove
    refine ⟨M.toNat, fun a ha => ?_⟩
    obtain ⟨z, hz, hza⟩ := hBr a ha
    rw [← hn.1 a ha z hza]
    exact (hM (mem_image_of_mem n hz)).trans (Int.self_le_toNat M)
  obtain ⟨C, hC⟩ := CurveArea.exists_energy_le H hg hJ
  refine ⟨C * M, ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top M), fun e he =>
    le_trans ?_ (hC X _ _ Pm Pp E u v n M h hn hM e he)⟩
  refine (lintegral_mono fun z => ?_).trans_eq (lintegral_const_mul' 2⁻¹ _ (by simp))
  rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos two_pos]; simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (FiniteEnergy.abs_areaJacobian_le hg _ z))

namespace AnalyticBorderedDiagram

variable {J : H.admissibleStructures} {S : DecoratedSource k}
  [ChartedSpace (EuclideanHalfSpace 2) S.Surface] {u u' : S.Surface → H.Surface} {v : S.Surface → ℂ}

/-- **Curves have finite energy**, whatever the values of the surface projection at the punctures
`-` and `+`. -/
theorem IsCurve.isFiniteEnergyCurve (hg : IsInvariantI g) (h : H.IsCurve J S u' v)
    (hu : EqOn u u' (S.minus ∪ S.plus)ᶜ) : H.IsFiniteEnergyCurve g J S u v := by
  have := S.surface_spec.1
  have := h.source.1
  have hw := h.isWeakCurve
  have hopen : IsOpen (S.minus ∪ S.plus)ᶜ :=
    (S.label_spec.1.subset subset_union_left).isClosed.isOpen_compl
  have hev : ∀ q ∉ S.minus ∪ S.plus, u =ᶠ[𝓝 q] u' := fun q hq =>
    hu.eventuallyEq_of_mem (hopen.mem_nhds hq)
  have hsub : ∀ q ∉ S.minus ∪ S.plus ∪ S.east, q ∉ S.minus ∪ S.plus := fun q hq h' => hq (.inl h')
  have hE : ∀ q ∈ S.east, q ∉ S.minus ∪ S.plus := fun q hq h' =>
    disjoint_left.1 S.label_spec.2.2 h' hq
  have hin : ∀ e ∈ atlas (EuclideanHalfSpace 2) S.Surface, ∀ z ∈ insideTarget e,
      insideParam e z ∉ S.minus ∪ S.plus := fun e he z hz h' =>
    (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (insideParam_mem_interior he hz)
      (h.source.2 (.inl h'))
  have hev' : ∀ e ∈ atlas (EuclideanHalfSpace 2) S.Surface, ∀ z ∈ insideTarget e,
      u ∘ insideParam e =ᶠ[𝓝 z] u' ∘ insideParam e := fun e he z hz =>
    (continuousAt_insideParam hz.2).eventually (hev _ (hin e he z hz))
  have hc : ContinuousOn (fun q => (u q, v q)) (S.minus ∪ S.plus)ᶜ :=
    (h.continuous.1.continuousOn.congr hu).prodMk hw.continuous.2
  -- the height leaves every compact set
  have hend : ∀ q ∈ S.minus ∪ S.plus, ∀ y : H.Surface × ℂ,
      ¬ MapClusterPt y (𝓝[≠] q) fun q => (u q, v q) := fun q hq y hy => by
    have hy' := mapClusterPt_iff_frequently.1 hy {p | p.2.im ∈ Ioo (y.2.im - 1) (y.2.im + 1)}
      ((isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd)).mem_nhds
        ⟨by simp, by simp⟩)
    rcases hq with hq | hq
    · obtain ⟨r, hr, hr'⟩ := (hy'.and_eventually
        ((h.tendsto.1 q hq).eventually_le_atBot (y.2.im - 1))).exists
      exact hr'.not_gt hr.1
    · obtain ⟨r, hr, hr'⟩ := (hy'.and_eventually
        ((h.tendsto.2 q hq).eventually_ge_atTop (y.2.im + 1))).exists
      exact hr'.not_gt hr.2
  have hcurves : ∀ K : Set H.Surface, Disjoint K H.endChart.source → ∀ (w : ℂ) (q : S.Surface),
      q ∉ S.minus ∪ S.plus ∧ v q = w ∧ u' q ∈ K ↔
        q ∉ S.minus ∪ S.plus ∪ S.east ∧ v q = w ∧ u q ∈ K := fun K hK w q => by
    refine ⟨fun hq => ⟨fun h' => h'.elim hq.1 fun hqE => disjoint_left.1 hK hq.2.2 ?_, hq.2.1,
      (hu hq.1).symm ▸ hq.2.2⟩, fun hq => ⟨hsub q hq.1, hq.2.1, hu (hsub q hq.1) ▸ hq.2.2⟩⟩
    rw [(h.eq_puncture_iff q).2 hqE]
    exact H.endChart_spec.1
  have hm : MapsTo (fun q => (u q, v q)) (S.minus ∪ S.plus ∪ S.east)ᶜ
      ({H.puncture}ᶜ ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}) := fun q hq =>
    ⟨fun h' => hq (.inr ((h.eq_puncture_iff q).1 (hu (hsub q hq) ▸ h'))), h.strip q (hsub q hq)⟩
  have hm' : MapsTo (fun q => (u q, v q)) (S.minus ∪ S.plus)ᶜ
      (univ ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}) := fun q hq => ⟨mem_univ _, h.strip q hq⟩
  exact {
    source := h.source
    mapsTo := hm
    mapsTo_filled := hm'
    boundary := fun q hq => by
      rw [hu (hsub q hq.2)]
      exact h.boundary q hq
    smooth := fun q hq => ⟨(h.holomorphic.1 q hq).1.congr_of_eventuallyEq (hev q (hsub q hq)),
      (h.holomorphic.1 q hq).2⟩
    holomorphic := fun e he z hz => ⟨(h.holomorphic.2 e he z hz.1 hz.2).1,
      equation_congr (hev' e he z hz) (h.holomorphic.2 e he z hz.1 hz.2).2⟩
    proper := by
      refine (isProperMap_restrict_iff hm).2
        ⟨hc.mono fun q hq => hsub q hq, fun q hq y hy hcl => ?_⟩
      rcases not_not.1 hq with hq' | hq'
      · exact hend q hq' y (hcl.mono (nhdsWithin_mono _ fun r hr h' =>
          hq (mem_singleton_iff.1 h' ▸ hr)))
      obtain ⟨A, B, hA, hB, hyA, hpB, hAB⟩ := t2_separation (hy.1 : y.1 ≠ H.puncture)
      have h1 : ∀ᶠ r in 𝓝 q, u r ∈ B :=
        (h.continuous.1.continuousAt.congr (hev q (hE q hq')).symm).eventually_mem (hB.mem_nhds
          (by rw [hu (hE q hq'), (h.eq_puncture_iff q).2 hq']; exact hpB))
      obtain ⟨r, hr, hr'⟩ := ((mapClusterPt_iff_frequently.1 hcl (Prod.fst ⁻¹' A)
        ((hA.preimage continuous_fst).mem_nhds hyA)).and_eventually (nhdsWithin_le_nhds h1)).exists
      exact disjoint_left.1 hAB hr hr'
    proper_filled := (isProperMap_restrict_iff hm').2 ⟨hc, fun q hq y _ hcl =>
      hend q (not_not.1 hq) y (hcl.mono (nhdsWithin_mono _ fun r hr h' =>
        hq (mem_singleton_iff.1 h' ▸ hr)))⟩
    energy := by
      obtain ⟨V, -, hJ⟩ := J.2
      obtain ⟨C, hC, hCe⟩ := hw.exists_lintegral_areaJacobian_le hg hJ
      refine fun e he => ⟨C + H.genus, ENNReal.add_ne_top.2 ⟨hC, ENNReal.natCast_ne_top _⟩, ?_,
        fun φ hφ h1 => ?_⟩
      · refine le_trans (le_of_eq (setLIntegral_congr_fun (isOpen_insideTarget e).measurableSet
          fun z hz => ?_)) ((hCe e he).trans le_self_add)
        exact congrArg ENNReal.ofReal (areaJacobian_congr (hev' e he z hz))
      refine (FiniteEnergy.lintegral_height_le (W := v ∘ insideParam e) (isOpen_insideTarget e)
        (fun z hz => (h.holomorphic.2 e he z hz.1 hz.2).1) (fun z hz => h.strip _ (hin e he z hz))
        (fun w => ?_) hφ h1).trans le_add_self
      by_cases hw' : w.re ∈ Icc (0 : ℝ) 1
      · obtain ⟨hfin, hcard⟩ := hw.ncard_punctures.2.2.1 w hw'
        refine (encard_le_encard_of_injOn (f := insideParam e)
          (t := {q | q ∉ S.minus ∪ S.plus ∧ v q = w}) (fun z hz => ⟨hin e he z hz.1, hz.2⟩)
          fun z hz z' hz' hzz => ?_).trans ?_
        · rw [← toComplex_insideParam hz.1, ← toComplex_insideParam hz'.1, hzz]
        · rw [← hfin.cast_ncard_eq]
          exact_mod_cast hcard
      · rw [show insideTarget e ∩ (v ∘ insideParam e) ⁻¹' {w} = ∅ from
          eq_empty_of_forall_notMem fun z hz => hw' (by
            rw [← mem_singleton_iff.1 hz.2]; exact h.strip _ (hin e he z hz.1))]
        simp
    branchedCover := by
      refine ⟨fun q c => ?_, ?_⟩
      · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.Surface
        obtain ⟨r, ⟨hr, hrP⟩, hrc⟩ := h.branchedCover.1 q c
        have := StripCover.IsStripMap.neBot_punctured r
        obtain ⟨p, hp, hpc, hpP⟩ := ((eventually_mem_set.2 (mem_nhdsWithin_of_mem_nhds
          (isOpen_connectedComponent.mem_nhds hr))).and ((((hw.continuous.2.continuousAt
            (hopen.mem_nhds hrP)).eventually_ne hrc).filter_mono nhdsWithin_le_nhds).and
            (S.label_spec.1.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite r)))).exists
        exact ⟨p, ⟨hp, hpP⟩, hpc⟩
      · obtain ⟨B, hB, hcard⟩ := h.branchedCover.2
        refine ⟨B, hB, fun w hwI hwB => ?_⟩
        rw [← hcard w hwI hwB]
        congr 1
        ext q
        refine ⟨fun hq => ⟨hsub q hq.1, hq.2⟩,
          fun hq => ⟨fun h' => h'.elim hq.1 fun hqE => ?_, hq.2⟩⟩
        have := hw.re_east hqE
        rw [hq.2] at this
        exact hwI.2.ne this
    tendsto_bot := h.tendsto.1
    tendsto_top := h.tendsto.2
    hasChord := fun q => (h.hasChord q).congr (hev q (hE q q.2))
    avoids := fun q hq => by
      rw [hu (hsub q hq)]
      exact h.avoids q
    monotone := fun t => ⟨fun j => (existsUnique_congr
      (hcurves _ (H.circle_spec.1 j).2 _)).1 ((h.monotone t).1 j), fun i => (existsUnique_congr
      (hcurves _ (H.circle_spec.2.1 i).2 _)).1 ((h.monotone t).2 i)⟩ }

end AnalyticBorderedDiagram

end BorderedFloer

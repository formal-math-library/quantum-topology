/-
Existence of models of the maps near a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelCurve
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFacts

/-!
# Models near a curve exist

Over a cover adapted to deformations of the projection, compact parts of the reading charts carry
exponential maps on one ball of small vectors.  A centre in these parts gives the data of
the equation in the charts, and one close enough to the curve a model of the maps near it.

## Main results

* `BorderedFloer.Strips.SourceCover.exists_exponentials`: the exponential maps.
* `BorderedFloer.Strips.IsCentre.flatChartData`, `BorderedFloer.Strips.IsCentre.eastChartData`: the
  data of the equation in the charts.
* `BorderedFloer.Strips.IsSimpleCurve.exists_curveModel_radius`: the model.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X}

/-- A map that fixes a compact part of a chart at the zero vector moves it little by small
vectors. -/
theorem eventually_near_compact {d : OpenPartialHomeomorph H.Surface ℂ} {K : Set H.Surface}
    (hK : IsCompact K) (hKd : K ⊆ d.source) {F : ℂ × H.Surface → H.Surface}
    (hF : ∀ a ∈ K, ContinuousAt F (0, a)) (hF0 : ∀ a ∈ K, F (0, a) = a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ a ∈ K, F (w, a) ∈ d.source ∧ ‖d (F (w, a)) - d a‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually fun a ha => ?_
  have hd : ContinuousAt d (F (0, a)) := (hF0 a ha).symm ▸ d.continuousAt (hKd ha)
  have hlt : ∀ᶠ z : ℂ × H.Surface in 𝓝 (0, a), ‖d (F z) - d z.2‖ < ε :=
    ((hd.comp (hF a ha)).sub ((d.continuousAt (hKd ha)).comp' continuousAt_snd)).norm
      |>.eventually_lt continuousAt_const (by simpa [hF0 a ha] using hε)
  exact ((hF a ha).eventually (d.open_source.mem_nhds (by rw [hF0 a ha]; exact hKd ha))).and hlt

/-- Near a compact part of a flat chart the differences are small, and an exponential map inverts
them. -/
theorem exists_small_difference (e : FlatSystem H) {c : OpenPartialHomeomorph H.Surface ℂ}
    (hflat : IsFlatChart H c) {K : Set H.Surface} (hK : IsCompact K) (hKc : K ⊆ c.source)
    {F : ℂ → ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hinv : ∀ a ∈ K, ∀ z, ‖z - c a‖ < ρ₀ → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
      F (c a) (flatDifference e c a (c.symm z)) = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ a ∈ K, ∀ z : ℂ, ‖z - c a‖ < η → z ∈ c.target ∧
      (a, c.symm z) ∈ e.domain ∧ ‖flatDifference e c a (c.symm z)‖ < ε ∧
        F (c a) (flatDifference e c a (c.symm z)) = z := by
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ a ∈ K,
      ‖flatDifference e c a (c.symm (c a + w))‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun a ha => ?_
    have has := hKc ha
    have hza : ContinuousAt (fun z : ℂ × H.Surface => (z.2, c.symm (c z.2 + z.1)))
        ((0 : ℂ), a) := by
      have h1 : ContinuousAt (fun z : ℂ × H.Surface => c z.2) ((0 : ℂ), a) :=
        ContinuousAt.comp (g := c) (f := Prod.snd) (x := ((0 : ℂ), a)) (c.continuousAt has)
          continuousAt_snd
      refine continuousAt_snd.prodMk (ContinuousAt.comp (g := c.symm)
        (f := fun z : ℂ × H.Surface => c z.2 + z.1) (x := ((0 : ℂ), a)) ?_
        (h1.add continuousAt_fst))
      simpa using c.continuousAt_symm (c.map_source has)
    have hd : ContinuousAt (fun w => flatDifference e c w.1 w.2) (a, a) :=
      (e.contMDiffOn_flatDifference hflat.smooth).continuousOn.continuousAt
        ((e.isOpen_domain.inter (c.open_source.prod isOpen_univ)).mem_nhds
          ⟨e.diag_mem_domain fun he => hflat.puncture_notMem (he ▸ has), has, mem_univ _⟩)
    have hza' : Tendsto (fun z : ℂ × H.Surface => (z.2, c.symm (c z.2 + z.1)))
        (𝓝 ((0 : ℂ), a)) (𝓝 (a, a)) := by
      have h2 := hza.tendsto
      simp only [add_zero, c.left_inv has] at h2
      exact h2
    have hlim : Tendsto (fun z : ℂ × H.Surface =>
        ‖flatDifference e c z.2 (c.symm (c z.2 + z.1))‖) (𝓝 ((0 : ℂ), a)) (𝓝 0) := by
      have h2 := (hd.tendsto.comp hza').norm
      simp only [e.flatDifference_self, norm_zero] at h2
      exact h2
    exact hlim.eventually (eventually_lt_nhds hε)
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min η ρ₀, lt_min hη hρ₀, fun a ha z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hinv a ha z (hz.trans_le (min_le_right _ _))
  refine ⟨h1, h2, ?_, h3⟩
  simpa using hη' (z - c a) (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))) a ha

namespace SourceCover

variable {r : ℝ} (C : SourceCover H u v Pm Pp E r)

/-- **Exponential maps of the reading charts** on compact parts of them, with one radius. -/
theorem exists_exponentials (e : FlatSystem H) {K : Fin C.size → Set H.Surface}
    (hK : ∀ i, Disjoint (C.nbhd i) E → IsCompact (K i) ∧ K i ⊆ (C.readingChart i).source) :
    ∃ (F : Fin C.size → ℂ → ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ ∀ i, Disjoint (C.nbhd i) E →
      (∃ a, F i a 0 = a) ∧
      (∃ O : Set (ℂ × ℂ), (C.readingChart i '' K i) ×ˢ ball 0 ρ ⊆ O ∧
        ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => F i q.1 q.2) O ∧ ∀ q ∈ O,
          F i q.1 q.2 ∈ (C.readingChart i).target ∧ DifferentiableAt ℝ (F i q.1) q.2 ∧
            0 < CPT.planeDet (fderiv ℝ (F i q.1) q.2) ∧ (fderiv ℝ (F i q.1) q.2).IsInvertible) ∧
      ∀ a ∈ K i,
        let c := C.readingChart i
        F i (c a) 0 = c a ∧ ContinuousAt (fun q : ℂ × ℂ => F i q.1 q.2) (c a, 0) ∧
          (∀ w ∈ ball (0 : ℂ) ρ, F i (c a) w ∈ c.target ∧
            (a, c.symm (F i (c a) w)) ∈ e.domain ∧
            flatDifference e c a (c.symm (F i (c a) w)) = w ∧
            (a ∈ H.alphaSet → w.im = 0 → c.symm (F i (c a) w) ∈ H.alphaSet) ∧
            (a ∈ H.betaSet → w.re = 0 → c.symm (F i (c a) w) ∈ H.betaSet)) ∧
          ∀ z, ‖z - c a‖ < ρ → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
            F i (c a) (flatDifference e c a (c.symm z)) = z := by
  have key : ∀ i, ∃ (F : ℂ → ℂ → ℂ) (O : Set (ℂ × ℂ)) (ρ : ℝ), 0 < ρ ∧
      (Disjoint (C.nbhd i) E →
      let c := C.readingChart i
      (∃ a, F a 0 = a) ∧ (c '' K i) ×ˢ ball 0 ρ ⊆ O ∧
      ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => F q.1 q.2) O ∧
      (∀ q ∈ O, F q.1 q.2 ∈ c.target ∧ DifferentiableAt ℝ (F q.1) q.2 ∧
        0 < CPT.planeDet (fderiv ℝ (F q.1) q.2) ∧ (fderiv ℝ (F q.1) q.2).IsInvertible) ∧
      ∀ a ∈ K i, F (c a) 0 = c a ∧ ContinuousAt (fun q : ℂ × ℂ => F q.1 q.2) (c a, 0) ∧
        (∀ w ∈ ball (0 : ℂ) ρ, F (c a) w ∈ c.target ∧ (a, c.symm (F (c a) w)) ∈ e.domain ∧
          flatDifference e c a (c.symm (F (c a) w)) = w ∧
          (a ∈ H.alphaSet → w.im = 0 → c.symm (F (c a) w) ∈ H.alphaSet) ∧
          (a ∈ H.betaSet → w.re = 0 → c.symm (F (c a) w) ∈ H.betaSet)) ∧
        ∀ z, ‖z - c a‖ < ρ → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
          F (c a) (flatDifference e c a (c.symm z)) = z) := fun i => by
    by_cases hi : Disjoint (C.nbhd i) E
    swap
    · exact ⟨fun a w => a + w, ∅, 1, one_pos, fun h => absurd h hi⟩
    rcases (K i).eq_empty_or_nonempty with hKe | ⟨a₀, ha₀⟩
    · refine ⟨fun a w => a + w, ∅, 1, one_pos, fun _ => ?_⟩
      simp [hKe, contDiffOn_empty]
    set c := C.readingChart i with hc
    have hcs := (hK i hi).2
    obtain ⟨F, O, ρ, hO, hρ, hsub, hF, hF0, hmem, hinv, hα, hβ⟩ :=
      e.exists_chartExponential (C.isFlatChart_readingChart hi) (K := c '' K i)
        ((hK i hi).1.image_of_continuousOn (c.continuousOn.mono hcs))
        (image_subset_iff.2 fun a ha => c.map_source (hcs ha))
    refine ⟨F, O, ρ, hρ, fun _ => ⟨⟨_, hF0 _ (mem_image_of_mem _ ha₀)⟩, hsub, hF,
      fun q hq => ⟨(hmem q hq).2.1, ?_, (hmem q hq).2.2.2.2⟩, fun a ha => ?_⟩⟩
    · exact (((hF.contDiffAt (hO.mem_nhds hq)).comp (g := fun q : ℂ × ℂ => F q.1 q.2)
        q.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    have hca : c a ∈ c '' K i := mem_image_of_mem _ ha
    have hla : c.symm (c a) = a := c.left_inv (hcs ha)
    refine ⟨hF0 _ hca, (hF.continuousOn.continuousAt (hO.mem_nhds
      (hsub ⟨hca, mem_ball_self hρ⟩))), fun w hw => ?_, fun z hz => ?_⟩
    · obtain ⟨-, h2, h3, h4, -⟩ := hmem (c a, w) (hsub ⟨hca, hw⟩)
      rw [hla] at h3 h4
      exact ⟨h2, h3, h4, fun h => hα _ hca (by rwa [hla]) w hw,
        fun h => hβ _ hca (by rwa [hla]) w hw⟩
    · have h := hinv _ hca z hz
      rwa [hla] at h
  choose F O ρ hρ hfacts using key
  obtain ⟨ρ₀, hρ₀, hle⟩ : ∃ ρ₀ > (0 : ℝ), ∀ i, ρ₀ ≤ ρ i :=
    (eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hρ i)))).exists
        (f := 𝓝[>] (0 : ℝ))
  refine ⟨F, ρ₀, hρ₀, fun i hi => ?_⟩
  obtain ⟨h0, hsub, hF, hO, hKi⟩ := hfacts i hi
  refine ⟨h0, ⟨O i, (Set.prod_mono Subset.rfl (ball_subset_ball (hle i))).trans hsub, hF, hO⟩,
    fun a ha => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hKi a ha
  exact ⟨h1, h2, fun w hw => h3 w (ball_subset_ball (hle i) hw),
    fun z hz => h4 z (hz.trans_le (hle i))⟩

/-- Where a chart stops short of the upper end, or runs into a puncture there. -/
theorem exists_high [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp) (i : Fin C.size) :
    (∃ R : ℝ, ∀ w ∈ (C.chart i).region, w.im ≤ R) ∨
      ∃ q ∈ C.nbhd i ∩ Pp, ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < w.im →
        w ∈ (C.chart i).target ∧ (C.chart i).invFun w ∈ N := by
  by_cases hp : (C.nbhd i ∩ Pp).Nonempty
  · obtain ⟨q, hqi, hq⟩ := hp
    exact .inr ⟨q, ⟨hqi, hq⟩, fun N hN => exists_high_top hv hq (C.chart i)
      (C.insert_source_mem_nhds (.inr hq) hqi)
      (C.coord_eq i ⟨q, hqi, hv.subset_boundary (.inr hq)⟩) hN⟩
  refine .inl ?_
  by_cases hm : (C.nbhd i ∩ Pm).Nonempty
  · obtain ⟨R, hR⟩ := C.region_bot i hm
    exact ⟨R, fun w hw => (hR.subset hw).le⟩
  · obtain ⟨R, hR⟩ := (C.region_bounded i (disjoint_left.2 fun q hq hqP =>
      hqP.elim (fun h => hm ⟨q, hq, h⟩) fun h => hp ⟨q, hq, h⟩)).subset_closedBall 0
    exact ⟨R, fun w hw => (le_abs_self _).trans
      ((Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 (hR hw)))⟩

/-- Where a chart stops short of the lower end, or runs into a puncture there. -/
theorem exists_low [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp) (i : Fin C.size) :
    (∃ R : ℝ, ∀ w ∈ (C.chart i).region, -R ≤ w.im) ∨
      ∃ q ∈ C.nbhd i ∩ Pm, ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, w.im < R →
        w ∈ (C.chart i).target ∧ (C.chart i).invFun w ∈ N := by
  by_cases hm : (C.nbhd i ∩ Pm).Nonempty
  · obtain ⟨q, hqi, hq⟩ := hm
    exact .inr ⟨q, ⟨hqi, hq⟩, fun N hN => exists_high_bot hv hq (C.chart i)
      (C.insert_source_mem_nhds (.inl hq) hqi)
      (C.coord_eq i ⟨q, hqi, hv.subset_boundary (.inl hq)⟩) hN⟩
  refine .inl ?_
  by_cases hp : (C.nbhd i ∩ Pp).Nonempty
  · obtain ⟨R, hR⟩ := C.region_top i hp
    exact ⟨-R, fun w hw => by rw [neg_neg]; exact (hR.subset hw).le⟩
  · obtain ⟨R, hR⟩ := (C.region_bounded i (disjoint_left.2 fun q hq hqP =>
      hqP.elim (fun h => hm ⟨q, hq, h⟩) fun h => hp ⟨q, hq, h⟩)).subset_closedBall 0
    exact ⟨R, fun w hw => (abs_le.1 ((Complex.abs_im_le_norm w).trans
      (mem_closedBall_zero_iff.1 (hR hw)))).1⟩

open scoped Classical in
/-- The point at a small vector over a point of the surface, by exponential maps of the flat
charts, at east infinity by that of the plane in the chart at the puncture. -/
theorem exists_pointMap (F : Fin C.size → ℂ → ℂ → ℂ) {K : Fin C.size → Set H.Surface}
    (hK : ∀ i, K i ⊆ (C.readingChart i).source)
    (hF : ∀ i, Disjoint (C.nbhd i) E → ∀ a ∈ K i,
      F i (C.readingChart i a) 0 = C.readingChart i a ∧
        ContinuousAt (fun q : ℂ × ℂ => F i q.1 q.2) (C.readingChart i a, 0)) :
    ∃ G : Fin C.size → ℂ × H.Surface → H.Surface,
      (∀ i, ∀ a ∈ K i, ContinuousAt (G i) (0, a) ∧ G i (0, a) = a) ∧
      ∀ i z, (Disjoint (C.nbhd i) E →
          G i z = (C.readingChart i).symm (F i (C.readingChart i z.2) z.1)) ∧
        (¬ Disjoint (C.nbhd i) E →
          G i z = H.endChart.symm (H.endChart z.2 * Complex.exp z.1)) := by
  refine ⟨fun i z => if Disjoint (C.nbhd i) E then
      (C.readingChart i).symm (F i (C.readingChart i z.2) z.1)
    else H.endChart.symm (H.endChart z.2 * Complex.exp z.1), fun i a ha => ?_,
    fun i z => ⟨fun hi => if_pos hi, fun hi => if_neg hi⟩⟩
  have has := hK i ha
  by_cases hi : Disjoint (C.nbhd i) E
  · obtain ⟨hF0, hFc⟩ := hF i hi a ha
    simp only [if_pos hi]
    refine ⟨?_, by rw [hF0, (C.readingChart i).left_inv has]⟩
    have h1 : ContinuousAt (fun z : ℂ × H.Surface => F i (C.readingChart i z.2) z.1) (0, a) :=
      ContinuousAt.comp (g := fun q : ℂ × ℂ => F i q.1 q.2) (x := ((0 : ℂ), a)) hFc
        ((((C.readingChart i).continuousAt has).comp' continuousAt_snd).prodMk continuousAt_fst)
    refine ContinuousAt.comp (g := (C.readingChart i).symm) ?_ h1
    rw [show F i (C.readingChart i a) 0 = C.readingChart i a from hF0]
    exact (C.readingChart i).continuousAt_symm ((C.readingChart i).map_source has)
  · simp only [if_neg hi]
    rw [C.readingChart_east hi] at has
    refine ⟨?_, by simp [H.endChart.left_inv has]⟩
    refine ContinuousAt.comp (g := H.endChart.symm) ?_
      (((H.endChart.continuousAt has).comp' continuousAt_snd).mul
        (Complex.continuous_exp.continuousAt.comp' continuousAt_fst))
    simpa using H.endChart.continuousAt_symm (H.endChart.map_source has)

end SourceCover

variable {r : ℝ} {C : SourceCover H u v Pm Pp E r} {u₀ : X → H.Surface}

/-- **Far up and down a centre is static** in a chart away from east infinity, at values that an
exponential map fixes. -/
theorem IsCentre.exists_static [BorderedRiemannSurface X] (hu₀ : IsCentre C u₀)
    (hv : IsStripMap v Pm Pp) {i : Fin C.size} {K : Set H.Surface} (hK : MapsTo u₀ (C.nbhd i) K)
    {F : ℂ → ℂ → ℂ} (hF : ∀ a ∈ K, F (C.readingChart i a) 0 = C.readingChart i a)
    (hfix : ∃ a, F a 0 = a) :
    let A := fun x => C.readingChart i (u₀ (chartPoint (C.chart i) x))
    ∃ R : ℝ, (∃ a, F a 0 = a ∧ ∀ x ∈ strip ∩ chartPart (C.chart i), R < x.2 → A x = a) ∧
      ∃ a, F a 0 = a ∧ ∀ x ∈ strip ∩ chartPart (C.chart i), x.2 < -R → A x = a := by
  intro A
  have him : ∀ x : ℝ × ℝ, (toC x).im = x.2 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hfixed : ∀ q ∈ Pm ∪ Pp, q ∈ C.nbhd i →
      F (C.readingChart i (u q)) 0 = C.readingChart i (u q) := fun q hq hqi => by
    refine hF _ ?_
    rw [← (hu₀.eventually_const q hq).self_of_nhds]
    exact hK hqi
  have hmem : ∀ x ∈ strip ∩ chartPart (C.chart i), toC x ∈ closedStrip := fun x hx => by
    simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1.1
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, ∃ a, F a 0 = a ∧
      ∀ x ∈ strip ∩ chartPart (C.chart i), R < x.2 → A x = a := by
    rcases C.exists_high hv i with ⟨R, hR⟩ | ⟨q, ⟨hqi, hq⟩, hhigh⟩
    · obtain ⟨a, ha⟩ := hfix
      exact ⟨R, a, ha, fun x hx hlt => absurd (hR _ hx.2) (by rw [him]; exact hlt.not_ge)⟩
    · obtain ⟨R, hR⟩ := hhigh _ (hu₀.eventually_const q (.inr hq))
      refine ⟨R, _, hfixed q (.inr hq) hqi, fun x hx hlt => ?_⟩
      exact congrArg _ (hR (toC x) (hmem x hx) (by rw [him]; exact hlt)).2
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, ∃ a, F a 0 = a ∧
      ∀ x ∈ strip ∩ chartPart (C.chart i), x.2 < -R → A x = a := by
    rcases C.exists_low hv i with ⟨R, hR⟩ | ⟨q, ⟨hqi, hq⟩, hlow⟩
    · obtain ⟨a, ha⟩ := hfix
      exact ⟨R, a, ha, fun x hx hlt => absurd (hR _ hx.2) (by rw [him]; exact hlt.not_ge)⟩
    · obtain ⟨R, hR⟩ := hlow _ (hu₀.eventually_const q (.inl hq))
      refine ⟨-R, _, hfixed q (.inl hq) hqi, fun x hx hlt => ?_⟩
      exact congrArg _ (hR (toC x) (hmem x hx) (by rw [him, ← neg_neg R]; exact hlt)).2
  obtain ⟨a, ha, ha'⟩ := hR₁
  obtain ⟨b, hb, hb'⟩ := hR₂
  exact ⟨max R₁ R₂, ⟨a, ha, fun x hx hlt => ha' x hx ((le_max_left _ _).trans_lt hlt)⟩,
    b, hb, fun x hx hlt => hb' x hx (by linarith [le_max_right R₁ R₂])⟩

/-- The points of a chart of a cover over the strip and the region lie in its domain, and the
chart point is smooth there. -/
theorem SourceCover.chartPoint_facts [BorderedRiemannSurface X] (hv : IsStripMap v Pm Pp)
    (i : Fin C.size) :
    IsOpen (chartPart (C.chart i)) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (chartPoint (C.chart i))
        (HeegaardFloer.strip ∩ chartPart (C.chart i)) ∧
      ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
        chartPoint (C.chart i) x ∈ C.nbhd i :=
  ⟨(C.chart i).open_region.preimage toC.continuous,
    (contMDiffOn_stripChart_symm hv (C.chart i) (C.disjoint_source i)).comp
      toC.contDiff.contMDiff.contMDiffOn fun _ hx => mem_target_of_mem_chartPart _ hx,
    fun _ hx => C.mem_nbhd ((C.chart i).map_target' (mem_target_of_mem_chartPart _ hx))⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Jf : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {V : Set H.Surface} {T : B → ℂ → ℂ}
  {U : Set B} {b₀ : B} {χ : ℝ × ℝ → ℝ} {R : ℝ}

/-- A centre in a compact part of a chart away from east infinity, with an exponential map, gives
the data of the equation there. -/
theorem IsCentre.flatChartData [BorderedRiemannSurface X] (hu₀ : IsCentre C u₀)
    (hv : IsStripMap v Pm Pp) {i : Fin C.size} (hi : Disjoint (C.nbhd i) E) {K : Set H.Surface}
    (hKs : K ⊆ (C.readingChart i).source) (hK : MapsTo u₀ (C.nbhd i) K) {F : ℂ → ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hexp : ∃ O : Set (ℂ × ℂ), (C.readingChart i '' K) ×ˢ ball 0 ρ ⊆ O ∧
      ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => F q.1 q.2) O ∧ ∀ q ∈ O,
        F q.1 q.2 ∈ (C.readingChart i).target ∧ DifferentiableAt ℝ (F q.1) q.2 ∧
          0 < CPT.planeDet (fderiv ℝ (F q.1) q.2) ∧ (fderiv ℝ (F q.1) q.2).IsInvertible)
    (hJf : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : P × (ℝ × ℂ) => PathCoefficients.coefficients (Jf q.1) x₀ q.2)
      (U₀ ×ˢ PathSpace.chartDomain ℂ x₀))
    (hsplit : Jf p₀ ∈ H.structuresSplitOver V)
    (hopen : IsOpen U₀ ∧ IsOpen U ∧ p₀ ∈ U₀ ∧ b₀ ∈ U)
    (hT : ContDiff ℝ ∞ fun q : B × ℂ => T q.1 q.2)
    (hTs : ∀ b ∈ U, ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
      ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (T q.1) q.2) (b, toC x))
    (hre : ∀ b ∈ U, ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
      (T b (toC x)).re ∈ Icc (0 : ℝ) 1)
    (hhol : ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), wirtingerBar (T b₀) (toC x) = 0)
    (hTstat : ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), R < |x.2| → ∀ b ∈ U,
      wirtingerBar (T b) (toC x) = 0 ∧ (T b (toC x)).re = x.1)
    (hχ : ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ∩ HeegaardFloer.strip ⊆ chartPart (C.chart i))
    (hχstat : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t, R < t → χ (s, t) = χ (s, R + 1)) ∧
      ∀ t, t < -R → χ (s, t) = χ (s, -(R + 1)))
    (htop : ∃ a, F a 0 = a ∧ ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), R < x.2 →
      C.readingChart i (u₀ (chartPoint (C.chart i) x)) = a)
    (hbot : ∃ a, F a 0 = a ∧ ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), x.2 < -R →
      C.readingChart i (u₀ (chartPoint (C.chart i) x)) = a) :
    FlatChartData H (C.readingChart i) V Jf U₀ T U (p₀, b₀) F ρ
      (fun x => C.readingChart i (u₀ (chartPoint (C.chart i) x)))
      (chartPart (C.chart i)) χ R := by
  obtain ⟨hopenW, hπ, hπn⟩ := C.chartPoint_facts hv i
  obtain ⟨O, hO, hFO, hOf⟩ := hexp
  have hflat : IsFlatChart H (C.readingChart i) := C.isFlatChart_readingChart hi
  refine ⟨hflat, fun q hq => (C.oriented_readingChart hi q hq).le, hJf, hsplit, hopen, hT, hTs,
    hre, hhol, hρ, hopenW, contMDiffOn_iff_contDiffOn.1 fun x hx => ?_,
    ⟨O, C.readingChart i '' K, fun x hx => mem_image_of_mem _ (hK (hπn x hx)), hO, hFO, hOf⟩,
    hχ, hχstat, htop, hbot, hTstat⟩
  exact ((hflat.smooth.contMDiffAt ((C.readingChart i).open_source.mem_nhds
    (hKs (hK (hπn x hx))))).comp _
      (hu₀.smooth _ (disjoint_left.1 hi (hπn x hx)))).comp_contMDiffWithinAt x (hπ x hx)

/-- A centre at east infinity gives the data of the equation there. -/
theorem IsCentre.eastChartData [BorderedRiemannSurface X] {J : H.StructureFamily}
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hu₀ : IsCentre C u₀) (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {i : Fin C.size} (hi : ¬ Disjoint (C.nbhd i) E)
    (hV : ∀ a ∈ H.endChart.source, ‖H.endChart a‖ < r → a ∈ V)
    (hopen : IsOpen U ∧ b₀ ∈ U)
    (hTs : ∀ b ∈ U, ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
      ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (T q.1) q.2) (b, toC a))
    (hhol : ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), wirtingerBar (T b₀) (toC a) = 0)
    (hTnear : ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
      chartPoint (C.chart i) a ∈ E → ∀ᶠ z in 𝓝[HeegaardFloer.strip ∩ chartPart (C.chart i)] a,
        ∀ b ∈ U, wirtingerBar (T b) (toC z) = 0)
    (hχ : ContDiff ℝ ∞ χ ∧ (∀ a, χ a ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ∩ HeegaardFloer.strip ⊆ chartPart (C.chart i))
    (hχ0 : ∀ a : ℝ × ℝ, R ≤ |a.2| → χ a = 0) (hR : 0 ≤ R) :
    EastChartData T U b₀ (fun a => H.endChart (u₀ (chartPoint (C.chart i) a)))
      (chartPart (C.chart i)) χ R := by
  have := h.source.2
  obtain ⟨hopenW, hπ, hπn⟩ := C.chartPoint_facts h.isStripMap i
  obtain ⟨hsrc, h0, -, -, -⟩ := H.endChart_spec
  have hne := not_disjoint_iff_nonempty_inter.1 hi
  have heast : ∀ p ∈ C.nbhd i,
      u₀ p = u p ∧ u p ∈ H.endChart.source ∧ ‖H.endChart (u p)‖ < r := fun p hp =>
    ⟨hu₀.eqOn_east i hne hp, C.image_east i hne hp⟩
  set c := C.chart i with hc
  set A := fun a => H.endChart (u₀ (chartPoint c a))
  have hsrcA : ∀ a ∈ HeegaardFloer.strip ∩ chartPart c,
      u₀ (chartPoint c a) ∈ H.endChart.source := fun a ha => by
    obtain ⟨h1, h2, -⟩ := heast _ (hπn a ha)
    rw [h1]
    exact h2
  have hzero : ∀ a ∈ HeegaardFloer.strip ∩ chartPart c, (A a = 0 ↔ chartPoint c a ∈ E) :=
    fun a ha => by
      rw [← hu₀.eq_puncture_iff]
      exact ⟨fun hA => H.endChart.injOn (hsrcA a ha) hsrc (hA.trans h0.symm),
        fun hA => (congrArg _ hA).trans h0⟩
  have hcA : ContinuousOn A (HeegaardFloer.strip ∩ chartPart c) :=
    H.endChart.continuousOn.comp (hu₀.continuous.comp_continuousOn hπ.continuousOn) hsrcA
  refine ⟨hopen, hTs, hhol, hopenW,
    ⟨hcA, contMDiffOn_iff_contDiffOn.1 fun a ha => ?_⟩, fun a ha hA => ?_, hχ, hχ0, hR⟩
  · exact ((((contMDiffOn_endChart (H := H)).1.contMDiffAt (H.endChart.open_source.mem_nhds
      (hsrcA a ha.1))).comp _ (hu₀.smooth _ fun hE' => ha.2 ((hzero a ha.1).2 hE'))
        ).comp_contMDiffWithinAt a (hπ a ha.1)).mono inter_subset_left
  filter_upwards [hTnear a ha ((hzero a ha).1 hA), self_mem_nhdsWithin] with z hz1 hz
  refine ⟨hz1, fun hz0 => ?_⟩
  obtain ⟨hfS, -, -, heq⟩ := h.endReading_equation hJ c (C.disjoint_source i)
  set S := {a : ℝ × ℝ | toC a ∈ c.target ∧ c.invFun (toC a) ∉ E ∧
    u (c.invFun (toC a)) ∈ H.endChart.source}
  obtain ⟨-, h2, h3⟩ := heast _ (hπn z hz)
  have hzS : z ∈ S := ⟨mem_target_of_mem_chartPart _ hz, fun hE' => hz0 ((hzero z hz).2 hE'), h2⟩
  have hS : S ∈ 𝓝[HeegaardFloer.strip ∩ chartPart c] z := by
    filter_upwards [(hcA z hz).eventually_ne hz0, self_mem_nhdsWithin] with t ht0 ht
    exact ⟨mem_target_of_mem_chartPart _ ht, fun hE' => ht0 ((hzero t ht).2 hE'),
      (heast _ (hπn t ht)).2.1⟩
  have hud : UniqueDiffWithinAt ℝ (HeegaardFloer.strip ∩ chartPart c) z :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter hopenW z hz
  have hfd : fderivWithin ℝ A (HeegaardFloer.strip ∩ chartPart c) z =
      fderivWithin ℝ (fun a => H.endChart (u (c.invFun (toC a)))) S z := by
    rw [fderivWithin_congr' (fun t ht => congrArg _ (heast _ (hπn t ht)).1) hz]
    exact fderivWithin_of_mem_nhdsWithin hS hud ((hfS z hzS).differentiableWithinAt (by simp))
  rw [hfd]
  exact heq z hzS (hV _ h2 h3)

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Models near a simple curve with one radius.**  There is a radius such that, for every
bound, a model with this radius has a centre so close to the curve that below the bound small
changes of frame keep the points and the values near the curve are points of smaller vectors.
So models at two curves that are to be glued can have readings below both radii. -/
theorem IsSimpleCurve.exists_curveModel_radius (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hV : V ∈ 𝓝 H.puncture)
    (hJf : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : P × (ℝ × ℂ) => PathCoefficients.coefficients (Jf q.1) x₀ q.2)
      (U₀ ×ˢ PathSpace.chartDomain ℂ x₀))
    (hU₀ : IsOpen U₀) (hp₀ : p₀ ∈ U₀) (hsplit : ∀ q ∈ U₀, Jf q ∈ H.structuresSplitOver V)
    (e : FlatSystem H) (D : DeformationData v ι κ)
    (hbump : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, D.centre l = v q)
    (hD : ∀ l, ∃ b, IsFlatChart H b ∧ u '' D.core l ⊆ b.source ∧
      ∀ q ∈ b.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b q))
    {G₀ : Set H.Surface} (hG₀ : IsOpen G₀) (hG₀x : ∀ q ∈ Pm ∪ Pp, u q ∈ G₀) :
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ M : CurveModel H V Jf U₀ p₀ u v Pm Pp E ι κ,
      M.radius = ρ ∧ M.data = D ∧ M.system = e ∧
        (∀ p, M.centre =ᶠ[𝓝 p] u ∨ u p ∈ G₀ ∧ M.centre p ∈ G₀) ∧
        (∀ i, ∀ q ∈ (Pm ∪ Pp) ∩ M.cover.nbhd i, M.cover.readingChart i = flatChartAt H (u q)) ∧
        ∃ δ > (0 : ℝ), δ ≤ ε ∧ δ ≤ M.radius ∧
        (∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
          ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
            M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w) ∧
        ∃ η > (0 : ℝ), ∀ i, Disjoint (M.cover.nbhd i) E → ∀ p ∈ closure (M.cover.nbhd i),
          let c := M.cover.readingChart i
          u p ∈ c.source ∧ (M.centre p, u p) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u p)‖ < η →
            z ∈ c.target ∧ (M.centre p, c.symm z) ∈ M.system.domain ∧
              ‖flatDifference M.system c (M.centre p) (c.symm z)‖ < δ / 2 ∧
              M.expMap i (c (M.centre p))
                (flatDifference M.system c (M.centre p) (c.symm z)) = z := by
  classical
  have := h.source.1
  have := h.source.2
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hv := h.isStripMap
  obtain ⟨hsrc, h0, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨εe, hεe, heast⟩ := e.exists_near_puncture
  obtain ⟨rV, hrV, hinV⟩ : ∃ rV > (0 : ℝ), ∀ a ∈ H.endChart.source,
      ‖H.endChart a‖ < rV → a ∈ V := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), H.endChart.symm z ∈ V := by
      rw [← h0]
      exact (H.endChart.tendsto_symm hsrc).eventually hV
    obtain ⟨rV, hrV, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨rV, hrV, fun a ha hlt => H.endChart.left_inv ha ▸ hball (by simpa using hlt)⟩
  set m := min εe (min (1 / 2 : ℝ) rV)
  have hm : 0 < m := lt_min hεe (lt_min (by norm_num) hrV)
  set r := m / Real.exp 1 with hr_def
  have hr : 0 < r := div_pos hm (Real.exp_pos 1)
  have hrm : r ≤ m := div_le_self hm.le (Real.one_le_exp zero_le_one)
  have hrexp : ∀ ρ : ℝ, ρ ≤ 1 → r * Real.exp ρ ≤ m := fun ρ hρ => by
    calc r * Real.exp ρ ≤ r * Real.exp 1 := by gcongr
      _ = m := div_mul_cancel₀ m (Real.exp_pos 1).ne'
  have hr1 : r < 1 :=
    (hrm.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by norm_num)
  obtain ⟨C, f, hf, hdisc, hother, hflat⟩ := h.exists_adaptedCover D hr hD
  choose hcore hnb s hs hseq using hdisc
  obtain ⟨U, R₀, hUo, hU0, hR₀, hfacts⟩ := h.exists_chartModel_facts C D hf
    (fun l => ⟨hcore l, hnb l, hs l, hseq l⟩) hother hbump hE
  obtain ⟨χ, R₁, hR₁, hχ⟩ := h.exists_chartCutoffs C
  -- compact parts of the reading charts and the exponential maps on them
  obtain ⟨W₀, K₀, hW₀, hW₀d, hK₀⟩ := C.exists_nhds_fibreReading e one_pos
  set K : Fin C.size → Set H.Surface := fun i =>
    if Disjoint (C.nbhd i) E then K₀ i else H.endChart.symm '' closedBall 0 r with hKdef
  have hrt : closedBall (0 : ℂ) r ⊆ H.endChart.target := by
    rw [htgt]
    exact closedBall_subset_ball hr1
  have hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (C.readingChart i).source := fun i => by
    by_cases hi : Disjoint (C.nbhd i) E
    · simp only [hKdef, if_pos hi]
      exact ⟨(hK₀ i hi).1, (hK₀ i hi).2.1⟩
    · simp only [hKdef, if_neg hi, C.readingChart_east hi]
      exact ⟨(isCompact_closedBall _ _).image_of_continuousOn
        (H.endChart.continuousOn_symm.mono hrt),
        image_subset_iff.2 fun z hz => H.endChart.map_target (hrt hz)⟩
  obtain ⟨F, ρ₀, hρ₀, hexp⟩ := C.exists_exponentials e (K := K) fun i _ => hK i
  set ρ := min ρ₀ (min 1 (e.gap / 2))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min one_pos (half_pos e.gap_pos))
  have hρle : ρ ≤ ρ₀ := min_le_left _ _
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  -- the points of small vectors, and how near they stay
  obtain ⟨G, hG, hGeq⟩ := C.exists_pointMap F (fun i => (hK i).2)
    fun i hi a ha => ⟨((hexp i hi).2.2 a ha).1, ((hexp i hi).2.2 a ha).2.1⟩
  obtain ⟨δ₀, hδ₀, hδ⟩ : ∃ δ₀ > (0 : ℝ), ∀ w ∈ ball (0 : ℂ) δ₀, ∀ i j, ∀ a ∈ K i ∩ K j,
      G i (w, a) ∈ (C.readingChart j).source ∧
        ‖C.readingChart j (G i (w, a)) - C.readingChart j a‖ < ρ :=
    Metric.eventually_nhds_iff_ball.1 <| eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_near_compact ((hK i).1.inter_right (hK j).1.isClosed)
        (inter_subset_right.trans (hK j).2) (fun a ha => (hG i a ha.1).1)
        (fun a ha => (hG i a ha.1).2) hρ
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  set δ := min ε (min δ₀ ρ)
  have hδpos : 0 < δ := lt_min hε (lt_min hδ₀ hρ)
  have hnear : ∀ i, Disjoint (C.nbhd i) E → ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ a ∈ K i, ∀ z : ℂ,
      let c := C.readingChart i
      ‖z - c a‖ < η → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
        ‖flatDifference e c a (c.symm z)‖ < ε ∧
        F i (c a) (flatDifference e c a (c.symm z)) = z := fun i hi ε hε =>
    exists_small_difference e (C.isFlatChart_readingChart hi) (hK i).1 (hK i).2 hρ₀
      (fun a ha => ((hexp i hi).2.2 a ha).2.2.2) hε
  obtain ⟨η₁, hη₁, hclose⟩ : ∃ η₁ > (0 : ℝ), ∀ i, Disjoint (C.nbhd i) E → ∀ a ∈ K i, ∀ z : ℂ,
      let c := C.readingChart i
      ‖z - c a‖ < η₁ → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
        ‖flatDifference e c a (c.symm z)‖ < δ / 2 ∧
        F i (c a) (flatDifference e c a (c.symm z)) = z := by
    have hex : ∀ i, ∃ η > (0 : ℝ), Disjoint (C.nbhd i) E → ∀ a ∈ K i, ∀ z : ℂ,
        let c := C.readingChart i
        ‖z - c a‖ < η → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
          ‖flatDifference e c a (c.symm z)‖ < δ / 2 ∧
          F i (c a) (flatDifference e c a (c.symm z)) = z := fun i => by
      by_cases hi : Disjoint (C.nbhd i) E
      · obtain ⟨η, hη, h'⟩ := hnear i hi (δ / 2) (half_pos hδpos)
        exact ⟨η, hη, fun _ => h'⟩
      · exact ⟨1, one_pos, fun h' => absurd h' hi⟩
    choose η hη hη' using hex
    obtain ⟨η₁, hη₁, hle⟩ : ∃ η₁ > (0 : ℝ), ∀ i, η₁ ≤ η i :=
      (eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hη i)))).exists
          (f := 𝓝[>] (0 : ℝ))
    exact ⟨η₁, hη₁, fun i hi a ha z hz => hη' i hi a ha z (hz.trans_le (hle i))⟩
  -- the centre
  obtain ⟨W₁, K₁, hW₁, hW₁d, hK₁⟩ := C.exists_nhds_fibreReading e (half_pos hη₁)
  obtain ⟨u₀, hu₀, hu₀W, hu₀G⟩ := h.exists_isCentre hJ C hr1 (hW₀.inter hW₁)
    (fun a => ⟨hW₀d a, hW₁d a⟩) hG₀ hG₀x
  have heastc : ∀ i, ¬ Disjoint (C.nbhd i) E → ∀ p ∈ C.nbhd i,
      u₀ p = u p ∧ u p ∈ H.endChart.source ∧ ‖H.endChart (u p)‖ < r := fun i hi p hp =>
    ⟨hu₀.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hi) hp,
      C.image_east i (not_disjoint_iff_nonempty_inter.1 hi) hp⟩
  have hcent : ∀ i, MapsTo u₀ (C.nbhd i) (K i) := fun i p hp => by
    by_cases hi : Disjoint (C.nbhd i) E
    · simp only [hKdef, if_pos hi]
      exact ((hK₀ i hi).2.2 u₀ p hp (hu₀W p).1).2.1
    · obtain ⟨h1, h2, h3⟩ := heastc i hi p hp
      simp only [hKdef, if_neg hi]
      exact ⟨_, mem_closedBall_zero_iff.2 h3.le, by rw [h1, H.endChart.left_inv h2]⟩
  have hstat : ∀ i, ∃ R : ℝ, Disjoint (C.nbhd i) E →
      (∃ a, F i a 0 = a ∧ ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), R < x.2 →
        C.readingChart i (u₀ (chartPoint (C.chart i) x)) = a) ∧
      ∃ a, F i a 0 = a ∧ ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), x.2 < -R →
        C.readingChart i (u₀ (chartPoint (C.chart i) x)) = a := fun i => by
    by_cases hi : Disjoint (C.nbhd i) E
    · obtain ⟨R, hR⟩ := hu₀.exists_static hv (hcent i)
        (fun a ha => ((hexp i hi).2.2 a ha).1) (hexp i hi).1
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose Rc hRc using hstat
  obtain ⟨R, hR0, hR1, hR2⟩ : ∃ R : ℝ, R₀ ≤ R ∧ R₁ ≤ R ∧ ∀ i, Rc i ≤ R :=
    ((eventually_ge_atTop R₀).and ((eventually_ge_atTop R₁).and
      (eventually_all.2 fun i => eventually_ge_atTop (Rc i)))).exists
  have hchart : ∀ i ∉ range f, EqOn (C.chart i).toFun v (C.chart i).source ∧
      ∀ l, Disjoint (C.nbhd i) (D.core l) := hother
  have hstatic : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, (∀ t, R < t → χ i (a, t) = χ i (a, R + 1)) ∧
      ∀ t, t < -R → χ i (a, t) = χ i (a, -(R + 1)) := fun i a ha => by
    obtain ⟨h1, h2⟩ := (hχ i).2.1 a ha
    exact ⟨fun t ht => (h1 t (hR1.trans_lt ht)).trans (h1 (R + 1) (by linarith)).symm,
      fun t ht => (h2 t (by linarith)).trans (h2 (-(R + 1)) (by linarith)).symm⟩
  have hflatdata : ∀ i, Disjoint (C.nbhd i) E →
      FlatChartData H (C.readingChart i) V Jf U₀ (chartModel D f s i) U (p₀, (0 : D.Parameter))
        (F i) ρ (fun x => C.readingChart i (u₀ (chartPoint (C.chart i) x)))
        (chartPart (C.chart i)) (χ i) R := fun i hi => by
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := hfacts i
    obtain ⟨-, ⟨O, hO, hO'⟩, -⟩ := hexp i hi
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hRc i hi
    exact hu₀.flatChartData hv hi (hK i).2 (hcent i) hρ
      ⟨O, (Set.prod_mono Subset.rfl (ball_subset_ball hρle)).trans hO, hO'⟩ hJf (hsplit p₀ hp₀)
      ⟨hU₀, hUo, hp₀, hU0⟩ f1 f2 f3 f4 (fun x hx hlt => f5 x hx (hR0.trans_lt hlt)) (hχ i).1
      (hstatic i) ⟨a, ha, fun x hx hlt => ha' x hx ((hR2 i).trans_lt hlt)⟩
      ⟨b, hb, fun x hx hlt => hb' x hx (by linarith [hR2 i])⟩
  have heastdata : ∀ i, ¬ Disjoint (C.nbhd i) E →
      EastChartData (chartModel D f s i) U (0 : D.Parameter)
        (fun x => H.endChart (u₀ (chartPoint (C.chart i) x)))
        (chartPart (C.chart i)) (χ i) R := fun i hi => by
    obtain ⟨-, f2, -, f4, -, f6⟩ := hfacts i
    have hpp : Disjoint (C.nbhd i) (Pm ∪ Pp) := by
      obtain ⟨q, hqi, hqE⟩ := not_disjoint_iff.1 hi
      exact disjoint_left.2 fun p hp hpP => disjoint_left.1 h.punctures.2.2.2 hpP
        (C.puncture_single i ⟨.inl hpP, hp⟩ ⟨.inr hqE, hqi⟩ ▸ hqE)
    exact hu₀.eastChartData h hJ hi
      (fun a ha hlt => hinV a ha
        (hlt.trans_le (hrm.trans ((min_le_right _ _).trans (min_le_right _ _)))))
      ⟨hUo, hU0⟩ f2 f4 f6 (hχ i).1 (fun x hx => (hχ i).2.2.1 hpp x (hR1.trans hx))
      (hR₁.trans hR1)
  have hspec : ∀ i, Disjoint (C.nbhd i) E → ∀ p ∈ (C.chart i).source,
      u₀ p ∈ K i ∧ u₀ p ∈ (C.readingChart i).source := fun i _ p hp =>
    ⟨hcent i (C.mem_nbhd hp), (hK i).2 (hcent i (C.mem_nbhd hp))⟩
  let M : CurveModel H V Jf U₀ p₀ u v Pm Pp E ι κ :=
    { data := D, size := r, cover := C, disc := f, scale := s, system := e, centre := u₀
      expMap := F, radius := ρ, params := U, cutoff := χ, height := R
      isCentre := hu₀
      centre_compact := fun i => ⟨K i, (hK i).1, (hK i).2, hcent i⟩
      disc_injective := hf
      disc_chart := fun l => ⟨hcore l, hnb l, hs l, hseq l⟩
      other_chart := hchart
      radius_pos := hρ
      flat_data := hflatdata
      east_data := heastdata
      split := hsplit
      isOpen_params := ⟨hU₀, hp₀, hUo, hU0⟩
      cutoff_one := fun i => (hχ i).2.2.2
      expMap_spec := fun i hi p hp w hw => by
        obtain ⟨hK', hs'⟩ := hspec i hi p hp
        obtain ⟨h1, -, h3, -⟩ := (hexp i hi).2.2 _ hK'
        exact ⟨h1, h3 w (ball_subset_ball hρle hw)⟩
      expMap_small := fun i hi ε hε => by
        obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_near_compact
          (hK i).1 (hK i).2 (fun a ha => (hG i a ha).1) (fun a ha => (hG i a ha).2) hε)
        refine ⟨min d ρ₀, lt_min hd hρ₀, fun p hp w hw => ?_⟩
        obtain ⟨hK', hs'⟩ := hspec i hi p hp
        obtain ⟨-, hlt⟩ := hd' w (ball_subset_ball (min_le_left _ _) hw) _ hK'
        rw [(hGeq i _).1 hi] at hlt
        rwa [(C.readingChart i).right_inv
          (((hexp i hi).2.2 _ hK').2.2.1 w (ball_subset_ball (min_le_right _ _) hw)).1] at hlt
      expMap_near := fun i hi ε hε => by
        obtain ⟨η, hη, h'⟩ := hnear i hi ε hε
        exact ⟨η, hη, fun p hp z => h' _ (hspec i hi p hp).1 z⟩
      east_spec := by
        refine ⟨((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self e.gap_pos),
          hρ1.trans_lt (by linarith [Real.pi_gt_three]),
          ((hrexp ρ hρ1).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
            (by norm_num),
          fun a ha hlt => hinV a ha (hlt.trans_le ((hrexp ρ hρ1).trans
            ((min_le_right _ _).trans (min_le_right _ _)))),
          fun i hi p hp hne z => ?_⟩
        obtain ⟨h1, h2, h3⟩ := heastc i hi p hp
        rw [← h1] at h2 h3
        have h4 : ‖H.endChart (u₀ p)‖ < εe := h3.trans_le (hrm.trans (min_le_left _ _))
        rw [SourceCover.fibreReading, SourceCover.readingFactor, if_neg hi,
          C.readingChart_east hi, (heast _ h2 hne h4).1, fderiv_change_self h2,
          ContinuousLinearMap.id_apply, ← mul_assoc,
          inv_mul_cancel₀ (FlatSystem.endChart_ne_zero h2 hne), one_mul] }
  refine ⟨M, rfl, rfl, rfl, hu₀G, fun i q hq => ?_, δ, hδpos, min_le_left _ _,
    (min_le_right _ _).trans (min_le_right _ _),
    fun i j q hq hqE w hw => ?_, η₁ / 2, half_pos hη₁, fun i hi p hp => ?_⟩
  · show C.readingChart i = _
    rw [SourceCover.readingChart, if_pos (disjoint_left.2 fun p hp hpE => disjoint_left.1
      h.punctures.2.2.2 hq.1 (C.puncture_single i ⟨.inl hq.1, hq.2⟩ ⟨.inr hpE, hp⟩ ▸ hpE))]
    exact hflat i q hq
  · have hwρ : ‖w‖ < M.radius := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hai := hcent i (C.mem_nbhd hq.1)
    have haj := hcent j (C.mem_nbhd hq.2)
    obtain ⟨w', hw', hpt⟩ : ∃ w' : ℂ, ‖w'‖ < δ ∧ M.point i q w = G i (w', u₀ q) := by
      by_cases hi : Disjoint (C.nbhd i) E
      · exact ⟨_, (M.norm_factor_mul hi q w).trans_lt hw, by
          rw [(hGeq i _).1 hi]; simp only [CurveModel.point, M, if_pos hi]⟩
      · exact ⟨scalarEquiv w, (norm_le_pi_norm w 0).trans_lt hw, by
          rw [(hGeq i _).2 hi]; simp only [CurveModel.point, M, if_neg hi]⟩
    obtain ⟨hzs, hzlt⟩ := hδ w'
      (mem_ball_zero_iff.2 (hw'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) i j _
      ⟨hai, haj⟩
    rw [← hpt] at hzs hzlt
    have hne := M.centre_ne_puncture hqE
    conv_lhs => rw [← M.fibreReading_point hq.1 hqE hwρ]
    rw [SourceCover.frameChange_fibreReading ((hK j).2 haj) ((hK i).2 hai) hne]
    by_cases hj : Disjoint (C.nbhd j) E
    · obtain ⟨-, -, -, hinv⟩ := (hexp j hj).2.2 _ haj
      obtain ⟨-, -, h3⟩ := hinv _ (hzlt.trans_le hρle)
      rw [(C.readingChart j).left_inv hzs] at h3
      rw [CurveModel.point, if_pos hj, SourceCover.fibreReading,
        ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc,
        mul_inv_cancel₀ (SourceCover.readingFactor_ne_zero ((hK j).2 haj) hne), one_mul]
      exact (congrArg _ h3).trans ((C.readingChart j).left_inv hzs)
    · obtain ⟨η', -, h'⟩ := M.point_fibreReading j
      exact h' q hq.2 hqE _ hzs (M.point_ne_puncture hq.1 hqE hwρ) fun hd => absurd hd hj
  · set c := C.readingChart i with hc_def
    have hsrc_p : u p ∈ K₀ i ∧ u₀ p ∈ K i := by
      refine ⟨?_, ?_⟩
      · exact ((hK₀ i hi).1.isClosed.closure_subset_iff.2 (image_subset_iff.2 fun q hq =>
          ((hK₀ i hi).2.2 u₀ q hq (hu₀W q).1).1)) (image_closure_subset_closure_image
            h.continuous.1 (mem_image_of_mem u hp))
      · exact ((hK i).1.isClosed.closure_subset_iff.2 (hcent i).image_subset)
          (image_closure_subset_closure_image hu₀.continuous (mem_image_of_mem u₀ hp))
    have hup : u p ∈ c.source := (hK₀ i hi).2.1 hsrc_p.1
    have hlt : ‖c (u₀ p) - c (u p)‖ ≤ η₁ / 2 := by
      have := mem_closure_iff_nhdsWithin_neBot.1 hp
      refine le_of_tendsto (x := 𝓝[C.nbhd i] p)
        ((((c.continuousAt ((hK i).2 hsrc_p.2)).comp hu₀.continuous.continuousAt).sub
          ((c.continuousAt hup).comp h.continuous.1.continuousAt)).norm.tendsto.mono_left
            nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact ((hK₁ i hi).2.2 u₀ q hq (hu₀W q).2).2.2.2.1.le
    obtain ⟨-, hdom, -⟩ := hclose i hi _ hsrc_p.2 (c (u p))
      (by rw [norm_sub_rev]; exact hlt.trans_lt (half_lt_self hη₁))
    rw [c.left_inv hup] at hdom
    refine ⟨hup, hdom, fun z hz => hclose i hi _ hsrc_p.2 z ?_⟩
    calc ‖z - C.readingChart i (u₀ p)‖
        ≤ ‖z - C.readingChart i (u p)‖ + ‖C.readingChart i (u p) - C.readingChart i (u₀ p)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < η₁ / 2 + η₁ / 2 := add_lt_add_of_lt_of_le hz (by rwa [norm_sub_rev])
      _ = η₁ := add_halves η₁

end BorderedFloer.Strips

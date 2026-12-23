/-
Continuity of the map of a family of sections of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsValues
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFibre
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroCriterion

/-!
# The map of a family depends continuously on the family and the point

For small families the map of a model is in every chart the point of the value in its frame, and
this is continuous in the family and the point.  At a puncture at the ends the values tend to zero,
locally uniformly in the family, so the map is continuous there as well.

## Main results

* `BorderedFloer.Strips.CurveModel.continuousAt_point`: the points of vectors.
* `BorderedFloer.Strips.CurveModel.continuousAt_curve`: the map.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- Converging sections at points running to the ends of the strip have values tending to zero. -/
theorem tendsto_rep_of_ends {α : Type*} {l : Filter α} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {g : α → TR.StripSections d p} {ξ : TR.StripSections d p}
    (hg : Tendsto g l (𝓝 ξ)) {x : α → ℝ × ℝ} (hx : ∀ᶠ a in l, x a ∈ strip)
    (hT : ∀ T : ℝ, ∀ᶠ a in l, T ≤ |(x a).2|) :
    Tendsto (fun a => CR.rep (g a) (x a)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT₀⟩ := TR.exists_norm_rep_le_of_large hp hp' ξ (half_pos (half_pos hε))
  have hlim : Tendsto (fun a => ‖TR.stripEval hp hp' (g a) - TR.stripEval hp hp' ξ‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((TR.stripEval hp hp').continuous.tendsto ξ).comp hg)
  filter_upwards [hlim.eventually (eventually_lt_nhds (half_pos hε)), hx, hT T] with a ha hxa hTa
  have h := (TR.stripEval hp hp' (g a) - TR.stripEval hp hp' ξ).norm_coe_le_norm (x a)
  rw [BoundedContinuousFunction.sub_apply, TR.stripEval_apply, TR.stripEval_apply,
    TR.stripClamp_of_mem hxa] at h
  rw [dist_zero_right]
  linarith [hT₀ (x a) hxa hTa, norm_le_norm_sub_add (CR.rep (g a) (x a)) (CR.rep ξ (x a))]

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- **Points are continuous** in the point of the source and the vector. -/
theorem continuousAt_point {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    {w : Fin 1 → ℂ} (hw : ‖w‖ < M.radius) :
    ContinuousAt (fun a : X × (Fin 1 → ℂ) => M.point i a.1 a.2) (q, w) := by
  have hnhds : ∀ᶠ a : X × (Fin 1 → ℂ) in 𝓝 (q, w),
      a.1 ∈ (M.cover.chart i).source ∧ ‖a.2‖ < M.radius :=
    (continuousAt_fst.eventually_mem ((M.cover.chart i).open_source.mem_nhds hq)).and
      ((continuous_norm.comp continuous_snd).continuousAt.eventually (eventually_lt_nhds hw))
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · set c := M.cover.readingChart i with hc
    set co : X → ℝ × ℝ := fun a => Complex.equivRealProdCLM ((M.cover.chart i).toFun a)
    have hco : ContinuousAt co q := Complex.equivRealProdCLM.continuous.continuousAt.comp
      ((M.cover.chart i).continuousOn_toFun.continuousAt
        ((M.cover.chart i).open_source.mem_nhds hq))
    have hin : ∀ᶠ a : X × (Fin 1 → ℂ) in 𝓝 (q, w), (co a.1, a.2) ∈
        (strip ∩ chartPart (M.cover.chart i)) ×ˢ ball (0 : Fin 1 → ℂ) M.radius :=
      hnhds.mono fun a ha => ⟨M.coord_mem ha.1, mem_ball_zero_iff.2 ha.2⟩
    have hpt : ∀ a : X × (Fin 1 → ℂ), a.1 ∈ (M.cover.chart i).source → ‖a.2‖ < M.radius →
        c (M.point i a.1 a.2) = scalarEquiv (fibreChart (M.expMap i) (M.map i) (co a.1) a.2) :=
      fun a ha ha' => by
        rw [← M.fibre_flat hi (M.coord_mem ha) ha', M.scalarEquiv_fibre, M.chartPoint_coord ha]
    set F : (ℝ × ℝ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
      fun z => fibreChart (M.expMap i) (M.map i) z.1 z.2
    have hF : ContinuousWithinAt F
        ((strip ∩ chartPart (M.cover.chart i)) ×ˢ ball (0 : Fin 1 → ℂ) M.radius) (co q, w) :=
      (M.flat_data i hi).fibre_facts.1.continuousOn (co q, w) hin.self_of_nhds
    have hg : ContinuousAt (fun a : X × (Fin 1 → ℂ) => (co a.1, a.2)) (q, w) :=
      (ContinuousAt.comp (x := (q, w)) (g := co) hco continuousAt_fst).prodMk continuousAt_snd
    have hFg : ContinuousAt (fun a : X × (Fin 1 → ℂ) => F (co a.1, a.2)) (q, w) :=
      Tendsto.comp (g := F) hF (tendsto_nhdsWithin_iff.2 ⟨hg, hin⟩)
    have hval : ContinuousAt (fun a : X × (Fin 1 → ℂ) =>
        scalarEquiv (fibreChart (M.expMap i) (M.map i) (co a.1) a.2)) (q, w) :=
      ContinuousAt.comp (g := scalarEquiv) scalarEquiv.continuous.continuousAt hFg
    have ht : scalarEquiv (fibreChart (M.expMap i) (M.map i) (co q) w) ∈ c.target :=
      hpt (q, w) hq hw ▸ c.map_source (M.point_mem hq hw)
    refine ((c.continuousAt_symm ht).comp_of_eq hval rfl).congr ?_
    filter_upwards [hnhds] with a ha
    rw [Function.comp_apply, ← hpt a ha.1 ha.2, c.left_inv (M.point_mem ha.1 ha.2)]
  · have hn := M.cover.mem_nbhd hq
    have hval : ContinuousAt (fun a : X × (Fin 1 → ℂ) =>
        H.endChart (M.centre a.1) * Complex.exp (scalarEquiv a.2)) (q, w) :=
      (ContinuousAt.comp (x := (q, w)) (f := fun a : X × (Fin 1 → ℂ) => M.centre a.1)
        (g := H.endChart) (H.endChart.continuousAt (M.norm_endChart_centre hi hn).1)
        (M.isCentre.continuous.comp continuous_fst).continuousAt).mul
          (scalarEquiv.continuous.comp continuous_snd).continuousAt.cexp
    refine ((H.endChart.continuousAt_symm (M.east_value hi hn hw).1).comp_of_eq hval rfl).congr
      (.of_forall fun a => ?_)
    simp only [Function.comp_apply, point, if_neg hi]

/-- At a puncture at the ends the centre is the curve. -/
theorem centre_of_puncture {q : X} (hq : q ∈ Pm ∪ Pp) : M.centre q = u q :=
  (M.isCentre.eventually_const q hq).self_of_nhds

/-- Off the punctures at the ends some chart with a cut-off function not zero holds the point. -/
theorem exists_psi_ne_zero {q : X} (hq : q ∉ Pm ∪ Pp) :
    ∃ i, q ∈ (M.cover.chart i).source ∧ M.cover.psi i q ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, M.cover.psi l q ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := M.cover.psi.sum_eq_one (mem_univ q)
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun l _ => h l] at h1
    exact zero_ne_one h1
  exact ⟨l, (M.cover.source_eq l).symm.subset
    ⟨M.cover.psi_subset l (subset_tsupport _ hl), hq⟩, hl⟩

variable [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hp : 2 < p) (hp' : p ≠ ⊤)

include hp hp' in
/-- Small readings stay small nearby. -/
theorem eventually_rep_le {δ δ' : ℝ} (h0 : 0 ≤ δ) (hlt : δ < δ')
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ δ) :
    ∀ᶠ η' in 𝓝 η, ∀ i x,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η' i) x‖ ≤ δ' := by
  refine eventually_all.2 fun i => ?_
  have hc : Continuous fun η' => TR.stripEval hp hp'
      (combine (M.cover.reading hv (M.isFrame hbd hv)) p η' i) :=
    (TR.stripEval hp hp').continuous.comp ((continuous_apply i).comp
      (combine (M.cover.reading hv (M.isFrame hbd hv)) p).continuous)
  have h : ‖TR.stripEval hp hp' (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i)‖ < δ' :=
    ((BoundedContinuousFunction.norm_le h0).2 fun x => by
      rw [TR.stripEval_apply]
      exact hη i _).trans_lt hlt
  filter_upwards [hc.norm.continuousAt.eventually (eventually_lt_nhds h)] with η' hη' x
  exact (TR.norm_rep_le_stripEval hp hp' _ x).trans hη'.le

/-- **The map in every chart**, for readings below a change radius. -/
theorem curve_eq_of_rep (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c)
    (i : Fin M.cover.size) {q : X} (hq : q ∈ (M.cover.chart i).source) :
    M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q) ∧
      (M.cover.psi i q ≠ 0 →
        ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < δ) := by
  have hle : ∀ l, ∀ a ∈ (M.cover.chart l).source, M.cover.psi l a ≠ 0 →
      ‖M.cover.patch (M.cover.frameChange M.centre) η l a‖ < δ := fun l a ha hψ => by
    rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) η ha (subset_tsupport _ hψ)]
    exact (hη l _).trans_lt hc
  exact ⟨hδ.curve_eq hv hbd hle i hq, hle i q hq⟩

include hv hbd hp hp' in
/-- Towards a puncture at the ends the values tend to zero, locally uniformly in the family. -/
theorem tendsto_patch_puncture {q : X} (hq : q ∈ Pm ∪ Pp) {i : Fin M.cover.size}
    (hi : q ∈ M.cover.nbhd i) (η : Fin M.cover.size → TR.StripSections 1 p) :
    Tendsto (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      M.cover.patch (M.cover.frameChange M.centre) a.1 i a.2)
      (𝓝 η ×ˢ 𝓝[(M.cover.chart i).source] q) (𝓝 0) := by
  have hle : 𝓝[(M.cover.chart i).source] q ≤ 𝓝[≠] q := nhdsWithin_mono _ fun a ha he =>
    disjoint_left.1 (M.cover.disjoint_source i) ha (mem_singleton_iff.1 he ▸ hq)
  have hcv : ∀ a ∈ (M.cover.chart i).source, (M.cover.chart i).toFun a = v a :=
    fun a ha => M.cover.coord_eq i ⟨q, hi, hv.subset_boundary hq⟩ ha
  have hin : ∀ᶠ a in 𝓝[(M.cover.chart i).source] q,
      a ∈ (M.cover.chart i).source ∧ M.cover.psi i a = 1 :=
    eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (M.cover.eventually_psi_eq_one (.inl hq) hi))
  have hsnd : Tendsto Prod.snd (𝓝 η ×ˢ 𝓝[(M.cover.chart i).source] q)
      (𝓝[(M.cover.chart i).source] q) := tendsto_snd
  refine Tendsto.congr' ?_ (tendsto_rep_of_ends hp hp'
    (((continuous_apply i).comp
      (combine (M.cover.reading hv (M.isFrame hbd hv)) p).continuous).tendsto η |>.comp tendsto_fst)
    (x := fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      Complex.equivRealProdCLM ((M.cover.chart i).toFun a.2))
    ((hsnd.eventually hin).mono fun a ha => (M.coord_mem ha.1).1) fun T => ?_)
  · filter_upwards [hsnd.eventually hin] with a ha
    exact M.patch_eq_rep hv hp' (M.isFrame hbd hv) a.1 ha.1 (subset_tsupport _ (by simp [ha.2]))
  · refine hsnd.eventually (p := fun a => T ≤ |(Complex.equivRealProdCLM
      ((M.cover.chart i).toFun a)).2|) ?_
    rcases hq with hm | htop
    · filter_upwards [((hv.tendsto_bot q hm).mono_left hle).eventually (eventually_le_atBot (-T)),
        hin] with a ha ha'
      simpa [hcv a ha'.1] using (le_neg.1 ha).trans (neg_le_abs _)
    · filter_upwards [((hv.tendsto_top q htop).mono_left hle).eventually (eventually_ge_atTop T),
        hin] with a ha ha'
      simpa [hcv a ha'.1] using ha.trans (le_abs_self _)

include hp in
/-- **The map is continuous** in the family and the point, for readings below a change radius. -/
theorem continuousAt_curve (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c) (q : X) :
    ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X => M.curve a.1 a.2)
      (η, q) := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hsmall := M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
    fun l x => (hη l x).trans (le_max_left c 0)
  by_cases hq : q ∈ Pm ∪ Pp
  · obtain ⟨i, hi⟩ : ∃ i, q ∈ M.cover.nbhd i := mem_iUnion.1 (M.cover.covers.symm ▸ mem_univ q)
    set e := M.cover.readingChart i
    have hs : u q ∈ e.source := M.centre_of_puncture hq ▸ M.mapsTo_centre i hi
    show Tendsto _ (𝓝 (η, q)) (𝓝 (M.curve η q))
    rw [M.curve_of_puncture η hq, nhds_prod_eq]
    intro W hW
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((e.continuousAt_symm (e.map_source hs)).preimage_mem_nhds
        (t := W) (by rwa [e.left_inv hs]))
    obtain ⟨d, hd, hnear⟩ := M.exists_point_near i i hε
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
      ((((M.tendsto_patch_puncture hv hbd hp hp' hq hi η).eventually
        (Metric.ball_mem_nhds 0 hd))).and ((hsmall.prod_mk
          (nhdsWithin_le_nhds (s := (M.cover.chart i).source)
            (M.isCentre.eventually_const q hq))).and
        ((tendsto_snd : Tendsto Prod.snd
            (𝓝 η ×ˢ 𝓝[(M.cover.chart i).source] q) _).eventually self_mem_nhdsWithin)))
    have hin : ∀ᶠ a in 𝓝 q, a ≠ q → a ∈ (M.cover.chart i).source := by
      filter_upwards [(M.cover.isOpen_nbhd i).mem_nhds hi,
        ((hv.finite.subset sdiff_subset : ((Pm ∪ Pp) \ {q}).Finite).isClosed.isOpen_compl).mem_nhds
          fun h => h.2 rfl] with a ha hP hne
      exact (M.cover.source_eq i).symm.subset ⟨ha, fun h => hP ⟨h, hne⟩⟩
    refine eventually_prod_iff.2 ⟨pa, hpa, fun a => (a ∈ (M.cover.chart i).source → pb a) ∧
      (a ≠ q → a ∈ (M.cover.chart i).source), (eventually_nhdsWithin_iff.1 hpb).and hin,
      fun {η'} h1 {a} h2 => ?_⟩
    show M.curve η' a ∈ W
    by_cases hne : a = q
    · rw [hne, M.curve_of_puncture η' hq]
      exact mem_of_mem_nhds hW
    obtain ⟨hw, ⟨hη', hcen⟩, has⟩ := hab h1 (h2.1 (h2.2 hne))
    obtain ⟨hmem, hlt⟩ := hnear a ⟨has, has⟩ _ (mem_ball_zero_iff.1 hw)
    rw [hcen] at hlt
    have h := hball (mem_ball_iff_norm.2 hlt)
    rw [mem_preimage, e.left_inv hmem] at h
    rwa [(M.curve_eq_of_rep hv hbd hp' hδ hc'δ hη' i has).1]
  · obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero hq
    obtain ⟨-, hle⟩ := M.curve_eq_of_rep hv hbd hp' hδ hc hη i hi
    have hpatch : ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
        M.cover.patch (M.cover.frameChange M.centre) a.1 i a.2) (η, q) :=
      (M.cover.continuousOn_patch (M.isFrame hbd hv) hp hp' i).continuousAt
        ((isOpen_univ.prod (M.cover.chart i).open_source).mem_nhds ⟨mem_univ _, hi⟩)
    refine ((M.continuousAt_point hi ((hle hψ).trans_le hδ.le_radius)).comp_of_eq
      (continuousAt_snd.prodMk hpatch) rfl).congr ?_
    filter_upwards [continuousAt_fst.eventually hsmall,
      continuousAt_snd.eventually_mem ((M.cover.chart i).open_source.mem_nhds hi)] with a ha has
    exact ((M.curve_eq_of_rep hv hbd hp' hδ hc'δ ha i has).1).symm

end CurveModel

end BorderedFloer.Strips

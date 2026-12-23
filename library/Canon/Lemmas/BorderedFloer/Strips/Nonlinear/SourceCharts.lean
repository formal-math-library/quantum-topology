/-
Finitely many charts of the source of a curve, with cut-off functions.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Fibres
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.SourceSmooth
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.BorderedFloer.Strips.Source.Data
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Covers of the source

The source of a simple curve is covered by finitely many charts over the strip.  At a puncture at
`∓∞` the chart is a half strip and its image lies in a compact part of a flat chart; at a puncture
at east infinity it lies near the puncture of the surface; every puncture is reached by one chart
only.  Cut-off functions summing to one are constant near the punctures.

## Main definitions

* `BorderedFloer.Strips.flatChartAt`: one oriented flat chart at each point.
* `BorderedFloer.Strips.SourceCover`: the covers.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_adaptedCover`: covers with one chart about each
  deformation disc, the projection being the coordinate in all others.
* `BorderedFloer.Strips.SourceCover.eventually_psi_eq_one`,
  `BorderedFloer.Strips.SourceCover.isCompact_image_tsupport`: the cut-offs in the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer StripCover DiscBranchedCover EuclideanHalfSpace FloerAnalysis.CPT

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

open scoped Classical in
variable (H) in
/-- An oriented flat chart at the point `a`; at the puncture the chart there. -/
def flatChartAt (a : H.Surface) : OpenPartialHomeomorph H.Surface ℂ :=
  if ha : a ≠ H.puncture then
    (exists_oriented_isFlatChart ha isOpen_univ (mem_univ a)).choose
  else H.endChart

/-- Off the puncture it is one. -/
theorem flatChartAt_spec {a : H.Surface} (ha : a ≠ H.puncture) :
    a ∈ (flatChartAt H a).source ∧ IsFlatChart H (flatChartAt H a) ∧
      ∀ q ∈ (flatChartAt H a).source,
        0 < planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (flatChartAt H a) q) := by
  rw [flatChartAt, dif_pos ha]
  obtain ⟨h1, -, h2, h3⟩ := (exists_oriented_isFlatChart ha isOpen_univ (mem_univ a)).choose_spec
  exact ⟨h1, h2, h3⟩

variable (H) in
/-- Finitely many charts over the strip of a curve with punctures `Pm`, `Pp` at the ends and `E`
at east infinity, whose images are small, with cut-off functions and plateaus. -/
structure SourceCover (u : X → H.Surface) (v : X → ℂ) (Pm Pp E : Set X) (r : ℝ) where
  /-- The number of charts. -/
  size : ℕ
  /-- The charts. -/
  chart : Fin size → StripChart v
  /-- The domains, the punctures at the ends included. -/
  nbhd : Fin size → Set X
  /-- They are open. -/
  isOpen_nbhd : ∀ i, IsOpen (nbhd i)
  /-- A chart lives on its domain, the punctures at the ends left out. -/
  source_eq : ∀ i, (chart i).source = nbhd i \ (Pm ∪ Pp)
  /-- They cover the source. -/
  covers : ⋃ i, nbhd i = univ
  /-- A puncture is reached by one chart only. -/
  puncture_unique : ∀ q ∈ Pm ∪ Pp ∪ E, ∀ i j, q ∈ nbhd i → q ∈ nbhd j → i = j
  /-- A chart reaches one puncture at most. -/
  puncture_single : ∀ i, ((Pm ∪ Pp ∪ E) ∩ nbhd i).Subsingleton
  /-- At the boundary the coordinate is the projection. -/
  coord_eq : ∀ i, (nbhd i ∩ (𝓡∂ 2).boundary X).Nonempty →
    EqOn (chart i).toFun v (chart i).source
  /-- At the lower end it runs over a half strip. -/
  region_bot : ∀ i, (nbhd i ∩ Pm).Nonempty → ∃ R, (chart i).region = {w | w.im < R}
  /-- So at the upper end. -/
  region_top : ∀ i, (nbhd i ∩ Pp).Nonempty → ∃ R, (chart i).region = {w | R < w.im}
  /-- Elsewhere it is bounded. -/
  region_bounded : ∀ i, Disjoint (nbhd i) (Pm ∪ Pp) → Bornology.IsBounded (chart i).region
  /-- The flat charts in which the images are read away from east infinity. -/
  flat : Fin size → OpenPartialHomeomorph H.Surface ℂ
  /-- Away from east infinity the images lie in compact parts of these, which are oriented. -/
  image : ∀ i, Disjoint (nbhd i) E →
    ∃ K, IsFlatChart H (flat i) ∧ IsCompact K ∧ K ⊆ (flat i).source ∧ MapsTo u (nbhd i) K ∧
      ∀ q ∈ (flat i).source, 0 < planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (flat i) q)
  /-- At east infinity they lie near the puncture. -/
  image_east : ∀ i, (nbhd i ∩ E).Nonempty →
    MapsTo u (nbhd i) (H.endChart.source ∩ {a | ‖H.endChart a‖ < r})
  /-- The cut-off functions. -/
  psi : SmoothPartitionOfUnity (Fin size) (𝓡∂ 2) X univ
  /-- They are carried by the domains. -/
  psi_subset : ∀ i, tsupport (psi i) ⊆ nbhd i
  /-- The plateaus. -/
  plateau : Fin size → C^∞⟮𝓡∂ 2, X; 𝓘(ℝ), ℝ⟯
  /-- They are one near the cut-off functions. -/
  plateau_one : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (psi i)), plateau i x = 1
  /-- And are carried by the domains. -/
  plateau_subset : ∀ i, tsupport (plateau i) ⊆ nbhd i
  /-- Their values are between zero and one. -/
  plateau_mem : ∀ i q, plateau i q ∈ Icc (0 : ℝ) 1

namespace SourceCover

variable {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}
  (C : SourceCover H u v Pm Pp E r)

/-- A cut-off function is one near a puncture reached by its chart. -/
theorem eventually_psi_eq_one {q : X} (hq : q ∈ Pm ∪ Pp ∪ E) {i : Fin C.size}
    (hi : q ∈ C.nbhd i) : ∀ᶠ p in 𝓝 q, C.psi i p = 1 := by
  have hO : (⋂ j ∈ ({i}ᶜ : Set (Fin C.size)), (tsupport (C.psi j))ᶜ) ∈ 𝓝 q :=
    (Filter.biInter_mem (toFinite _)).2 fun j hj => (isClosed_tsupport _).isOpen_compl.mem_nhds
      fun h => hj (C.puncture_unique q hq j i (C.psi_subset j h) hi)
  filter_upwards [hO] with p hp
  have hsum := C.psi.sum_eq_one (mem_univ p)
  rwa [finsum_eq_single _ i fun j hj => image_eq_zero_of_notMem_tsupport
    (mem_iInter₂.1 hp j hj)] at hsum

/-- Away from the punctures at the ends a plateau, and with it the cut-off function, is compactly
supported in the coordinate. -/
theorem isCompact_image_tsupport [CompactSpace X] {i : Fin C.size}
    (hi : Disjoint (C.nbhd i) (Pm ∪ Pp)) :
    IsCompact ((C.chart i).toFun '' tsupport (C.plateau i)) ∧
      (C.chart i).toFun '' tsupport (C.plateau i) ⊆ (C.chart i).target := by
  have hsub : tsupport (C.plateau i) ⊆ (C.chart i).source := fun p hp =>
    C.source_eq i ▸ ⟨C.plateau_subset i hp, disjoint_left.1 hi (C.plateau_subset i hp)⟩
  refine ⟨(isClosed_tsupport _).isCompact.image_of_continuousOn
    ((C.chart i).continuousOn_toFun.mono hsub), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (C.chart i).map_source' (hsub hp)

end SourceCover

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

variable {ι κ : Type*}

/-- About every point off the deformation discs there is a chart of one of the kinds of a cover, in
which the coordinate is the projection. -/
theorem IsSimpleCurve.exists_sourceChart (h : IsSimpleCurve H J x y ρs Pm Pp E u v) [Fintype κ]
    [Finite ι] (D : DeformationData v ι κ) {r : ℝ} (hr : 0 < r) {p : X}
    (hp : ∀ l, p ∉ D.core l) :
    ∃ (c : StripChart v) (N : Set X), IsOpen N ∧ p ∈ N ∧ c.source = N \ (Pm ∪ Pp) ∧
      (∀ q ∈ (Pm ∪ Pp ∪ E) ∩ N, q = p) ∧
      EqOn c.toFun v c.source ∧ (∀ l, Disjoint N (D.core l)) ∧
      (p ∈ Pm → ∃ R, c.region = {w | w.im < R}) ∧ (p ∈ Pp → ∃ R, c.region = {w | R < w.im}) ∧
      (p ∉ Pm ∪ Pp → Bornology.IsBounded c.region) ∧
      (p ∉ E → ∃ K, IsFlatChart H (flatChartAt H (u p)) ∧ IsCompact K ∧
        K ⊆ (flatChartAt H (u p)).source ∧ MapsTo u N K ∧ ∀ q ∈ (flatChartAt H (u p)).source,
          0 < planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (flatChartAt H (u p)) q)) ∧
      (p ∈ E → MapsTo u N (H.endChart.source ∩ {a | ‖H.endChart a‖ < r})) := by
  have := h.source.2
  have := h.source.1
  have : LocallyCompactSpace H.Surface := ChartedSpace.locallyCompactSpace ℂ H.Surface
  have hv := h.isStripMap
  -- the neighbourhood that the chart is to lie in
  obtain ⟨M, hM, hMp, hMD, hMimg, hMeast⟩ : ∃ M ∈ 𝓝 p, (∀ q ∈ (Pm ∪ Pp ∪ E) ∩ M, q = p) ∧
      (∀ l, Disjoint M (D.core l)) ∧
      (p ∉ E → ∃ K, IsFlatChart H (flatChartAt H (u p)) ∧ IsCompact K ∧
        K ⊆ (flatChartAt H (u p)).source ∧ MapsTo u M K ∧ ∀ q ∈ (flatChartAt H (u p)).source,
          0 < planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (flatChartAt H (u p)) q)) ∧
      (p ∈ E → MapsTo u M (H.endChart.source ∩ {a | ‖H.endChart a‖ < r})) := by
    have hsep : ((Pm ∪ Pp ∪ E) \ {p})ᶜ ∩ (⋃ l, D.core l)ᶜ ∈ 𝓝 p :=
      inter_mem ((h.punctures.1.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h' =>
        h'.2 rfl) (D.isClosed_iUnion_core.isOpen_compl.mem_nhds (by simp [hp]))
    have hsep₁ : ∀ q ∈ (Pm ∪ Pp ∪ E) ∩ ((Pm ∪ Pp ∪ E) \ {p})ᶜ, q = p := fun q hq =>
      by_contra fun hne => hq.2 ⟨hq.1, hne⟩
    have hsep₂ : ∀ {M' : Set X}, M' ⊆ (⋃ l, D.core l)ᶜ → ∀ l, Disjoint M' (D.core l) :=
      fun hM' l => disjoint_left.2 fun q hq hl => hM' hq (mem_iUnion.2 ⟨l, hl⟩)
    by_cases hE : p ∈ E
    · have hu : u p = H.puncture := (h.eq_puncture_iff p).2 hE
      have hW : IsOpen (H.endChart.source ∩ {a | ‖H.endChart a‖ < r}) :=
        (continuous_norm.comp_continuousOn H.endChart.continuousOn).isOpen_inter_preimage
          H.endChart.open_source isOpen_Iio
      refine ⟨_, inter_mem hsep (h.continuous.1.continuousAt.preimage_mem_nhds (hW.mem_nhds ?_)),
        fun q hq => hsep₁ q ⟨hq.1, hq.2.1.1⟩, hsep₂ fun q hq => hq.1.2, absurd hE,
        fun _ q hq => hq.2⟩
      rw [hu]
      exact ⟨H.endChart_spec.1,
        show ‖H.endChart H.puncture‖ < r by rw [H.endChart_spec.2.1, norm_zero]; exact hr⟩
    · obtain ⟨hb, hflat, hdet⟩ := flatChartAt_spec fun e => hE ((h.eq_puncture_iff p).1 e)
      obtain ⟨K, hKc, hK, hKb⟩ := exists_compact_subset (flatChartAt H (u p)).open_source hb
      exact ⟨_, inter_mem hsep (h.continuous.1.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 hK)), fun q hq => hsep₁ q ⟨hq.1, hq.2.1.1⟩,
        hsep₂ fun q hq => hq.1.2,
        fun _ => ⟨K, hflat, hKc, hKb, fun q hq => hq.2, hdet⟩, fun h' => absurd h' hE⟩
  -- the chart
  obtain ⟨c, N, hN, hpN, hcN, hNM, hcv, hbot, htop, hbdd⟩ : ∃ (c : StripChart v) (N : Set X),
      IsOpen N ∧ p ∈ N ∧ c.source = N \ (Pm ∪ Pp) ∧ N ⊆ M ∧ EqOn c.toFun v c.source ∧
      (p ∈ Pm → ∃ R, c.region = {w | w.im < R}) ∧ (p ∈ Pp → ∃ R, c.region = {w | R < w.im}) ∧
      (p ∉ Pm ∪ Pp → Bornology.IsBounded c.region) := by
    by_cases hends : p ∈ Pm ∪ Pp
    · have key : ∀ c : StripChart v, c.source ⊆ M \ {p} → Disjoint c.source (Pm ∪ Pp) →
          c.source = insert p c.source \ (Pm ∪ Pp) ∧ insert p c.source ⊆ M := fun c hs hd =>
        ⟨by rw [insert_sdiff_of_mem _ hends, hd.sdiff_eq_left],
          insert_subset (mem_of_mem_nhds hM) fun q hq => (hs hq).1⟩
      rcases hends with hm | hp
      · obtain ⟨c, R, ho, hs, hd, he, hR⟩ := hv.exists_chart_bot hm hM
        exact ⟨c, _, ho, mem_insert _ _, (key c hs hd).1, (key c hs hd).2, he,
          fun _ => ⟨R, hR⟩, fun h' => absurd h' (disjoint_left.1 h.punctures.2.2.1 hm),
          fun h' => absurd (Or.inl hm) h'⟩
      · obtain ⟨c, R, ho, hs, hd, he, hR⟩ := hv.exists_chart_top hp hM
        exact ⟨c, _, ho, mem_insert _ _, (key c hs hd).1, (key c hs hd).2, he,
          fun h' => absurd h' (disjoint_right.1 h.punctures.2.2.1 hp), fun _ => ⟨R, hR⟩,
          fun h' => absurd (Or.inr hp) h'⟩
    · obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝 p, InjOn v U := by
        by_cases hb : p ∈ (𝓡∂ 2).boundary X
        · exact hv.exists_injOn_nhds_boundary hb hends
        · set e := chartAt (EuclideanHalfSpace 2) p
          have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
          have hpe : p ∈ e.source := mem_chart_source _ _
          have hi : 0 < (coord e p).im := (coord_im_nonneg e p).lt_of_ne fun h' =>
            hb ((coord_im_eq_zero_iff he hpe).1 h'.symm)
          obtain ⟨U, hU, hinj⟩ := hv.exists_injOn_nhds_of_deriv_ne_zero he hi
            (coord_mem_half e hpe).2 fun h0 => by
              obtain ⟨l, hl, hl0⟩ := D.critical e he _ hi (coord_mem_half e hpe).2 h0
              rw [param_coord e hpe] at hl hl0
              exact hp l ⟨0, Metric.mem_closedBall_self (D.cut l).rOut_pos.le,
                hl0 ▸ (D.disc l).left_inv hl⟩
          exact ⟨U, by rwa [param_coord e hpe] at hU, hinj⟩
      obtain ⟨c, hpc, hs, hd, he, hR⟩ := hv.exists_chart_of_injOn hends hU hinj hM
      exact ⟨c, c.source, c.open_source, hpc, hd.sdiff_eq_left.symm, hs, he,
        fun h' => absurd (Or.inl h') hends, fun h' => absurd (Or.inr h') hends, fun _ => hR⟩
  refine ⟨c, N, hN, hpN, hcN, fun q hq => hMp q ⟨hq.1, hNM hq.2⟩, hcv,
    fun l => (hMD l).mono_left hNM, hbot, htop, hbdd,
    fun hE => ?_, fun hE => (hMeast hE).mono_left hNM⟩
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := hMimg hE
  exact ⟨K, h1, h2, h3, h4.mono_left hNM, h5⟩

/-- **Covers adapted to deformation discs exist.**  About each core there is one chart, the
coordinate of its disc scaled, and the others avoid the cores and are the projection. -/
theorem IsSimpleCurve.exists_adaptedCover (h : IsSimpleCurve H J x y ρs Pm Pp E u v) [Fintype κ]
    [Finite ι] (D : DeformationData v ι κ) {r : ℝ} (hr : 0 < r)
    (hD : ∀ l, ∃ b, IsFlatChart H b ∧ u '' D.core l ⊆ b.source ∧
      ∀ q ∈ b.source, 0 < planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b q)) :
    ∃ (C : SourceCover H u v Pm Pp E r) (f : ι → Fin C.size), Function.Injective f ∧
      (∀ l, D.core l ⊆ (C.chart (f l)).source ∧ C.nbhd (f l) ⊆ (D.disc l).source ∧
        ∃ s : ℝ, 0 < s ∧ EqOn (C.chart (f l)).toFun (fun p => 1 / 2 + D.disc l p / (4 * s))
          (C.chart (f l)).source) ∧
      (∀ i ∉ range f, EqOn (C.chart i).toFun v (C.chart i).source ∧
        ∀ l, Disjoint (C.nbhd i) (D.core l)) ∧
      ∀ i, ∀ q ∈ (Pm ∪ Pp) ∩ C.nbhd i, C.flat i = flatChartAt H (u q) := by
  classical
  have := h.source.1
  have := h.source.2
  have : LocallyCompactSpace H.Surface := ChartedSpace.locallyCompactSpace ℂ H.Surface
  cases nonempty_fintype ι
  -- the charts on the discs
  have hdisc : ∀ l, ∃ (c : StripChart v) (s : ℝ), 0 < s ∧ c.source ⊆ (D.disc l).source ∧
      D.core l ⊆ c.source ∧ Bornology.IsBounded c.region ∧
      EqOn c.toFun (fun p => 1 / 2 + D.disc l p / (4 * s)) c.source ∧
      ∃ b K, IsFlatChart H b ∧ IsCompact K ∧ K ⊆ b.source ∧ MapsTo u c.source K ∧
        ∀ q ∈ b.source, 0 < planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b q) := by
    intro l
    obtain ⟨b, hb, hsub, hdet⟩ := hD l
    obtain ⟨K, hK, hsubK, hKb⟩ := exists_compact_between
      ((D.isCompact_core l).image h.continuous.1) b.open_source hsub
    set O := (D.disc l).target ∩ (D.disc l).symm ⁻¹' (u ⁻¹' interior K)
    obtain ⟨δ, hδ, hδO⟩ :=
      (isCompact_closedBall (0 : ℂ) (D.cut l).rOut).exists_thickening_subset_open
      ((D.disc l).isOpen_inter_preimage_symm (isOpen_interior.preimage h.continuous.1))
      fun z hz => show z ∈ O from
        ⟨D.closedBall_subset l hz, hsubK (mem_image_of_mem u (mem_image_of_mem _ hz))⟩
    rw [thickening_closedBall hδ (D.cut l).rOut_pos.le] at hδO
    have hs : 0 < δ + (D.cut l).rOut := add_pos hδ (D.cut l).rOut_pos
    obtain ⟨c, hcs, hcr, hcf⟩ := IsStripMap.exists_chart_disc v (D.disc l)
      (fun p hp => D.inside l p hp) (fun e he z hz hzt hp => (D.holomorphic l e he z hz hzt hp).1)
      hs fun z hz => (hδO hz).1
    refine ⟨c, _, hs, fun p hp => (hcs.subset hp).1, ?_, hcr ▸ Metric.isBounded_ball, hcf,
      b, K, hb, hK, hKb, fun p hp => ?_, hdet⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine hcs.symm.subset ⟨(D.disc l).map_target (D.closedBall_subset l hz), ?_⟩
      rw [mem_preimage, (D.disc l).right_inv (D.closedBall_subset l hz)]
      exact Metric.closedBall_subset_ball (lt_add_of_pos_left _ hδ) hz
    · obtain ⟨hp1, hp2⟩ := hcs.subset hp
      have := interior_subset (hδO hp2).2
      rwa [(D.disc l).left_inv hp1] at this
  choose cD sD hsD hcD hcore hbD hfD bD himgD using hdisc
  have hnp : ∀ {l q}, q ∈ (cD l).source → q ∉ Pm ∪ Pp ∪ E := fun {l q} hq hq' =>
    D.inside l q (hcD l hq) (h.punctures.2.1 hq')
  have hcore' : ∀ {p}, p ∈ Pm ∪ Pp ∪ E → ∀ l, p ∉ D.core l := fun {p} hp l hl =>
    hnp (hcore l hl) hp
  -- the other charts, finitely many of which cover with these
  choose c N hN hpN hcN hsep hcv hND hbot htop hbdd himg heast using
    fun p : {p // ∀ l, p ∉ D.core l} => h.exists_sourceChart D hr p.2
  obtain ⟨t, ht⟩ := (isClosed_compl_iff.2
    (isOpen_iUnion fun l => (cD l).open_source)).isCompact.elim_finite_subcover N hN
      fun p hp => mem_iUnion.2
        ⟨⟨p, fun l hl => hp (mem_iUnion.2 ⟨l, hcore l hl⟩)⟩, hpN _⟩
  set ε := (Fintype.equivFin ({p // p ∈ t} ⊕ ι)).symm
  set ch : {p // p ∈ t} ⊕ ι → StripChart v := Sum.elim (fun p => c p.1) cD
  set nb : {p // p ∈ t} ⊕ ι → Set X := Sum.elim (fun p => N p.1) fun l => (cD l).source
  have hno : ∀ j, IsOpen (nb j) := fun j => j.casesOn (fun p => hN p.1) fun l => (cD l).open_source
  have hcov : ⋃ i, nb (ε i) = univ := eq_univ_of_forall fun p => by
    by_cases hp : p ∈ ⋃ l, (cD l).source
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨ε.symm (.inr l), by simpa [nb] using hl⟩
    · obtain ⟨a, hat, ha⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion.2 ⟨ε.symm (.inl ⟨a, hat⟩), by simpa [nb] using ha⟩
  have hpt : ∀ j {q}, q ∈ Pm ∪ Pp ∪ E → q ∈ nb j → ∃ p, j = .inl p ∧ q = p.1.1 := by
    rintro (p | l) q hq hqj
    · exact ⟨p, rfl, hsep p.1 q ⟨hq, hqj⟩⟩
    · exact absurd hq (hnp hqj)
  have hpunct : ∀ j {S : Set X}, S ⊆ Pm ∪ Pp ∪ E → (nb j ∩ S).Nonempty →
      ∃ p, j = .inl p ∧ p.1.1 ∈ S := fun j S hS ⟨q, hq, hqS⟩ => by
    obtain ⟨p, rfl, rfl⟩ := hpt j (hS hqS) hq
    exact ⟨p, rfl, hqS⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡∂ 2) isClosed_univ
    (fun i => nb (ε i)) (fun i => hno _) hcov.symm.subset
  have hplat : ∀ i, ∃ f : C^∞⟮𝓡∂ 2, X; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), f x = 1) ∧ tsupport f ⊆ nb (ε i) ∧
        ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun i => by
    obtain ⟨U, hUo, hψU, hUN⟩ := normal_exists_closure_subset (isClosed_tsupport (ψ i))
      (hno (ε i)) (hψ i)
    obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡∂ 2)
      (n := (⊤ : ℕ∞)) (isClosed_tsupport (ψ i)) (t := U)
      (hψU.trans (hUo.subset_interior_iff.2 subset_rfl))
    have hfU : Function.support f ⊆ U := fun a ha => by_contra fun hU => ha (hf0 a hU)
    exact ⟨f, hf1, (closure_mono hfU).trans hUN, hf01⟩
  choose f hf1 hf2 hf3 using hplat
  refine ⟨⟨Fintype.card ({p // p ∈ t} ⊕ ι), fun i => ch (ε i), fun i => nb (ε i), fun i => hno _,
    fun i => ?_, hcov, fun q hq i j hi hj => ?_, fun i a ha b hb => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i => Sum.elim (fun p => flatChartAt H (u p.1.1)) bD (ε i), fun i hi => ?_, fun i hi => ?_,
    ψ, hψ, f, hf1, hf2, hf3⟩, fun l => ε.symm (.inr l),
    fun l l' hll => Sum.inr_injective (ε.symm.injective hll), fun l => ?_, fun i hi => ?_,
    fun i q hq => ?_⟩
  · rcases ε i with p | l
    · exact hcN p.1
    · exact ((disjoint_left.2 fun q hq h' => hnp hq (Or.inl h')).sdiff_eq_left).symm
  · obtain ⟨p, hpi, hqp⟩ := hpt (ε i) hq hi
    obtain ⟨p', hpj, hqp'⟩ := hpt (ε j) hq hj
    refine ε.injective ?_
    rw [hpi, hpj, Subtype.ext (Subtype.ext (hqp.symm.trans hqp'))]
  · obtain ⟨p, hpi, hap⟩ := hpt (ε i) ha.1 ha.2
    obtain ⟨p', hpi', hbp⟩ := hpt (ε i) hb.1 hb.2
    rw [hap, hbp, Sum.inl_injective (hpi.symm.trans hpi')]
  · obtain ⟨q, hq, hqb⟩ := hi
    rcases hj : ε i with p | l
    · simpa [ch, hj] using hcv p.1
    · rw [hj] at hq
      exact absurd hqb (D.inside l q (hcD l hq))
  · obtain ⟨p, hpi, hpS⟩ := hpunct (ε i) (fun a ha => .inl (.inl ha)) hi
    simpa [ch, hpi] using hbot p.1 hpS
  · obtain ⟨p, hpi, hpS⟩ := hpunct (ε i) (fun a ha => .inl (.inr ha)) hi
    simpa [ch, hpi] using htop p.1 hpS
  · rcases hj : ε i with p | l
    · rw [hj] at hi
      exact hbdd p.1 fun h' => disjoint_left.1 hi (hpN p.1) h'
    · exact hbD l
  · rcases hj : ε i with p | l
    · rw [hj] at hi
      exact himg p.1 fun h' => disjoint_left.1 hi (hpN p.1) h'
    · exact himgD l
  · obtain ⟨p, hpi, hpS⟩ := hpunct (ε i) subset_union_right hi
    simpa [nb, hpi] using heast p.1 hpS
  · simp only [ch, nb, Equiv.apply_symm_apply, Sum.elim_inr]
    exact ⟨hcore l, hcD l, sD l, hsD l, hfD l⟩
  · rcases hj : ε i with p | l
    · simp only [ch, nb, hj, Sum.elim_inl]
      exact ⟨hcv p.1, hND p.1⟩
    · exact absurd ⟨l, (ε.symm_apply_eq).2 hj.symm⟩ hi
  · obtain ⟨p, hpi, hqp⟩ := hpt (ε i) (.inl hq.1) hq.2
    simp only [hpi, Sum.elim_inl, hqp]

end BorderedFloer.Strips

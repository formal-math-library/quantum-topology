/-
Stabilisations of bordered diagrams in the region of the basepoint.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Fill
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Stabilisations in the region of the basepoint

A stabilised diagram is the connected sum of a diagram at a point of the region of the basepoint,
off the chart at the puncture, with a torus that carries one new α-circle and one new β-circle
meeting once.  As for pointed diagrams it is given by a diffeomorphism of the surface less the
point onto the new surface less the two new circles.  The regions correspond, the region of the
basepoint losing the point, and the generators gain the new crossing.

## Main definitions

* `BorderedFloer.BaseStabilisation`: the stabilisations.
* `BorderedFloer.BaseStabilisation.generatorEquiv`: the generators correspond.

## Main results

* `BorderedFloer.BaseStabilisation.component_eq`: the regions correspond.
* `BorderedFloer.BaseStabilisation.baseRegion_eq`: so do those of the basepoint.
* `BorderedFloer.BaseStabilisation.occupied_generatorEquiv`: the occupied arcs are the same.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A stabilisation in the region of the basepoint, with the identification of the complements of
the point and of the two new circles.  The circle numbered `none` is the new one. -/
structure BaseStabilisation (H H' : AnalyticBorderedDiagram Z) where
  /-- The point at which the torus is summed. -/
  point : H.Surface
  /-- It lies in the region of the basepoint. -/
  point_mem : point ∈ H.baseRegion
  /-- It lies off the chart at the puncture. -/
  point_notMem : point ∉ H.endChart.source
  /-- The identification of the complements. -/
  map : OpenPartialHomeomorph H.Surface H'.Surface
  /-- The numbers of the α-circles, `none` for the new one. -/
  alphaEquiv : Option (Fin H.alphaCount) ≃ Fin H'.alphaCount
  /-- The numbers of the β-circles, `none` for the new one. -/
  betaEquiv : Option (Fin H.genus) ≃ Fin H'.genus
  /-- The crossing of the new circles. -/
  crossing : H'.Surface
  /-- The new circles meet there only. -/
  crossing_eq :
    range (H'.alpha (alphaEquiv none)) ∩ range (H'.beta (betaEquiv none)) = {crossing}
  /-- The identification is defined off the point. -/
  source_eq : map.source = {point}ᶜ
  /-- Its values are the points off the new circles. -/
  target_eq : map.target = (range (H'.alpha (alphaEquiv none)) ∪ range (H'.beta (betaEquiv none)))ᶜ
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ map map.source
  /-- So is its inverse. -/
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ map.symm map.target
  /-- It preserves orientation. -/
  positive : ∀ a ∈ map.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) map a : ℂ →L[ℝ] ℂ).det
  /-- The ends have the same directions. -/
  angle_eq : H'.angle = H.angle
  /-- It carries the chart at the puncture to that of the stabilised diagram. -/
  chart_image : map '' H.endChart.source = H'.endChart.source
  /-- In these charts it is the identity. -/
  chart_eq : ∀ a ∈ H.endChart.source, H'.endChart (map a) = H.endChart a
  /-- The old α-circles correspond. -/
  alpha_image : ∀ i, map '' range (H.alpha i) = range (H'.alpha (alphaEquiv (some i)))
  /-- The old β-circles correspond. -/
  beta_image : ∀ j, map '' range (H.beta j) = range (H'.beta (betaEquiv (some j)))
  /-- The arcs correspond with their numbers. -/
  arc_image : ∀ i, map '' range (H.arc i) = range (H'.arc i)

namespace BaseStabilisation

variable {H H' : AnalyticBorderedDiagram Z} (e : BaseStabilisation H H')

/-- The new circles. -/
def newCurves : Set H'.Surface :=
  range (H'.alpha (e.alphaEquiv none)) ∪ range (H'.beta (e.betaEquiv none))

include e in
/-- The genus grows by one. -/
theorem genus_eq : H'.genus = H.genus + 1 := by
  simpa using (Fintype.card_congr e.betaEquiv).symm

/-- The new circles form a closed set. -/
theorem isClosed_newCurves : IsClosed e.newCurves :=
  ((isCompact_range (H'.circle_spec.2.1 _).1.isEmbedding.continuous).isClosed).union
    (isCompact_range (H'.circle_spec.1 _).1.isEmbedding.continuous).isClosed

/-- The crossing is on both new circles. -/
theorem crossing_mem :
    e.crossing ∈ range (H'.alpha (e.alphaEquiv none)) ∧
      e.crossing ∈ range (H'.beta (e.betaEquiv none)) :=
  e.crossing_eq.symm.subset rfl

/-- The crossing is on the new circles. -/
theorem crossing_mem_newCurves : e.crossing ∈ e.newCurves :=
  Or.inl e.crossing_mem.1

/-- The identification misses the new circles. -/
theorem map_notMem_newCurves {a : H.Surface} (ha : a ∈ e.map.source) :
    e.map a ∉ e.newCurves := by
  have h := e.map.map_source ha
  rwa [e.target_eq] at h

/-- The crossing is no value of the identification. -/
theorem map_ne_crossing {a : H.Surface} (ha : a ∈ e.map.source) : e.map a ≠ e.crossing := fun h =>
  e.map_notMem_newCurves ha (h ▸ e.crossing_mem_newCurves)

/-- The points off the new circles are the values of the identification. -/
theorem mem_target {b : H'.Surface} (hb : b ∉ e.newCurves) : b ∈ e.map.target := by
  rwa [e.target_eq]

/-- The curves avoid the region of the basepoint. -/
theorem notMem_baseRegion (H : AnalyticBorderedDiagram Z) {a : H.Surface}
    (ha : a ∈ H.alphaSet ∪ H.betaSet) : a ∉ H.baseRegion := fun h => by
  obtain ⟨b, -, hb⟩ := mem_iUnion₂.1 h
  exact connectedComponentIn_subset _ _ hb ha

/-- The region of the basepoint and the point do not meet the rest of the surface. -/
theorem mem_source {a : H.Surface} (ha : a ∉ H.baseRegion) : a ∈ e.map.source := by
  rw [e.source_eq]
  exact fun h => ha ((mem_singleton_iff.1 h).symm ▸ e.point_mem)

/-- A point of a curve is off the point of the sum. -/
theorem mem_source_of_mem {a : H.Surface} (ha : a ∈ H.alphaSet ∪ H.betaSet) :
    a ∈ e.map.source :=
  e.mem_source (notMem_baseRegion H ha)

/-- The chart at the puncture is off the point of the sum. -/
theorem source_endChart : H.endChart.source ⊆ e.map.source := fun a ha => by
  rw [e.source_eq]
  exact fun h => e.point_notMem (mem_singleton_iff.1 h ▸ ha)

/-- The puncture is carried to the puncture. -/
theorem map_puncture : e.map H.puncture = H'.puncture := by
  obtain ⟨hp, h0, -⟩ := H.endChart_spec
  obtain ⟨hp', h0', -⟩ := H'.endChart_spec
  exact H'.endChart.injOn (e.chart_image ▸ mem_image_of_mem e.map hp) hp'
    ((e.chart_eq _ hp).trans (h0.trans h0'.symm))

/-- The inverses of the charts commute with the identification. -/
theorem map_endChart_symm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    e.map (H.endChart.symm z) = H'.endChart.symm z := by
  have ht : z ∈ H.endChart.target := H.endChart_spec.2.2.1 ▸ hz
  have ht' : z ∈ H'.endChart.target := H'.endChart_spec.2.2.1 ▸ hz
  have hs := H.endChart.map_target ht
  refine H'.endChart.injOn (e.chart_image ▸ mem_image_of_mem e.map hs)
    (H'.endChart.map_target ht') ?_
  rw [e.chart_eq _ hs, H.endChart.right_inv ht, H'.endChart.right_inv ht']

/-- **The α-curves.** -/
theorem alphaSet_eq :
    H'.alphaSet = e.map '' H.alphaSet ∪ range (H'.alpha (e.alphaEquiv none)) := by
  simp only [AnalyticBorderedDiagram.alphaSet, image_union, image_iUnion, image_singleton,
    e.map_puncture, e.alpha_image, e.arc_image]
  rw [← e.alphaEquiv.surjective.iUnion_comp fun i => range (H'.alpha i), iUnion_option]
  ac_rfl

/-- **The β-circles.** -/
theorem betaSet_eq : H'.betaSet = e.map '' H.betaSet ∪ range (H'.beta (e.betaEquiv none)) := by
  simp only [AnalyticBorderedDiagram.betaSet, image_iUnion, e.beta_image]
  rw [← e.betaEquiv.surjective.iUnion_comp fun i => range (H'.beta i), iUnion_option, union_comm]

/-- All curves. -/
theorem curves_eq :
    H'.alphaSet ∪ H'.betaSet = e.map '' (H.alphaSet ∪ H.betaSet) ∪ e.newCurves := by
  rw [e.alphaSet_eq, e.betaSet_eq, image_union, newCurves]
  ac_rfl

/-- A point is carried into the image of a set exactly if it is in the set. -/
theorem map_mem_image_iff {s : Set H.Surface} (hs : s ⊆ e.map.source) {a : H.Surface}
    (ha : a ∈ e.map.source) : e.map a ∈ e.map '' s ↔ a ∈ s :=
  e.map.injOn.mem_image_iff hs ha

/-- A point is carried into the α-curves exactly if it is on them. -/
theorem map_mem_alphaSet_iff {a : H.Surface} (ha : a ∈ e.map.source) :
    e.map a ∈ H'.alphaSet ↔ a ∈ H.alphaSet := by
  rw [e.alphaSet_eq, mem_union,
    e.map_mem_image_iff (fun b hb => e.mem_source_of_mem (Or.inl hb)) ha,
    or_iff_left fun h => e.map_notMem_newCurves ha (Or.inl h)]

/-- A point is carried into the β-circles exactly if it is on them. -/
theorem map_mem_betaSet_iff {a : H.Surface} (ha : a ∈ e.map.source) :
    e.map a ∈ H'.betaSet ↔ a ∈ H.betaSet := by
  rw [e.betaSet_eq, mem_union,
    e.map_mem_image_iff (fun b hb => e.mem_source_of_mem (Or.inr hb)) ha,
    or_iff_left fun h => e.map_notMem_newCurves ha (Or.inr h)]

/-- **The points off the curves.** -/
theorem compl_curves_eq :
    (H'.alphaSet ∪ H'.betaSet)ᶜ = e.map '' ((H.alphaSet ∪ H.betaSet)ᶜ ∩ e.map.source) := by
  ext b
  constructor
  · intro hb
    have hbt := e.mem_target fun h => hb (e.curves_eq.symm.subset (Or.inr h))
    refine ⟨e.map.symm b, ⟨fun h => hb ?_, e.map.map_target hbt⟩, e.map.right_inv hbt⟩
    rw [← e.map.right_inv hbt]
    exact e.curves_eq.symm.subset (Or.inl (mem_image_of_mem _ h))
  · rintro ⟨a, ⟨ha, has⟩, rfl⟩ h
    exact ha (h.imp (e.map_mem_alphaSet_iff has).1 (e.map_mem_betaSet_iff has).1)

/-- A region is open. -/
theorem isOpen_component (a : H.Surface) :
    IsOpen (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ H.Surface
  exact ((DomainFiniteness.isClosed_alphaSet H).union
    (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.connectedComponentIn

/-- **The regions correspond.** -/
theorem component_eq {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) (has : a ∈ e.map.source) :
    connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ (e.map a) =
      e.map '' (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a ∩ e.map.source) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a
  have hRs : IsPreconnected (R ∩ e.map.source) := by
    rw [e.source_eq, ← sdiff_eq]
    exact SurfaceHomogeneous.isPreconnected_diff_singleton (isOpen_component a)
      isPreconnected_connectedComponentIn _
  refine Subset.antisymm (fun b hb => ?_) ?_
  · set R' := connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ (e.map a)
    have hR' : R' ⊆ e.map '' ((H.alphaSet ∪ H.betaSet)ᶜ ∩ e.map.source) :=
      (connectedComponentIn_subset _ _).trans e.compl_curves_eq.subset
    have hR't : R' ⊆ e.map.target := hR'.trans (by
      rintro _ ⟨c, hc, rfl⟩
      exact e.map.map_source hc.2)
    have hmem : a ∈ e.map.symm '' R' := ⟨e.map a, mem_connectedComponentIn
      (e.compl_curves_eq.symm.subset (mem_image_of_mem _ ⟨ha, has⟩)), e.map.left_inv has⟩
    have hsub : e.map.symm '' R' ⊆ R := by
      refine (isPreconnected_connectedComponentIn.image _
        (e.map.continuousOn_symm.mono hR't)).subset_connectedComponentIn hmem ?_
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hR' hc
      rw [e.map.left_inv hd.2]
      exact hd.1
    exact ⟨e.map.symm b, ⟨hsub (mem_image_of_mem _ hb), e.map.map_target (hR't hb)⟩,
      e.map.right_inv (hR't hb)⟩
  · refine (hRs.image _ (e.map.continuousOn.mono inter_subset_right)).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨mem_connectedComponentIn ha, has⟩) ?_
    rw [e.compl_curves_eq]
    exact image_mono (inter_subset_inter_left _ (connectedComponentIn_subset _ _))

/-- The rays of the basepoint correspond. -/
theorem image_baseRay : e.map '' H.baseRay = H'.baseRay := by
  rw [AnalyticBorderedDiagram.baseRay, image_image]
  exact image_congr fun r hr => e.map_endChart_symm (by simp [abs_of_pos hr.1, hr.2])

/-- **The regions of the basepoint correspond.** -/
theorem baseRegion_eq : H'.baseRegion = e.map '' (H.baseRegion ∩ e.map.source) := by
  have hray : ∀ a ∈ H.baseRay, a ∉ H.alphaSet ∪ H.betaSet ∧ a ∈ e.map.source := fun a ha => by
    obtain ⟨hs, hα⟩ := DomainFiniteness.baseRay_subset H ha
    refine ⟨?_, e.source_endChart hs⟩
    rintro (h | h)
    · exact hα h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj hs
  simp only [AnalyticBorderedDiagram.baseRegion, iUnion₂_inter, image_iUnion₂]
  rw [← e.image_baseRay, biUnion_image]
  exact iUnion₂_congr fun a ha => e.component_eq (hray a ha).1 (hray a ha).2

/-- A point is carried into the region of the basepoint exactly if it lies in that region. -/
theorem map_mem_baseRegion_iff {a : H.Surface} (ha : a ∈ e.map.source) :
    e.map a ∈ H'.baseRegion ↔ a ∈ H.baseRegion := by
  rw [e.baseRegion_eq, e.map_mem_image_iff inter_subset_right ha, mem_inter_iff,
    and_iff_left ha]

/-- **The points off the region of the basepoint** are those of the old ones and the new circles. -/
theorem notMem_baseRegion_iff {b : H'.Surface} :
    b ∉ H'.baseRegion ↔ b ∈ e.map '' H.baseRegionᶜ ∨ b ∈ e.newCurves := by
  constructor
  · intro hb
    by_cases hn : b ∈ e.newCurves
    · exact Or.inr hn
    have hbt := e.mem_target hn
    refine Or.inl ⟨e.map.symm b, fun h => hb ?_, e.map.right_inv hbt⟩
    rw [← e.map.right_inv hbt]
    exact (e.map_mem_baseRegion_iff (e.map.map_target hbt)).2 h
  · rintro (⟨a, ha, rfl⟩ | hn)
    · exact fun h => ha ((e.map_mem_baseRegion_iff (e.mem_source ha)).1 h)
    · exact notMem_baseRegion H' (e.curves_eq.symm.subset (Or.inr hn))

/-- The part off the region of the basepoint is compact. -/
theorem isCompact_compl_baseRegion (H : AnalyticBorderedDiagram Z) :
    IsCompact H.baseRegionᶜ :=
  (Strips.isOpen_baseRegion H).isClosed_compl.isCompact

/-- The image of the part off the region of the basepoint is closed. -/
theorem isClosed_image_compl : IsClosed (e.map '' H.baseRegionᶜ) := by
  have : T2Space H'.Surface := RiemannSurface.toT2Space
  exact ((isCompact_compl_baseRegion H).image_of_continuousOn
    (e.map.continuousOn.mono fun a ha => e.mem_source ha)).isClosed

/-- The image of the part off the region of the basepoint misses the new circles. -/
theorem disjoint_image_newCurves : Disjoint (e.map '' H.baseRegionᶜ) e.newCurves := by
  rw [disjoint_left]
  rintro _ ⟨a, ha, rfl⟩
  exact e.map_notMem_newCurves (e.mem_source ha)

/-- A point of a generator is on the curves. -/
theorem generator_mem (x : H.Generator) {a : H.Surface} (ha : a ∈ x.1) :
    a ∈ H.alphaSet ∪ H.betaSet :=
  Or.inl (x.2.1 ha).1.1

/-- Each new circle carries the new crossing only of the points of a generator. -/
theorem eq_crossing_of_mem {y : H'.Generator} {b : H'.Surface} (hb : b ∈ y.1)
    (hn : b ∈ e.newCurves) : b = e.crossing := by
  have hold : ∀ s ⊆ H.alphaSet ∪ H.betaSet, b ∉ e.map '' s := by
    rintro s hs ⟨a, ha, rfl⟩
    exact e.map_notMem_newCurves (e.mem_source_of_mem (hs ha)) hn
  refine mem_singleton_iff.1 (e.crossing_eq.subset ⟨?_, ?_⟩)
  · have h := (y.2.1 hb).1.1
    rw [e.alphaSet_eq] at h
    exact h.resolve_left (hold _ subset_union_left)
  · have h := (y.2.1 hb).2
    rw [e.betaSet_eq] at h
    exact h.resolve_left (hold _ subset_union_right)

/-- Every generator has the new crossing. -/
theorem crossing_mem_generator (y : H'.Generator) : e.crossing ∈ y.1 := by
  obtain ⟨b, ⟨hb, hbn⟩, -⟩ := y.2.2.2.1 (e.alphaEquiv none)
  exact e.eq_crossing_of_mem hb (Or.inl hbn) ▸ hb

/-- The other points of a generator are values of the identification. -/
theorem mem_target_of_mem_generator {y : H'.Generator} {b : H'.Surface} (hb : b ∈ y.1)
    (hne : b ≠ e.crossing) : b ∈ e.map.target :=
  e.mem_target fun h => hne (e.eq_crossing_of_mem hb h)

/-- The image of a generator with the new crossing is a generator. -/
theorem isGenerator_image {x : Set H.Surface} (hx : H.IsGenerator x) :
    H'.IsGenerator (insert e.crossing (e.map '' x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hxs : x ⊆ e.map.source := fun a ha => e.mem_source_of_mem (Or.inl (h1 ha).1.1)
  have old : ∀ s : Set H.Surface, s ⊆ e.map.source → (∃! a, a ∈ x ∧ a ∈ s) →
      ∃! b, b ∈ insert e.crossing (e.map '' x) ∧ b ∈ e.map '' s := by
    rintro s hs ⟨a, ⟨ha, has⟩, hu⟩
    refine ⟨e.map a, ⟨Or.inr (mem_image_of_mem _ ha), mem_image_of_mem _ has⟩, ?_⟩
    rintro _ ⟨hbx, c, hc, rfl⟩
    exact congrArg e.map (hu c ⟨(e.map_mem_image_iff hxs (hs hc)).1
      (hbx.resolve_left (e.map_ne_crossing (hs hc))), hc⟩)
  have new : ∀ t : Set H'.Surface, t ⊆ e.newCurves → e.crossing ∈ t →
      ∃! b, b ∈ insert e.crossing (e.map '' x) ∧ b ∈ t := by
    refine fun t ht hct => ⟨e.crossing, ⟨Or.inl rfl, hct⟩, ?_⟩
    rintro b ⟨hb | ⟨a, ha, rfl⟩, hbt⟩
    · exact hb
    · exact absurd (ht hbt) (e.map_notMem_newCurves (hxs ha))
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · have hc : e.crossing ≠ H'.puncture := fun h => e.map_notMem_newCurves
      (e.source_endChart H.endChart_spec.1) (e.map_puncture ▸ h ▸ e.crossing_mem_newCurves)
    rintro b (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨⟨Or.inl (Or.inr (mem_iUnion.2 ⟨_, e.crossing_mem.1⟩)), hc⟩,
        mem_iUnion.2 ⟨_, e.crossing_mem.2⟩⟩
    · exact ⟨⟨(e.map_mem_alphaSet_iff (hxs ha)).2 (h1 ha).1.1, fun h => (h1 ha).1.2
        (e.map.injOn (hxs ha) (e.source_endChart H.endChart_spec.1)
          (h.trans e.map_puncture.symm))⟩,
        (e.map_mem_betaSet_iff (hxs ha)).2 (h1 ha).2⟩
  · obtain ⟨_ | j, rfl⟩ := e.betaEquiv.surjective j
    · exact new _ subset_union_right e.crossing_mem.2
    · rw [← e.beta_image]
      exact old _ (fun a ha => e.mem_source_of_mem (Or.inr (mem_iUnion.2 ⟨j, ha⟩))) (h2 j)
  · obtain ⟨_ | i, rfl⟩ := e.alphaEquiv.surjective i
    · exact new _ subset_union_left e.crossing_mem.1
    · rw [← e.alpha_image]
      exact old _
        (fun a ha => e.mem_source_of_mem (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩))))) (h3 i)
  · have hs : range (H.arc i) ⊆ e.map.source := fun a ha =>
      e.mem_source_of_mem (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩)))
    refine Set.Subsingleton.anti ((h4 i).image e.map) ?_
    rw [← e.arc_image]
    rintro _ ⟨hb, a, ha, rfl⟩
    exact ⟨a, ⟨(e.map_mem_image_iff hxs (hs ha)).1
      (hb.resolve_left (e.map_ne_crossing (hs ha))), ha⟩, rfl⟩

/-- What a generator leaves on the old surface is a generator. -/
theorem isGenerator_preimage (y : H'.Generator) :
    H.IsGenerator (e.map.symm '' (y.1 \ {e.crossing})) := by
  have key : ∀ a ∈ e.map.source, (a ∈ e.map.symm '' (y.1 \ {e.crossing}) ↔ e.map a ∈ y.1) := by
    intro a ha
    constructor
    · rintro ⟨b, ⟨hb, hne⟩, rfl⟩
      rwa [e.map.right_inv (e.mem_target_of_mem_generator hb hne)]
    · exact fun h => ⟨e.map a, ⟨h, e.map_ne_crossing ha⟩, e.map.left_inv ha⟩
  obtain ⟨h1, h2, h3, h4⟩ := y.2
  have old : ∀ s : Set H.Surface, s ⊆ e.map.source → (∃! b, b ∈ y.1 ∧ b ∈ e.map '' s) →
      ∃! a, a ∈ e.map.symm '' (y.1 \ {e.crossing}) ∧ a ∈ s := by
    rintro s hs ⟨_, ⟨hb, a, ha, rfl⟩, hu⟩
    exact ⟨a, ⟨(key a (hs ha)).2 hb, ha⟩, fun c hc =>
      e.map.injOn (hs hc.2) (hs ha) (hu _ ⟨(key c (hs hc.2)).1 hc.1, mem_image_of_mem _ hc.2⟩)⟩
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · rintro _ ⟨b, ⟨hb, hne⟩, rfl⟩
    have hbt := e.mem_target_of_mem_generator hb hne
    have has := e.map.map_target hbt
    have hb' := h1 hb
    rw [← e.map.right_inv hbt] at hb'
    exact ⟨⟨(e.map_mem_alphaSet_iff has).1 hb'.1.1, fun h => hb'.1.2
      ((congrArg e.map (mem_singleton_iff.1 h)).trans e.map_puncture)⟩,
      (e.map_mem_betaSet_iff has).1 hb'.2⟩
  · exact old _ (fun a ha => e.mem_source_of_mem (Or.inr (mem_iUnion.2 ⟨j, ha⟩)))
      (by rw [e.beta_image]; exact h2 _)
  · exact old _
      (fun a ha => e.mem_source_of_mem (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩)))))
      (by rw [e.alpha_image]; exact h3 _)
  · intro a ha b hb
    have hs : range (H.arc i) ⊆ e.map.source := fun a ha =>
      e.mem_source_of_mem (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩)))
    exact e.map.injOn (hs ha.2) (hs hb.2) (h4 i
      ⟨(key a (hs ha.2)).1 ha.1, e.arc_image i ▸ mem_image_of_mem _ ha.2⟩
      ⟨(key b (hs hb.2)).1 hb.1, e.arc_image i ▸ mem_image_of_mem _ hb.2⟩)

/-- **The generators correspond.** -/
def generatorEquiv : H.Generator ≃ H'.Generator where
  toFun x := ⟨insert e.crossing (e.map '' x.1), e.isGenerator_image x.2⟩
  invFun y := ⟨e.map.symm '' (y.1 \ {e.crossing}), e.isGenerator_preimage y⟩
  left_inv x := by
    have hs : ∀ a ∈ x.1, a ∈ e.map.source := fun a ha => e.mem_source_of_mem (generator_mem x ha)
    refine Subtype.ext (Set.ext fun a => ⟨?_, fun ha =>
      ⟨e.map a, ⟨Or.inr (mem_image_of_mem _ ha), e.map_ne_crossing (hs a ha)⟩,
        e.map.left_inv (hs a ha)⟩⟩)
    rintro ⟨_, ⟨rfl | ⟨c, hc, rfl⟩, hne⟩, rfl⟩
    · exact absurd rfl hne
    · rwa [e.map.left_inv (hs c hc)]
  right_inv y := by
    refine Subtype.ext (Set.ext fun b => ⟨?_, fun hb => ?_⟩)
    · rintro (rfl | ⟨_, ⟨d, ⟨hd, hne⟩, rfl⟩, rfl⟩)
      · exact e.crossing_mem_generator y
      · rwa [e.map.right_inv (e.mem_target_of_mem_generator hd hne)]
    · by_cases h : b = e.crossing
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨b, ⟨hb, h⟩, rfl⟩,
          e.map.right_inv (e.mem_target_of_mem_generator hb h)⟩

/-- The generator of the stabilised diagram. -/
theorem generatorEquiv_coe (x : H.Generator) :
    (e.generatorEquiv x).1 = insert e.crossing (e.map '' x.1) := rfl

/-- **The occupied arcs are the same.** -/
theorem occupied_generatorEquiv (x : H.Generator) :
    H'.occupied (e.generatorEquiv x) = H.occupied x := by
  classical
  ext i
  simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and,
    e.generatorEquiv_coe, ← e.arc_image]
  have hs : range (H.arc i) ⊆ e.map.source := fun a ha =>
    e.mem_source_of_mem (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩)))
  constructor
  · rintro ⟨_, hb, a, ha, rfl⟩
    exact ⟨a, (e.map_mem_image_iff (fun c hc => e.mem_source_of_mem (generator_mem x hc))
      (hs ha)).1 (hb.resolve_left (e.map_ne_crossing (hs ha))), ha⟩
  · rintro ⟨a, ha, har⟩
    exact ⟨e.map a, Or.inr (mem_image_of_mem _ ha), mem_image_of_mem _ har⟩

end BaseStabilisation

end BorderedFloer

/-
The regions after a finger inside an open set.
-/
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMap

/-!
# The regions after a finger in an open set

Let the chart of a finger and the closure of its strip region be in an open set.  Then a region
after the finger has its closure in that set just when the old region in its place has, and the
regions of this kind stay discs.

## Main results

* `Sutured.Nice.closure_subset_old_iff`, `Sutured.Nice.nonempty_homeomorph_ball_of_fingered`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon.Floer.Heegaard
open Canon.Floer.Heegaard.Examples (E2)
open Canon.Floer.Heegaard.CurveSystem (dartRegion)
open scoped Manifold ContDiff

namespace Sutured.Nice

/-- A closure is in a set just when another is, if they agree at the points outside it. -/
theorem closure_subset_iff_of_notMem {X : Type*} [TopologicalSpace X] {A B U : Set X}
    (h : ∀ p ∉ U, p ∈ closure A ↔ p ∈ closure B) : closure A ⊆ U ↔ closure B ⊆ U :=
  ⟨fun hA p hp => by_contra fun hU => hU (hA ((h p hU).2 hp)),
    fun hB p hp => by_contra fun hU => hU (hB ((h p hU).1 hp))⟩

/-- A partial homeomorphism carries components to components. -/
theorem image_connectedComponentIn_source {X : Type*} [TopologicalSpace X]
    (E : OpenPartialHomeomorph X X) {y : X} (hy : y ∈ E.source) :
    E '' connectedComponentIn E.source y = connectedComponentIn E.target (E y) := by
  have hsub := connectedComponentIn_subset E.source y
  refine Subset.antisymm (IsPreconnected.subset_connectedComponentIn
    (isPreconnected_connectedComponentIn.image _ (E.continuousOn.mono hsub))
    ⟨y, mem_connectedComponentIn hy, rfl⟩ ?_) fun z hz => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact E.map_source (hsub hx)
  have hsub' := connectedComponentIn_subset E.target (E y)
  refine ⟨E.symm z, ?_, E.right_inv (hsub' hz)⟩
  refine IsPreconnected.subset_connectedComponentIn
    (isPreconnected_connectedComponentIn.image _ (E.symm.continuousOn.mono hsub'))
    ⟨E y, mem_connectedComponentIn (E.map_source hy), E.left_inv hy⟩ ?_ ⟨z, hz, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact E.map_target (hsub' hx)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {U : Set S}

omit [T2Space S] in
/-- The part of the chart in which the finger is. -/
theorem cut_union_tip_subset (c : H.FingerChart o) :
    c.cut ∪ c.tip ⊆ c.chart.symm '' closedBall (0 : E2) 4 := by
  rintro _ (⟨v, ⟨h0, h1⟩, rfl⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨v, ?_, rfl⟩ <;>
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  · rw [h0]; nlinarith [h1.1, h1.2]
  · have h3 := one_lt_fingerProfile_iff.1 (h1.trans h2)
    nlinarith [fingerProfile_le_two (v 0)]

/-- Near a point outside the chart the two complements and the homeomorphism agree. -/
theorem eventually_agree (hf : c.IsFingered H') {E : OpenPartialHomeomorph S S}
    (hEs : E.source = H.complement \ c.cut) (hEt : E.target = H'.complement \ c.tip)
    (hEid : ∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, y ∈ E.source → E y = y) {p : S}
    (hp : p ∉ c.chart.source) :
    ∀ᶠ y in 𝓝 p, (y ∈ E.source ↔ y ∈ E.target) ∧ (y ∈ E.source → E y = y) := by
  have hC : IsClosed (c.chart.symm '' closedBall (0 : E2) 4) :=
    ((isCompact_closedBall _ _).image c.continuous_symm).isClosed
  have hpC : p ∉ c.chart.symm '' closedBall (0 : E2) 4 := by
    rintro ⟨v, -, rfl⟩
    exact hp (c.symm_mem_source v)
  filter_upwards [hC.isOpen_compl.mem_nhds hpC, hf.eventually_betaUnion_iff hp, hEid p hp]
    with y hy hb hid
  have h1 : y ∉ c.cut := fun h => hy (cut_union_tip_subset c (Or.inl h))
  have h2 : y ∉ c.tip := fun h => hy (cut_union_tip_subset c (Or.inr h))
  refine ⟨?_, hid⟩
  rw [hEs, hEt]
  simp [h1, h2, CurveSystem.complement, hf.alphaUnion_eq, hb]

variable (hUc : c.chart.source ⊆ U)
include hUc

/-- A part of the old complement less the cut and its image have their closures in the set
together. -/
theorem closure_image_subset_iff (hf : c.IsFingered H') {E : OpenPartialHomeomorph S S}
    (hEs : E.source = H.complement \ c.cut) (hEt : E.target = H'.complement \ c.tip)
    (hEid : ∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, y ∈ E.source → E y = y) {A : Set S}
    (hA : A ⊆ E.source) : closure (E '' A) ⊆ U ↔ closure A ⊆ U := by
  refine closure_subset_iff_of_notMem fun p hp => ?_
  have hev := eventually_agree hf hEs hEt hEid (fun h => hp (hUc h))
  have heq : ∀ᶠ y in 𝓝 p, y ∈ E '' A ↔ y ∈ A := hev.mono fun y ⟨hiff, hid⟩ => by
    refine ⟨?_, fun hy => ⟨y, hy, hid (hA hy)⟩⟩
    rintro ⟨x, hx, rfl⟩
    have hs : E x ∈ E.source := hiff.2 (E.map_source (hA hx))
    rwa [E.injOn hs (hA hx) (hid hs)]
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
  exact ⟨fun h => (h.and_eventually heq).mono fun y hy => hy.2.1 hy.1,
    fun h => (h.and_eventually heq).mono fun y hy => hy.2.2 hy.1⟩

omit hUc [T2Space S] in
/-- The old component in the place of a component less the cut. -/
theorem component_cases (c : H.FingerChart o) {y : S} {R : H.Region} (hy : y ∈ H.regionSet R)
    (hyc : y ∉ c.cut) :
    connectedComponentIn (H.complement \ c.cut) y ⊆ H.regionSet R ∧
      (R ≠ c.stripRegion →
        connectedComponentIn (H.complement \ c.cut) y = H.regionSet R) := by
  rw [c.connectedComponentIn_diff_cut hy hyc]
  refine ⟨(connectedComponentIn_subset _ _).trans sdiff_subset, fun hne => ?_⟩
  have : H.regionSet R \ c.cut = H.regionSet R := sdiff_eq_left.2
    (Set.disjoint_left.2 fun w hw hwc =>
      hne (CurveSystem.eq_of_mem_regionSet hw (c.cut_subset_stripRegion hwc)))
  rw [this]
  refine Subset.antisymm (connectedComponentIn_subset _ _)
    (IsPreconnected.subset_connectedComponentIn ?_ hy subset_rfl)
  rw [CurveSystem.regionSet_eq_connectedComponentIn hy]
  exact isPreconnected_connectedComponentIn

variable (hstrip : closure (H.regionSet c.stripRegion) ⊆ U)
include hstrip

/-- A region after the finger off the tip has its closure in the set just when the old region
has. -/
theorem closure_component_subset_iff (hf : c.IsFingered H') {E : OpenPartialHomeomorph S S}
    (hEs : E.source = H.complement \ c.cut) (hEt : E.target = H'.complement \ c.tip)
    (hEid : ∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, y ∈ E.source → E y = y) {y : S}
    {R : H.Region} (hy : y ∈ H.regionSet R) (hyc : y ∉ c.cut) :
    closure (connectedComponentIn E.target (E y)) ⊆ U ↔ closure (H.regionSet R) ⊆ U := by
  have hys : y ∈ E.source := hEs.symm ▸ ⟨CurveSystem.regionSet_subset_complement R hy, hyc⟩
  rw [← image_connectedComponentIn_source E hys,
    closure_image_subset_iff hUc hf hEs hEt hEid (connectedComponentIn_subset _ _), hEs]
  obtain ⟨h1, h2⟩ := component_cases c hy hyc
  by_cases hR : R = c.stripRegion
  · subst hR
    exact iff_of_true ((closure_mono h1).trans hstrip) hstrip
  · rw [h2 hR]

omit hUc hstrip in
/-- A region after the finger off the tip is a component of the new complement less the tip. -/
theorem regionSet_eq_component (hf : c.IsFingered H') (G : H.CurveFrame o)
    (G' : H'.CurveFrame o) {z : S} {R' : H'.Region} (hz : z ∈ H'.regionSet R')
    (hzt : z ∉ c.tip) :
    H'.regionSet R' = connectedComponentIn (H'.complement \ c.tip) z := by
  have hsub : H'.regionSet R' ⊆ H'.complement \ c.tip := fun y hy =>
    ⟨CurveSystem.regionSet_subset_complement R' hy, fun hyt => hzt
      (hf.regionSet_subset_tip G.isOpen_complement G'.isOpen_complement hy hyt hz)⟩
  refine Subset.antisymm (IsPreconnected.subset_connectedComponentIn ?_ hz hsub)
    ((connectedComponentIn_mono z sdiff_subset).trans ?_)
  · rw [CurveSystem.regionSet_eq_connectedComponentIn hz]
    exact isPreconnected_connectedComponentIn
  · rw [CurveSystem.regionSet_eq_connectedComponentIn hz]

variable {G : H.CurveFrame o} {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
  (FF : c.FingerFrame G H' i j u₁ u₂ v v')

/-- An old dart keeps whether the closure of its region is in the set. -/
theorem closure_subset_old_iff (hf : c.IsFingered H') (d : H.Dart) :
    closure (H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d))) ⊆ U ↔
      closure (H.regionSet (dartRegion G.isTransverse d)) ⊆ U := by
  obtain ⟨E, hEs, hEt, hEid, -⟩ :=
    hf.exists_regionsHomeomorph G.isOpen_complement FF.frame.isOpen_complement
  have hp : (d.1 : S) ∉ c.chart.source := fun h => by
    linarith [(c.alpha_iff _ h).1 d.1.2.1, (c.beta_iff _ h).1 d.1.2.2]
  have hC : IsClosed (c.chart.symm '' closedBall (0 : E2) 4) :=
    ((isCompact_closedBall _ _).image c.continuous_symm).isClosed
  have hpC : (d.1 : S) ∉ c.chart.symm '' closedBall (0 : E2) 4 := fun ⟨v, _, hv⟩ =>
    hp (hv ▸ c.symm_mem_source v)
  obtain ⟨z, ⟨hzR, hzR'⟩, ⟨-, hid⟩, hzC⟩ := ((FF.frequently_region d).and_eventually
    ((eventually_agree hf hEs hEt hEid hp).and (hC.isOpen_compl.mem_nhds hpC))).exists
  have hzc : z ∉ c.cut := fun h => hzC (cut_union_tip_subset c (Or.inl h))
  have hzt : z ∉ c.tip := fun h => hzC (cut_union_tip_subset c (Or.inr h))
  rw [regionSet_eq_component hf G FF.frame hzR' hzt, ← hEt]
  have h := closure_component_subset_iff hUc hstrip hf hEs hEt hEid hzR hzc
  rwa [hid (hEs.symm ▸ ⟨CurveSystem.regionSet_subset_complement _ hzR, hzc⟩)] at h

/-- If the regions with closure in the set are discs, they are discs after the finger. -/
theorem nonempty_homeomorph_ball_of_fingered (hf : c.IsFingered H') (G : H.CurveFrame o)
    (G' : H'.CurveFrame o)
    (hdisc : ∀ R : H.Region, closure (H.regionSet R) ⊆ U →
      Nonempty (H.regionSet R ≃ₜ ball (0 : E2) 1))
    {R' : H'.Region} (hR' : closure (H'.regionSet R') ⊆ U) :
    Nonempty (H'.regionSet R' ≃ₜ ball (0 : E2) 1) := by
  obtain ⟨z, hz⟩ : (H'.regionSet R').Nonempty := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R'
    exact ⟨x, CurveSystem.mem_regionSet.2 ⟨x.2, rfl⟩⟩
  obtain ⟨E, hEs, hEt, hEid, -⟩ :=
    hf.exists_regionsHomeomorph G.isOpen_complement G'.isOpen_complement
  by_cases hzt : z ∈ c.tip
  · obtain ⟨φ⟩ := nonempty_homeomorph_fingerTip
    have : PreconnectedSpace fingerTip :=
      have := Subtype.preconnectedSpace (isPreconnected_ball (x := (0 : E2)) (r := 1))
      φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
    have htip : IsPreconnected c.tip := (isPreconnected_iff_preconnectedSpace.2 this).image _
      c.continuous_symm.continuousOn
    have he : H'.regionSet R' = c.tip :=
      Subset.antisymm (hf.regionSet_subset_tip G.isOpen_complement G'.isOpen_complement hz hzt)
        (CurveSystem.subset_regionSet_of_isPreconnected htip hf.tip_subset_complement hzt hz)
    exact ⟨((Homeomorph.setCongr he).trans
      (c.isOpenEmbedding_symm.isEmbedding.homeomorphImage fingerTip).symm).trans φ⟩
  · have hR'c := regionSet_eq_component hf G G' hz hzt
    have hzT : z ∈ E.target := hEt.symm ▸ ⟨CurveSystem.regionSet_subset_complement _ hz, hzt⟩
    set y := E.symm z
    have hys : y ∈ E.source := E.map_target hzT
    have hys' : y ∈ H.complement \ c.cut := hEs ▸ hys
    set R : H.Region := ConnectedComponents.mk ⟨y, hys'.1⟩
    have hyR : y ∈ H.regionSet R := CurveSystem.mem_regionSet.2 ⟨hys'.1, rfl⟩
    have hzy : E y = z := E.right_inv hzT
    rw [hR'c, ← hEt] at hR' ⊢
    rw [← hzy] at hR' ⊢
    have hRU := (closure_component_subset_iff hUc hstrip hf hEs hEt hEid hyR hys'.2).1 hR'
    rw [← image_connectedComponentIn_source E hys]
    have hCs := connectedComponentIn_subset E.source y
    have hemb : Topology.IsEmbedding (E.source.domRestrict E ∘ Set.inclusion hCs) :=
      ((Topology.IsEmbedding.subtypeVal.comp E.toHomeomorphSourceTarget.isEmbedding :
        Topology.IsEmbedding (E.source.domRestrict E))).comp (Topology.IsEmbedding.inclusion hCs)
    have hrange : range (E.source.domRestrict E ∘ Set.inclusion hCs) =
        E '' connectedComponentIn E.source y := by
      rw [range_comp, range_inclusion]
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hCs ha⟩, ha, rfl⟩
    refine Nonempty.map (fun h =>
      ((hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm).trans h) ?_
    obtain ⟨h1, h2⟩ := component_cases c hyR hys'.2
    rw [hEs]
    by_cases hRs : R = c.stripRegion
    · rw [c.connectedComponentIn_diff_cut hyR hys'.2]
      rw [hRs] at hyR hRU ⊢
      refine nonempty_homeomorph_connectedComponentIn_cut (hdisc _ hRU) c.cut_subset_stripRegion
        c.isPreconnected_cut ?_ c.not_isCompact_cut ⟨hyR, hys'.2⟩
      have : H.regionSet c.stripRegion \ c.cut =
          H.regionSet c.stripRegion ∩ (H.complement \ c.cut) :=
        Set.ext fun w => ⟨fun h => ⟨h.1, CurveSystem.regionSet_subset_complement _ h.1, h.2⟩,
          fun h => ⟨h.1, h.2.2⟩⟩
      rw [this]
      have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
      refine IsOpen.inter ?_ (hEs ▸ E.open_source)
      rw [CurveSystem.regionSet_eq_connectedComponentIn hyR]
      exact G.isOpen_complement.connectedComponentIn
    · rw [h2 hRs]
      exact hdisc R hRU

end Sutured.Nice

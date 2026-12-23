/-
Domains of two diagrams that agree away from the basepoint regions.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.Unblocked.Basic

/-!
# Domains away from the regions of the basepoints

Let a biholomorphism of open pieces of two surfaces match the unblocked parts of two diagrams.  A
function on the regions of the second diagram that vanishes at the basepoints, carried back and
continued by zero, is such a function on the regions of the first, with the same corners, the same
Euler measure and the same point measures.

## Main results

* `FloerAnalysis.IsHolomorphicMatch.indicator_eq_of_mem_region`: it is constant on the regions.
* `FloerAnalysis.IsHolomorphicMatch.hasCorners_indicator`: it has the same corners.
* `FloerAnalysis.IsHolomorphicMatch.eulerMeasure_indicator`: it has the same Euler measure.
* `FloerAnalysis.IsHolomorphicMatch.pointMeasure_indicator`: it has the same point measures.
-/

noncomputable section

open Set Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff
open SymmetricProductSpace (points)

namespace FloerAnalysis.IsHolomorphicMatch

universe u

variable {S S' : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [CompactSpace S'] {d d' k k' : ℕ}
  {e : OpenPartialHomeomorph S S'} {α β : Fin d → Circle → S} {w : Fin k → S}
  {α' β' : Fin d' → Circle → S'} {w' : Fin k' → S'} {ψ : S' → ℤ}
  (h : IsHolomorphicMatch e α β w α' β' w')
  (hψ : ∀ p ∉ circleSet α' ∪ circleSet β',
    ∀ q ∈ connectedComponentIn (circleSet α' ∪ circleSet β')ᶜ p, ψ q = ψ p)
  (h0 : ∀ i, ψ (w' i) = 0)

include h hψ h0

omit h [CompactSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- The function vanishes on the regions of the basepoints. -/
theorem eq_zero_of_mem_component (i : Fin k') (y : S')
    (hy : y ∈ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ (w' i)) : ψ y = 0 := by
  rw [iUnion_union_distrib] at hy
  exact (hψ _ (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩) y hy).trans (h0 i)

/-- The function carried back is constant on the regions. -/
theorem indicator_eq_of_mem_region (p : S) (hp : p ∉ circleSet α ∪ circleSet β) (q : S)
    (hq : q ∈ connectedComponentIn (circleSet α ∪ circleSet β)ᶜ p) :
    e.source.indicator (ψ ∘ e) q = e.source.indicator (ψ ∘ e) p := by
  have hz := fun i x => h.indicator_eq_zero (eq_zero_of_mem_component hψ h0) (i := i) (x := x)
  have hset : circleSet α ∪ circleSet β = ⋃ j, range (α j) ∪ range (β j) :=
    (iUnion_union_distrib _ _).symm
  have hset' : circleSet α' ∪ circleSet β' = ⋃ j, range (α' j) ∪ range (β' j) :=
    (iUnion_union_distrib _ _).symm
  rw [hset] at hp hq
  rw [hset'] at hψ
  by_cases hw : ∃ i, w i ∈ connectedComponentIn (⋃ j, range (α j) ∪ range (β j))ᶜ p
  · obtain ⟨i, hi⟩ := hw
    rw [connectedComponentIn_eq hi] at hq
    exact (hz i q hq).trans (hz i p (connectedComponentIn_eq hi ▸ mem_connectedComponentIn hp)).symm
  · push Not at hw
    obtain ⟨hcl, himage, -⟩ := h.image_region hp hw
    have hps := hcl (subset_closure (mem_connectedComponentIn hp))
    rw [indicator_of_mem (hcl (subset_closure hq)), indicator_of_mem hps]
    exact hψ _ ((h.mem_circles_iff hps).not.1 hp) _ (himage.subset (mem_image_of_mem _ hq))

/-- Corresponding positive charts at corresponding crossings read the same values. -/
theorem exists_charts {p : S} (hp : p ∈ circleSet α ∩ circleSet β) :
    ∃ (Ψ : OpenPartialHomeomorph S ℂ) (Ψ' : OpenPartialHomeomorph S' ℂ), IsStraightening 1 p Ψ ∧
      IsStraightening 1 (e p) Ψ' ∧
      (∀ x ∈ Ψ.source, (x ∈ circleSet α ↔ (Ψ x).im = 0) ∧ (x ∈ circleSet β ↔ (Ψ x).re = 0)) ∧
      (∀ y ∈ Ψ'.source, (y ∈ circleSet α' ↔ (Ψ' y).im = 0) ∧ (y ∈ circleSet β' ↔ (Ψ' y).re = 0)) ∧
      ∀ j, e.source.indicator (ψ ∘ e) (quadrantPoint (CornerChart.onUniv Ψ) j) =
        ψ (quadrantPoint (CornerChart.onUniv Ψ') j) := by
  have hps : p ∈ e.source := (mem_iUnion.1 hp.1).elim fun i hi => h.lower_subset i hi
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 ((h.mem_lower_iff hps).1 hp.1)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨j, v, hv⟩ := mem_iUnion.1 ((h.mem_upper_iff hps).1 hp.2)
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨-, -, Ψ', -, -, -, -, hΨ', -, -, -, hax'⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero h.lower' h.upper' h.crosses' h.lower'.contMDiff h.upper'.contMDiff
    (hu.trans hv.symm) (U := univ) Filter.univ_mem
  rw [hu] at hΨ'
  obtain ⟨Ψ, hΨ, hax, hq⟩ := FloerTheory.BorderedPairing.exists_straightening_image e.symm
    (h.contMDiffOn_symm.mdifferentiableOn (by simp)) (h.contMDiffOn.mdifferentiableOn (by simp))
    e.open_target subset_rfl (L := circleSet α) (U := circleSet β)
    (fun y hy => (h.symm.mem_lower_iff hy).symm) (fun y hy => (h.symm.mem_upper_iff hy).symm)
    (e.map_source hps) hΨ' hax'
  rw [e.left_inv hps] at hΨ
  refine ⟨Ψ, Ψ', hΨ, hΨ', hax, hax', fun j =>
    (FloerTheory.BorderedPairing.quadrantPoint_eq_of_transfer hψ (h.indicator_eq_of_mem_region hψ h0)
      (fun y hy _ => ?_)
      (CornerChart.isCrossingChart_onUniv hΨ'.target_eq hΨ'.mem_source hΨ'.map_self hax')
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) hq j).symm⟩
  rw [indicator_of_mem (e.map_target hy)]
  exact congrArg ψ (e.right_inv hy).symm

variable {x y : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S' d'}

/-- **The function carried back has the same corners.** -/
theorem hasCorners_indicator (hx : ∀ p ∈ points x, p ∈ e.source) (hy : ∀ p ∈ points y, p ∈ e.source)
    (hx' : points x' = (points x).map e) (hy' : points y' = (points y).map e)
    (hK : DomainBoundary.HasCorners (circleSet α') (circleSet β') ψ x' y') :
    DomainBoundary.HasCorners (circleSet α) (circleSet β) (e.source.indicator (ψ ∘ e)) x y := by
  classical
  intro p hp
  have hps : p ∈ e.source := (mem_iUnion.1 hp.1).elim fun i hi => h.lower_subset i hi
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hax, hax', hval⟩ := h.exists_charts hψ h0 hp
  have hcount : ∀ z : SymmetricProductSpace S d, (∀ q ∈ points z, q ∈ e.source) →
      ((points z).map e).count (e p) = (points z).count p := fun z hz => by
    by_cases hpz : p ∈ points z
    · exact Multiset.count_map_eq_count e _
        (fun a ha b hb hab => e.injOn (hz a ha) (hz b hb) hab) p hpz
    · rw [Multiset.count_eq_zero_of_notMem hpz, Multiset.count_eq_zero]
      intro hm
      obtain ⟨q, hq, hqp⟩ := Multiset.mem_map.1 hm
      exact hpz (e.injOn (hz q hq) hps hqp ▸ hq)
  have key := hK.alternatingSum_eq hψ
    ⟨(h.mem_lower_iff hps).1 hp.1, (h.mem_upper_iff hps).1 hp.2⟩ one_ne_zero hΨ' hax'
  rw [hx', hy', hcount x hx, hcount y hy] at key
  refine ⟨Ψ, hΨ, hax, ?_⟩
  simp only [CornerChart.alternatingSum, hval]
  exact key

/-- **The function carried back has the same point measures.** -/
theorem pointMeasure_indicator (hx : ∀ p ∈ points x, p ∈ circleSet α ∩ circleSet β)
    (hx' : points x' = (points x).map e) :
    pointMeasure (range ∘ α) (range ∘ β) (e.source.indicator (ψ ∘ e)) x =
      pointMeasure (range ∘ α') (range ∘ β') ψ x' := by
  rw [pointMeasure, pointMeasure, hx', Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hax, hax', hval⟩ := h.exists_charts hψ h0 (hx p hp)
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hc' := CornerChart.isCrossingChart_onUniv hΨ'.target_eq hΨ'.mem_source hΨ'.map_self hax'
  rw [Function.comp_apply,
    FloerTheory.BorderedPairing.pointMeasureAt_eq_sum (a := range ∘ α') (b := range ∘ β') rfl rfl hψ
      hc',
    FloerTheory.BorderedPairing.pointMeasureAt_eq_sum (a := range ∘ α) (b := range ∘ β) rfl rfl
      (h.indicator_eq_of_mem_region hψ h0) hc]
  simp only [hval]

/-- **The function carried back has the same Euler measure.** -/
theorem eulerMeasure_indicator [Nonempty S] :
    eulerMeasure (range ∘ α) (range ∘ β) (e.source.indicator (ψ ∘ e)) =
      eulerMeasure (range ∘ α') (range ∘ β') ψ := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hoff : offCurves (range ∘ α) (range ∘ β) = (⋃ j, range (α j) ∪ range (β j))ᶜ :=
    congrArg compl (iUnion_union_distrib _ _).symm
  have hoff' : offCurves (range ∘ α') (range ∘ β') = (⋃ j, range (α' j) ∪ range (β' j))ᶜ :=
    congrArg compl (iUnion_union_distrib _ _).symm
  have hreg := h.indicator_eq_of_mem_region hψ h0
  set φ := e.source.indicator (ψ ∘ e)
  have hφ : ∀ p ∈ e.source, φ p = ψ (e p) := fun p hp => indicator_of_mem hp _
  -- the values on the regions
  have hv : ∀ p ∈ offCurves (range ∘ α) (range ∘ β),
      regionValue φ (connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) p) = φ p :=
    fun p hp => by
      have hne : (connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) p).Nonempty :=
        ⟨p, mem_connectedComponentIn hp⟩
      rw [regionValue, dif_pos hne]
      exact hreg p hp _ hne.some_mem
  have hv' : ∀ q ∈ offCurves (range ∘ α') (range ∘ β'),
      regionValue ψ (connectedComponentIn (offCurves (range ∘ α') (range ∘ β')) q) = ψ q :=
    fun q hq => by
      have hne : (connectedComponentIn (offCurves (range ∘ α') (range ∘ β')) q).Nonempty :=
        ⟨q, mem_connectedComponentIn hq⟩
      rw [regionValue, dif_pos hne]
      exact hψ q hq _ hne.some_mem
  -- the regions with a value are unblocked
  have hun : ∀ p ∈ offCurves (range ∘ α) (range ∘ β), φ p ≠ 0 →
      closure (connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) p) ⊆ e.source ∧
        e '' connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) p =
          connectedComponentIn (offCurves (range ∘ α') (range ∘ β')) (e p) := fun p hp hne => by
    rw [hoff] at hp ⊢
    rw [hoff']
    have h1 := h.image_region hp fun i hi => hne <|
      h.indicator_eq_zero (eq_zero_of_mem_component hψ h0) (i := i)
        (connectedComponentIn_eq hi ▸ mem_connectedComponentIn hp)
    exact ⟨h1.1, h1.2.1⟩
  obtain ⟨Z, hZ, -, -, hmeet⟩ := Diag.exists_finite_meetsEveryRegion h.lower h.upper h.crosses
    finite_empty (empty_disjoint _)
  have hfin : (regions (range ∘ α) (range ∘ β)).Finite := by
    refine (hZ.image (connectedComponentIn (offCurves (range ∘ α) (range ∘ β)))).subset ?_
    rintro R ⟨q, hq, rfl⟩
    rw [hoff] at hq ⊢
    obtain ⟨z, hz, hzq⟩ := hmeet q (not_not.1 fun h' => h' hq)
    exact ⟨z, hz, (connectedComponentIn_eq hzq).symm⟩
  refine (Sheet.eulerMeasure_pushforward (a := range ∘ α') (b := range ∘ β') (a' := range ∘ α)
    (b' := range ∘ β) (π := e) e.open_source (fun z hz => ⟨e, hz, rfl⟩)
    (fun _ hq => h.mem_lower_iff hq) (fun _ hq => h.mem_upper_iff hq) ?_ ?_
    (hfin.subset fun R hR => hR.1) ?_).symm
  · rintro R ⟨q, -, rfl⟩
    exact ((isClosed_iUnion_of_finite h.lower.isClosed_range).union
      (isClosed_iUnion_of_finite h.upper.isClosed_range)).isOpen_compl.connectedComponentIn
  · rintro R ⟨p, hp, rfl⟩ hne
    rw [hv p hp] at hne
    exact ⟨(hun p hp hne).1, e.injOn.mono (hun p hp hne).1⟩
  · rintro Q ⟨q, hq, rfl⟩
    rw [hv' q hq]
    by_cases hq0 : ψ q = 0
    · rw [hq0, Finset.sum_eq_zero]
      intro R hR
      obtain ⟨hR, hRQ⟩ := Finset.mem_filter.1 hR
      obtain ⟨⟨p, hp, rfl⟩, hne⟩ := (Set.Finite.mem_toFinset _).1 hR
      rw [hv p hp] at hne ⊢
      have hpR := mem_connectedComponentIn hp
      rw [hφ p ((hun p hp hne).1 (subset_closure hpR)), ← hq0]
      exact hψ q hq _ (hRQ.subset (mem_image_of_mem e hpR))
    · have hqt : q ∈ e.target := by
        by_contra hqt
        obtain ⟨i, hi⟩ := h.region' q hqt
        exact hq0 (eq_zero_of_mem_component hψ h0 i q hi)
      obtain ⟨p, hps, rfl⟩ : ∃ p ∈ e.source, e p = q := ⟨_, e.map_target hqt, e.right_inv hqt⟩
      have hp : p ∈ offCurves (range ∘ α) (range ∘ β) := by
        rw [hoff] at ⊢
        rw [hoff'] at hq
        exact (h.mem_circles_iff hps).not.2 hq
      have hne : φ p ≠ 0 := (hφ p hps).trans_ne hq0
      obtain ⟨hcl, him⟩ := hun p hp hne
      rw [Finset.sum_eq_single (connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) p)]
      · rw [hv p hp, hφ p hps]
      · intro R hR hRne
        obtain ⟨hR, hRQ⟩ := Finset.mem_filter.1 hR
        obtain ⟨⟨p', hp', rfl⟩, hne'⟩ := (Set.Finite.mem_toFinset _).1 hR
        rw [hv p' hp'] at hne'
        exact absurd ((e.injOn.image_eq_image_iff (subset_closure.trans (hun p' hp' hne').1)
          (subset_closure.trans hcl)).1 (hRQ.trans him.symm)) hRne
      · intro hno
        exact (hno (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
          ⟨mem_image_of_mem _ hp, by rwa [hv p hp]⟩, him⟩)).elim

end FloerAnalysis.IsHolomorphicMatch

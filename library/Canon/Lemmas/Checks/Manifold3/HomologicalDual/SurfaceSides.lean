/-
The two sides of a properly embedded orientable surface in an oriented 3-manifold.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.PositiveSlice
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.SideCollar
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.TopManifold.Boundary
import Canon.Surface.ChiMinus

/-!
# The sides of an orientable surface

A properly embedded orientable surface in a compact oriented 3-manifold, with or without boundary,
lies between two disjoint open sets: the points above and below it in positive slice charts.  So it
has a two-sided collar.

## Main results

* `Checks.HomologicalDual.exists_sides`: the two sides.
* `Checks.HomologicalDual.exists_isTwoSidedCollar`: the collar.
-/

open AlgebraicTopology Set Topology Filter TopManifold FurtherTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.HomologicalDual

variable {N : Type*} [TopologicalSpace N] {S : Set N}
  {e e₁ e₂ : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ)}

/-- The first coordinate is kept when the last one is split off. -/
theorem splitLast_symm_apply_zero (q : EuclideanHalfSpace 2 × ℝ) :
    (splitLast.symm q).1 0 = q.1.1 0 := by
  obtain ⟨z, rfl⟩ := splitLast.surjective q
  obtain ⟨⟨a, b⟩, rfl⟩ := (halfSpaceAppend 2 1).surjective z
  rw [splitLast.symm_apply_apply, halfSpaceAppend_val, euclideanAppend_apply_zero]
  show a.1 0 = ((halfSpaceAppend 2 1).symm (halfSpaceAppend 2 1 (a, b))).1.1 0
  rw [Homeomorph.symm_apply_apply]

/-- The points of a slice chart with positive first coordinate are the interior points. -/
theorem slice_pos_iff {y : N} (hy : y ∈ e.source) : 0 < (e y).1.1 0 ↔ y ∉ boundary 3 N := by
  have h := mem_boundary_iff_of_mem_source (n := 3) (e.transHomeomorph splitLast.symm) (x := y) hy
  rw [h]
  show _ ↔ ¬ (splitLast.symm (e y)).1 0 = 0
  rw [splitLast_symm_apply_zero]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (e y).1.2 (Ne.symm h)⟩

/-- Near every point of the surface there are points of it in the interior of the manifold. -/
theorem frequently_mem_interior (he : IsSliceChart S e) {y : N} (hy : y ∈ S) (hye : y ∈ e.source) :
    ∃ᶠ p in 𝓝 y, p ∈ S ∧ p ∉ boundary 3 N := by
  let a : ℝ → EuclideanSpace ℝ (Fin 2) := fun r => (e y).1.1 + r • EuclideanSpace.single 0 1
  have ha0 : ∀ r > 0, 0 < a r 0 := fun r hr => by
    simpa [a] using add_pos_of_nonneg_of_pos (e y).1.2 hr
  have hy0 : (clampZeroth (a 0), (0 : ℝ)) = e y := Prod.ext (by simp [a, clampZeroth_val])
    ((he y hye).1 hy).symm
  have hc : Continuous fun r => (clampZeroth (a r), (0 : ℝ)) :=
    (continuous_clampZeroth.comp (by fun_prop)).prodMk continuous_const
  have ht : Tendsto (fun r => (clampZeroth (a r), (0 : ℝ))) (𝓝[>] 0) (𝓝 (e y)) :=
    hy0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun r => e.symm (clampZeroth (a r), (0 : ℝ))) (𝓝[>] 0) (𝓝 y) := by
    have := (e.continuousAt_symm (e.map_source hye)).tendsto
    rw [e.left_inv hye] at this
    exact this.comp ht
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source hye)), self_mem_nhdsWithin]
    with r hr hr0
  have hs := e.map_target hr
  refine ⟨(he _ hs).2 (by rw [e.right_inv hr]), (slice_pos_iff hs).1 ?_⟩
  rw [e.right_inv hr]
  show 0 < (clampZeroth (a r)).1 0
  rw [val_clampZeroth (ha0 r hr0)]
  exact ha0 r hr0

/-- **Slice charts with one side.**  A properly embedded orientable surface in an oriented
3-manifold has slice charts that agree on the side above the surface. -/
theorem exists_sliceCharts [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) 1 N] (o : Manifold.Orientation (𝓡∂ 3) N) (hS : IsProperSubmanifold 3 2 S)
    {k : ℕ} (hk : Surface.HasChiMinus S k) :
    ∃ e : ↥S → OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ),
      (∀ x, IsSliceChart S (e x) ∧ (x : N) ∈ (e x).source) ∧
      ∀ x x', ∀ y ∈ S, y ∈ (e x).source → y ∈ (e x').source →
        SameSideAt S (fun p => (e x p).2) (fun p => (e x' p).2) y := by
  have hN : IsTopologicalManifold 3 N := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨n, C, g, b, hopen, hdisj, hcover, htype, -⟩ := hk
  choose j hj using fun x : S => mem_iUnion.1 (hcover.superset (mem_univ x))
  choose M W hW using fun j => (htype j).exists_bordism
  choose O hO hOC using fun j => isOpen_induced_iff.1 (hopen j)
  let ι : ∀ j, (W j).carrier → N := fun j w => (((hW j).some w : C j) : S)
  have hι : ∀ j, IsEmbedding (ι j) := fun j => IsEmbedding.subtypeVal.comp
    (IsEmbedding.subtypeVal.comp (hW j).some.isEmbedding)
  have hr : ∀ j, S ∩ O j ⊆ range (ι j) := fun j y ⟨hy, hyO⟩ => by
    have h : (⟨y, hy⟩ : S) ∈ C j := by
      rw [← hOC]
      exact hyO
    exact ⟨(hW j).some.symm ⟨⟨y, hy⟩, h⟩, by simp [ι]⟩
  have hne : ∀ x, Nonempty (W (j x)).carrier := fun x => ⟨(hW (j x)).some.symm ⟨x, hj x⟩⟩
  have hex : ∀ x : S, ∃ e : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ),
      IsSliceChart S e ∧ (x : N) ∈ e.source ∧ e.source ⊆ O (j x) ∧
        IsPositiveSlice o (W (j x)).orientation L (ι (j x)) e := fun x => by
    obtain ⟨e₀, he₀, hx₀⟩ := exists_isSliceChart hN hS (x : N)
    have hxO : (x : N) ∈ O (j x) := by
      have h := hj x
      rwa [← hOC] at h
    obtain ⟨e, he, hx, hsub, hpos⟩ := exists_isPositiveSlice (o := o) (oW := (W (j x)).orientation)
      (L := L) (ι := ι (j x)) (e := e₀.restrOpen _ (hO (j x))) (S := S) (fun p hp => he₀ p hp.1)
      (fun p hp => hr _ ⟨hp.1, hp.2.2⟩) (hι _) ⟨hx₀, hxO⟩ x.2
    exact ⟨e, he, hx, fun p hp => (hsub hp).2, hpos⟩
  choose e he hx hsub hpos using hex
  refine ⟨e, fun x => ⟨he x, hx x⟩, fun x x' y hy hy₁ hy₂ => ?_⟩
  have hjj : j x' = j x := by
    by_contra h
    have h1 : (⟨y, hy⟩ : S) ∈ C (j x) := by
      rw [← hOC]
      exact hsub x hy₁
    have h2 : (⟨y, hy⟩ : S) ∈ C (j x') := by
      rw [← hOC]
      exact hsub x' hy₂
    exact (hdisj h).le_bot ⟨h2, h1⟩
  refine (sameSideAt_or_chartFlip (he x) (he x') hy hy₁ hy₂).resolve_right fun h => ?_
  -- at an interior point nearby both charts are positive
  have hs₁ : ∀ᶠ p in 𝓝 y, p ∈ (e x).source := (e x).open_source.mem_nhds hy₁
  have hs₂ : ∀ᶠ p in 𝓝 y, p ∈ (e x').source := (e x').open_source.mem_nhds hy₂
  obtain ⟨p, ⟨hpS, hpb⟩, hp, hp₁, hp₂⟩ := ((frequently_mem_interior (he x) hy hy₁).and_eventually
    ((eventually_eventually_nhds.2 h).and (hs₁.and hs₂))).exists
  have hpos' : ∀ i, j x' = i → ∀ _ : Nonempty (W i).carrier,
      IsPositiveSlice o (W i).orientation L (ι i) (e x') := by
    rintro _ rfl _
    exact hpos x'
  have h1 := (hpos x).sameSideAt (hpos' _ hjj inferInstance) (he x) (he x')
    (fun q hq => hr _ ⟨hq.1, hsub x hq.2⟩) (fun q hq => hr _ ⟨hq.1, hjj ▸ hsub x' hq.2⟩) (hι _) hpS
    hp₁ hp₂ ((slice_pos_iff hp₁).2 hpb) ((slice_pos_iff hp₂).2 hpb)
  obtain ⟨q, hq, hq1, hq2⟩ := ((frequently_chartAbove (he x) hpS hp₁).and_eventually
    (h1.and hp)).exists
  have hqS := (he x).notMem hq
  have h3 := hq1.resolve_left hqS
  have h4 := hq2.resolve_left hqS
  simp only [chartFlip_apply_snd, mul_neg] at h4
  linarith

/-- Near a point of the surface a side of a slice chart lies in one of two disjoint open sets that
fill a neighbourhood of the surface. -/
theorem eventually_mem_or (he : IsSliceChart S e) {A B : Set N} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hO : IsOpen (A ∪ S ∪ B)) {y : N} (hy : y ∈ S) (hye : y ∈ e.source) :
    (∀ᶠ p in 𝓝[chartAbove e] y, p ∈ A) ∨ ∀ᶠ p in 𝓝[chartAbove e] y, p ∈ B := by
  obtain ⟨C, ⟨a, ha⟩, hC, hCsub, hCy⟩ := exists_isPreconnected_chartAbove hye
    ((he y hye).1 hy).ge (hO.mem_nhds (Or.inl (Or.inr hy)))
  have hCAB : C ⊆ A ∪ B := fun p hp => by
    rcases (hCsub hp).1 with (h | h) | h
    exacts [Or.inl h, (he.notMem (hCsub hp).2 h).elim, Or.inr h]
  rcases hCAB ha with h | h
  · exact Or.inl (mem_of_superset hCy (hC.subset_left_of_subset_union hA hB hAB hCAB ⟨a, ha, h⟩))
  · exact Or.inr (mem_of_superset hCy (hC.subset_right_of_subset_union hA hB hAB hCAB ⟨a, ha, h⟩))

/-- A slice chart whose sides are in two disjoint open sets is a chart of the half-space in which
the open sets are the sides. -/
theorem exists_halfSpace_chart_of_sides (he : IsSliceChart S e) {A B : Set N} (hAB : Disjoint A B)
    (hAS : Disjoint A S) (hBS : Disjoint B S) {y : N} (hye : y ∈ e.source)
    (h₁ : ∀ᶠ p in 𝓝[chartAbove e] y, p ∈ A) (h₂ : ∀ᶠ p in 𝓝[chartAbove (chartFlip e)] y, p ∈ B) :
    ∃ Φ : OpenPartialHomeomorph N (EuclideanHalfSpace 3), y ∈ Φ.source ∧ ∀ p ∈ Φ.source,
      (p ∈ S ↔ (Φ p).1 2 = 0) ∧ (p ∈ A ↔ 0 < (Φ p).1 2) ∧ (p ∈ B ↔ (Φ p).1 2 < 0) := by
  obtain ⟨O, hOsub, hO, hyO⟩ := eventually_nhds_iff.1
    ((eventually_nhdsWithin_iff.1 h₁).and (eventually_nhdsWithin_iff.1 h₂))
  refine ⟨(e.restrOpen O hO).transHomeomorph splitLast.symm, ⟨hye, hyO⟩, fun p hp => ?_⟩
  have hpe : p ∈ e.source := hp.1
  have h2 : (((e.restrOpen O hO).transHomeomorph splitLast.symm) p).1 2 = (e p).2 := by
    rw [← splitLast_snd]
    exact congrArg Prod.snd (splitLast.apply_symm_apply (e p))
  rw [h2, he p hpe]
  have hpos : 0 < (e p).2 → p ∈ A := fun h => (hOsub p hp.2).1 ⟨hpe, h⟩
  have hneg : (e p).2 < 0 → p ∈ B := fun h => (hOsub p hp.2).2 ⟨hpe, neg_pos.2 h⟩
  refine ⟨Iff.rfl, ⟨fun h => ?_, hpos⟩, ⟨fun h => ?_, hneg⟩⟩
  · rcases lt_trichotomy (e p).2 0 with h3 | h3 | h3
    · exact (disjoint_left.1 hAB h (hneg h3)).elim
    · exact (disjoint_left.1 hAS h ((he p hpe).2 h3)).elim
    · exact h3
  · rcases lt_trichotomy (e p).2 0 with h3 | h3 | h3
    · exact h3
    · exact (disjoint_left.1 hBS h ((he p hpe).2 h3)).elim
    · exact (disjoint_left.1 hAB (hpos h3) h).elim

/-- **The sides of an orientable surface.**  A properly embedded orientable surface in a compact
oriented 3-manifold has two open sides. -/
theorem exists_sides [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) 1 N] (o : Manifold.Orientation (𝓡∂ 3) N) (hS : IsProperSubmanifold 3 2 S)
    {k : ℕ} (hk : Surface.HasChiMinus S k) :
    ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ ∀ x ∈ S,
      ∃ Φ : OpenPartialHomeomorph N (EuclideanHalfSpace 3), x ∈ Φ.source ∧ ∀ y ∈ Φ.source,
        (y ∈ S ↔ (Φ y).1 2 = 0) ∧ (y ∈ A ↔ 0 < (Φ y).1 2) ∧ (y ∈ B ↔ (Φ y).1 2 < 0) := by
  obtain ⟨e, he, hside⟩ := exists_sliceCharts o hS hk
  have hfreq : ∀ x : S, ∀ y ∈ S, y ∈ (e x).source →
      (∃ᶠ p in 𝓝 y, p ∉ S ∧ 0 < (e x p).2) ∧ ∃ᶠ p in 𝓝 y, p ∉ S ∧ (e x p).2 < 0 :=
    fun x y hy hyx => ⟨(frequently_chartAbove (he x).1 hy hyx).mono fun p hp =>
      ⟨(he x).1.notMem hp, hp.2⟩, (frequently_chartAbove (he x).1.flip hy hyx).mono fun p hp =>
        ⟨(he x).1.flip.notMem hp, neg_pos.1 hp.2⟩⟩
  obtain ⟨A, B, hA, hB, hAB, hAS, hBS, hO, hSA, hSB⟩ := exists_sides_of_coherent hS.2.1
    (fun x => (e x).source) (fun x p => (e x p).2) (fun x => (e x).open_source)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (he ⟨x, hx⟩).2⟩)
    (fun x => continuous_snd.comp_continuousOn (e x).continuousOn) hside hfreq
  refine ⟨A, B, hA, hB, hAB, fun x hx => ?_⟩
  obtain ⟨hex, hxe⟩ := he ⟨x, hx⟩
  have hno : ∀ {P Q : Set N}, Disjoint P Q → Disjoint Q S → x ∈ closure Q →
      ¬ ((∀ᶠ p in 𝓝[chartAbove (e ⟨x, hx⟩)] x, p ∈ P) ∧
        ∀ᶠ p in 𝓝[chartAbove (chartFlip (e ⟨x, hx⟩))] x, p ∈ P) :=
    fun {P Q} hPQ hQS hxQ ⟨h1, h2⟩ => by
    have hs : ∀ᶠ p in 𝓝 x, p ∈ (e ⟨x, hx⟩).source := (e ⟨x, hx⟩).open_source.mem_nhds hxe
    obtain ⟨p, hp, hp1, hp2, hps⟩ := ((mem_closure_iff_frequently.1 hxQ).and_eventually
      ((eventually_nhdsWithin_iff.1 h1).and ((eventually_nhdsWithin_iff.1 h2).and hs))).exists
    rcases lt_trichotomy (e ⟨x, hx⟩ p).2 0 with h | h | h
    · exact disjoint_left.1 hPQ (hp2 ⟨hps, neg_pos.2 h⟩) hp
    · exact disjoint_left.1 hQS hp ((hex p hps).2 h)
    · exact disjoint_left.1 hPQ (hp1 ⟨hps, h⟩) hp
  rcases eventually_mem_or hex hA hB hAB hO hx hxe with h1 | h1 <;>
    rcases eventually_mem_or hex.flip hA hB hAB hO hx hxe with h2 | h2
  · exact (hno hAB hBS (hSB hx) ⟨h1, h2⟩).elim
  · exact exists_halfSpace_chart_of_sides hex hAB hAS hBS hxe h1 h2
  · exact exists_halfSpace_chart_of_sides hex.flip hAB hAS hBS hxe h2 (by
      convert h1 using 2
      ext p
      simp [chartAbove])
  · exact (hno hAB.symm hAS (hSA hx) ⟨h1, h2⟩).elim

/-- **The collar of an orientable surface.**  A properly embedded orientable surface in a compact
oriented 3-manifold has a two-sided collar. -/
theorem exists_isTwoSidedCollar [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) 1 N] (o : Manifold.Orientation (𝓡∂ 3) N) (hS : IsProperSubmanifold 3 2 S)
    {k : ℕ} (hk : Surface.HasChiMinus S k) :
    ∃ c : ↥S × ℝ → N, DualSurface.IsTwoSidedCollar c :=
  have ⟨_, _, hA, hB, hAB, h⟩ := exists_sides o hS hk
  exists_isTwoSidedCollar_of_sides hS.2.1 hA hB hAB h

end Checks.HomologicalDual

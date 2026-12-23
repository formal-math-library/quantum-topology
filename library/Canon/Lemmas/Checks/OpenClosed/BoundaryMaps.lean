/-
Smooth injections with bijective differentials which respect boundaries are open.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SupportedConj

/-!
# Injections of manifolds with corners which respect the boundaries

At a corner the inverse function theorem fails: the image of a neighbourhood need not be a
neighbourhood of the image point.  For an injective map which sends boundary points to boundary
points it holds, whatever the corners.  At interior points the map is open; and a small
neighbourhood of an image point has a connected interior part, which the image cannot leave.

## Main results

* `Checks.exists_isOpen_isPreconnected_inter_interior`: small neighbourhoods have connected
  interior.
* `Checks.isOpenMap_of_mapsTo_boundary`: such a map is open.
* `Checks.isLocalDiffeomorph_of_mapsTo_boundary`: such a map is a local diffeomorphism.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] {c : P → W}

/-- Every neighbourhood of a point of a manifold with corners contains an open neighbourhood whose
interior points form a preconnected set: a ball in a chart. -/
theorem exists_isOpen_isPreconnected_inter_interior [IsManifold I 1 W] (x : W) {U : Set W}
    (hU : U ∈ 𝓝 x) :
    ∃ B : Set W, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsPreconnected (B ∩ I.interior W) := by
  set φ := extChartAt I x with hφ
  have hnear : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝[range I] (φ x) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_))
    rwa [extChartAt_to_inv]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  have hint : ∀ y ∈ φ.source, I.IsInteriorPoint y ↔ φ y ∈ interior (range I) := by
    intro y hy
    have hy' : y ∈ (chartAt H x).source := by rwa [hφ, extChartAt_source] at hy
    rw [I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H x) hy']
    exact ⟨fun h => interior_mono (extChartAt_target_subset_range x) h,
      fun h => (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hy') h⟩
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, isOpen_extChartAt_preimage' x isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self hr⟩, fun y hy => ?_, ?_⟩
  · have h := (hball ⟨hy.2, extChartAt_target_subset_range x (φ.map_source hy.1)⟩).2
    rwa [mem_preimage, φ.left_inv hy.1] at h
  · have heq : φ.source ∩ φ ⁻¹' ball (φ x) r ∩ I.interior W =
        φ.symm '' (ball (φ x) r ∩ interior (range I)) := by
      ext y
      constructor
      · rintro ⟨⟨hys, hyb⟩, hyi⟩
        exact ⟨φ y, ⟨hyb, (hint y hys).1 hyi⟩, φ.left_inv hys⟩
      · rintro ⟨u, ⟨hub, hui⟩, rfl⟩
        have hut := (hball ⟨hub, interior_subset hui⟩).1
        refine ⟨⟨φ.map_target hut, ?_⟩, (hint _ (φ.map_target hut)).2 ?_⟩
        · rwa [mem_preimage, φ.right_inv hut]
        · rwa [φ.right_inv hut]
    rw [heq]
    refine ((convex_ball (φ x) r).inter I.convex_range.interior).isPreconnected.image _
      ((continuousOn_extChartAt_symm x).mono fun u hu => (hball ⟨hu.1, interior_subset hu.2⟩).1)

variable [IsManifold I ∞ W] [IsManifold J ∞ P] [CompleteSpace E] [CompleteSpace F]

/-- A smooth injective map between manifolds with corners whose differentials are bijective and
which sends boundary points to boundary points is open. -/
theorem isOpenMap_of_mapsTo_boundary [LocallyCompactSpace P] [T2Space W] (hc : ContMDiff J I ∞ c)
    (hinj : Injective c) (hd : ∀ p, Bijective (mfderiv J I c p))
    (hb : MapsTo c (J.boundary P) (I.boundary W)) : IsOpenMap c := by
  have : IsManifold I 1 W := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 P := .of_le (n := ∞) (by simp)
  refine isOpenMap_iff_nhds_le.2 fun m s hs => ?_
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds hs
  have hm : m ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  -- a neighbourhood of the image point off the image of the rim of `K`
  have hT : IsClosed (c '' (K \ interior K)) :=
    ((hKc.diff isOpen_interior).image hc.continuous).isClosed
  have hmT : c m ∉ c '' (K \ interior K) := by
    rintro ⟨k, hk, hkm⟩
    exact hk.2 (hinj hkm ▸ hm)
  obtain ⟨B, hBo, hmB, hBT, hBc⟩ :=
    exists_isOpen_isPreconnected_inter_interior (I := I) (c m) (hT.isOpen_compl.mem_nhds hmT)
  have hA : IsClosed (c '' K) := (hKc.image hc.continuous).isClosed
  -- the image of the interior points is open
  have hlocal : ∀ k ∈ J.interior P, 𝓝 (c k) ≤ map c (𝓝 k) := by
    intro k hk
    obtain ⟨Φ, hkΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hk
      (Eventually.of_forall fun y => hc y) (hd k)
    rw [Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hkΦ) hΦ), hΦ hkΦ]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hkΦ).ge
  have hu : IsOpen (c '' (interior K ∩ J.interior P)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hlocal k hk.2 (image_mem_map
      ((isOpen_interior.inter (J.isOpen_interior (n := 1) one_ne_zero)).mem_nhds hk))
  have hsub : B ∩ I.interior W ⊆ c '' K := by
    by_contra hcon
    obtain ⟨q, hq, hqA⟩ := not_subset.1 hcon
    obtain ⟨k, hkO, hki⟩ := (J.dense_interior (M := P)).inter_open_nonempty
      (interior K ∩ c ⁻¹' B) (isOpen_interior.inter (hBo.preimage hc.continuous)) ⟨m, hm, hmB⟩
    have hcki : I.IsInteriorPoint (c k) :=
      ((hc k).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hd k).2 hki
    have hcov : B ∩ I.interior W ⊆ c '' (interior K ∩ J.interior P) ∪ (c '' K)ᶜ := by
      intro y hy
      by_cases hyA : y ∈ c '' K
      · obtain ⟨k', hk', rfl⟩ := hyA
        refine Or.inl (mem_image_of_mem c ⟨?_, ?_⟩)
        · by_contra hcon'
          exact hBT hy.1 (mem_image_of_mem c ⟨hk', hcon'⟩)
        · refine (J.isInteriorPoint_iff_not_isBoundaryPoint k').2 fun hkb => ?_
          exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hy.2 (hb hkb)
      · exact Or.inr hyA
    obtain ⟨_, -, ⟨k', hk', rfl⟩, hz⟩ := hBc _ _ hu hA.isOpen_compl hcov
      ⟨c k, ⟨hkO.2, hcki⟩, mem_image_of_mem c ⟨hkO.1, hki⟩⟩ ⟨q, hq, hqA⟩
    exact hz (mem_image_of_mem c (interior_subset hk'.1))
  refine mem_of_superset (hBo.mem_nhds hmB) fun y hy => ?_
  have hyA : y ∈ c '' K := by
    rw [← hA.closure_eq]
    exact closure_mono hsub ((I.dense_interior (M := W)).open_subset_closure_inter hBo hy)
  obtain ⟨k, hk, rfl⟩ := hyA
  exact hKs hk

/-- **The inverse function theorem with corners.**  A smooth injective map between manifolds with
corners whose differentials are bijective and which sends boundary points to boundary points is a
local diffeomorphism. -/
theorem isLocalDiffeomorph_of_mapsTo_boundary [LocallyCompactSpace P] [T2Space W]
    (hc : ContMDiff J I ∞ c) (hinj : Injective c) (hd : ∀ p, Bijective (mfderiv J I c p))
    (hb : MapsTo c (J.boundary P) (I.boundary W)) : IsLocalDiffeomorph J I ∞ c :=
  Manifold.isLocalDiffeomorph_of_isOpenEmbedding hc
    (.of_continuous_injective_isOpenMap hc.continuous hinj
      (isOpenMap_of_mapsTo_boundary hc hinj hd hb)) hd

end Checks

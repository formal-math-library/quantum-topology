import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.ComplementaryLemmas.CuspEnds.ConnectedFilter
import Canon.Lemmas.DefectTQFT.AGS.EmbeddingEnds
import Canon.Lemmas.Surface.DiscPlane
import Canon.Lemmas.Topology.PuncturedPreconnected
import Mathlib.Topology.Separation.Connected

/-!
# Discs in disjoint planes

Finitely many disjoint closed discs in a surface lie in disjoint open planes, each the unit disc of
its plane.  In a space with finitely many points added a closed disc without its centre, closed in
the space, becomes a closed disc around one of the points.

## Main results

* `DefectTQFT.AGS.exists_disjoint_planes`: the planes.
* `DefectTQFT.AGS.IsPlaquette.exists_disc`: a plaquette in the closed surface.
-/

open Set Filter Metric Topology Function

noncomputable section

namespace DefectTQFT.AGS

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A closed disc of a surface is the unit disc of a plane in a given neighbourhood. -/
theorem exists_plane_of_disc [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {f : EuclideanSpace ℝ (Fin 2) → X}
    (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) {W : Set X}
    (hW : IsOpen W) (hfW : f '' closedBall 0 1 ⊆ W) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → X, IsOpenEmbedding d ∧ EqOn d f (closedBall 0 1) ∧
      range d ⊆ W := by
  let L := Complex.orthonormalBasisOneI.repr
  have hL : MapsTo L (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rwa [mem_closedBall_zero_iff, L.norm_map, ← mem_closedBall_zero_iff]
  obtain ⟨d, hd, hdf, hdW⟩ := Surface.exists_isOpenEmbedding_eqOn_disc (f := f ∘ L)
    (fun x => ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      L.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩)
    (hf.comp L.continuous.continuousOn hL) (hi.comp L.injective.injOn hL) hW
    ((image_comp _ _ _).trans_subset ((image_mono hL.image_subset).trans hfW))
  refine ⟨d ∘ L.symm, hd.comp L.symm.toHomeomorph.isOpenEmbedding, fun v hv => ?_,
    (range_comp_subset_range _ d).trans hdW⟩
  rw [comp_apply, hdf (by rwa [mem_closedBall_zero_iff, L.symm.norm_map,
    ← mem_closedBall_zero_iff]), comp_apply, L.apply_symm_apply]

/-- **Disjoint closed discs lie in disjoint planes.** -/
theorem exists_disjoint_planes [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {ι : Type*} [Finite ι] {f : ι → EuclideanSpace ℝ (Fin 2) → X}
    (hf : ∀ i, ContinuousOn (f i) (closedBall 0 1)) (hi : ∀ i, InjOn (f i) (closedBall 0 1))
    (hd : Pairwise (Disjoint on fun i => f i '' closedBall 0 1)) :
    ∃ d : ι → EuclideanSpace ℝ (Fin 2) → X, (∀ i, IsOpenEmbedding (d i)) ∧
      (∀ i, EqOn (d i) (f i) (closedBall 0 1)) ∧ Pairwise (Disjoint on fun i => range (d i)) := by
  have hK : ∀ i, IsCompact (f i '' closedBall 0 1) := fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn (hf i)
  have hsep : ∀ i j : ι, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ f i '' closedBall 0 1 ⊆ A ∧
      f j '' closedBall 0 1 ⊆ B ∧ (i ≠ j → Disjoint A B) := fun i j => by
    by_cases h : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h' => absurd h h'⟩
    · obtain ⟨A, B, hA, hB, hiA, hjB, hAB⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd h)
      exact ⟨A, B, hA, hB, hiA, hjB, fun _ => hAB⟩
  choose A B hA hB hiA hjB hAB using hsep
  choose d hd hde hdU using fun i => exists_plane_of_disc (hf i) (hi i)
    (isOpen_iInter_of_finite fun j => (hA i j).inter (hB j i))
    (subset_iInter fun j => subset_inter (hiA i j) (hjB j i))
  refine ⟨d, hd, hde, fun i j hij => (hAB i j hij).mono ?_ ?_⟩
  · exact (hdU i).trans ((iInter_subset _ j).trans inter_subset_left)
  · exact (hdU j).trans ((iInter_subset _ i).trans inter_subset_right)

/-- The closed disc without its centre. -/
abbrev PuncturedDisc : Type := ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0})

theorem zero_mem_closure_puncturedDisc :
    0 ∈ closure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) :=
  closure_mono (sdiff_subset_sdiff_left ball_subset_closedBall)
    ((dense_compl_singleton _).open_subset_closure_inter isOpen_ball (mem_ball_self one_pos))

omit [T2Space X] in
/-- An injective map of the punctured disc with a limit at the centre extends. -/
theorem exists_disc_extension {F : PuncturedDisc → X} (hF : Continuous F) (hi : Injective F) {p : X}
    (hp : p ∉ range F) (hlim : Tendsto F (comap Subtype.val (𝓝 0)) (𝓝 p)) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → X, ContinuousOn f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ f 0 = p ∧ ∀ v : PuncturedDisc, f v = F v := by
  classical
  obtain ⟨f, hf0, hfF⟩ : ∃ f : EuclideanSpace ℝ (Fin 2) → X, f 0 = p ∧
      ∀ v : PuncturedDisc, f v = F v :=
    ⟨fun v => if hv : v ∈ closedBall 0 1 \ {0} then F ⟨v, hv⟩ else p, dif_neg fun h => h.2 rfl,
      fun v => dif_pos v.2⟩
  refine ⟨f, fun v hv => ?_, fun v hv w hw hvw => ?_, hf0, hfF⟩
  · have h1 : 𝓝[closedBall 0 1 \ {0}] v = map Subtype.val (comap (Subtype.val : PuncturedDisc → _)
        (𝓝 v)) := by rw [map_comap, Subtype.range_coe, nhdsWithin]
    rw [← continuousWithinAt_sdiff_singleton (y := 0), ContinuousWithinAt, h1, tendsto_map'_iff]
    refine Tendsto.congr (fun w => (hfF w).symm) ?_
    by_cases h0 : v = 0
    · rwa [h0, hf0]
    · rw [← nhds_subtype _ (⟨v, hv, h0⟩ : PuncturedDisc), hfF ⟨v, hv, h0⟩]
      exact hF.tendsto _
  · by_cases h0 : v = 0 <;> by_cases h1 : w = 0
    · rw [h0, h1]
    · exact absurd ⟨_, (hfF ⟨w, hw, h1⟩).symm.trans (hvw.symm.trans (h0 ▸ hf0))⟩ hp
    · exact absurd ⟨_, (hfF ⟨v, hv, h0⟩).symm.trans (hvw.trans (h1 ▸ hf0))⟩ hp
    · exact congrArg Subtype.val
        (hi ((hfF ⟨v, hv, h0⟩).symm.trans (hvw.trans (hfF ⟨w, hw, h1⟩))))

/-- A punctured disc that is closed in a space with finitely many points missing has one of them as
its limit at the centre. -/
theorem exists_limit_puncturedDisc [CompactSpace X] {S : Type*} [TopologicalSpace S]
    {j : S → X} (hj : IsOpenEmbedding j) (hfin : (range j)ᶜ.Finite) {K : Set S} (hK : IsClosed K)
    (h : K ≃ₜ PuncturedDisc) :
    ∃ p ∉ range j, Tendsto (fun v => j (h.symm v)) (comap Subtype.val (𝓝 0)) (𝓝 p) := by
  have := mem_closure_iff_comap_neBot.1 zero_mem_closure_puncturedDisc
  have hc : IsClosedEmbedding fun v => (⟨j (h.symm v), not_not.2 ⟨_, rfl⟩⟩ : ↥(range j)ᶜᶜ) :=
    ((hj.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)).isClosedEmbedding.comp
      hK.isClosedEmbedding_subtypeVal).comp h.symm.isClosedEmbedding
  refine ComplementaryLemmas.CuspEnds.exists_tendsto_nhds hfin (fun s hs => ?_) hc.continuous
    (hc.tendsto_cocompact.mono_left fun s hs => ?_)
  · obtain ⟨V, hV, hVs⟩ := hs
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (ball_mem_nhds 0 one_pos))
    refine ⟨Subtype.val ⁻¹' ball 0 r, preimage_mem_comap (ball_mem_nhds 0 hr),
      (preimage_mono fun v hv => (hrV hv).1).trans hVs, ?_⟩
    have h1 : (closedBall 0 1 \ {0}) ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) r = ball 0 r \ {0} := by
      rw [inter_comm, ← inter_sdiff_assoc, inter_eq_left.2 fun v hv =>
        ball_subset_closedBall (hrV hv).2]
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, h1]
    exact Metric.isPreconnected_ball_diff_center
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _
  · obtain ⟨T, hT, hTs⟩ := mem_cocompact.1 hs
    exact mem_of_superset (preimage_mem_comap
      ((hT.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds fun ⟨v, _, hv⟩ => v.2.2 hv))
      fun v hv => hTs fun hv' => hv (mem_image_of_mem _ hv')

/-- **A plaquette in the closed surface.**  When finitely many points are added to a surface, a
closed subset that is a plaquette is a closed disc, or one without its centre, a missing point. -/
theorem IsPlaquette.exists_disc [CompactSpace X] {S : Type*} [TopologicalSpace S] {j : S → X}
    (hj : IsOpenEmbedding j) (hfin : (range j)ᶜ.Finite) {K : Set S} (hK : IsClosed K)
    (h : IsPlaquette K) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → X, ContinuousOn f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ (f '' closedBall 0 1) ∩ range j = j '' K ∧
      (f '' closedBall 0 1) \ range j ⊆ {f 0} := by
  rcases h with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · let f := Function.extend Subtype.val
      (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => j (h.symm v)) fun _ =>
        j (h.symm ⟨0, mem_closedBall_self zero_le_one⟩)
    have hf : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f v = j (h.symm v) :=
      Subtype.val_injective.extend_apply _ _
    have himage : f '' closedBall 0 1 = j '' K := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨h.symm ⟨v, hv⟩, (h.symm ⟨v, hv⟩).2, (hf ⟨v, hv⟩).symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨h ⟨s, hs⟩, (h ⟨s, hs⟩).2, (hf _).trans (by rw [h.symm_apply_apply])⟩
    refine ⟨f, continuousOn_iff_continuous_domRestrict.2 ((hj.continuous.comp
      (continuous_subtype_val.comp h.symm.continuous)).congr fun v => (hf v).symm),
      fun v hv w hw hvw => ?_, ?_, ?_⟩
    · exact congrArg Subtype.val (h.symm.injective (Subtype.ext (hj.injective
        ((hf ⟨v, hv⟩).symm.trans (hvw.trans (hf ⟨w, hw⟩))))))
    · rw [himage, inter_eq_left]
      exact image_subset_range _ _
    · rw [himage]
      exact fun y hy => absurd (image_subset_range _ _ hy.1) hy.2
  · obtain ⟨p, hp, hlim⟩ := exists_limit_puncturedDisc hj hfin hK h
    obtain ⟨f, hf, hfi, hf0, hfF⟩ := exists_disc_extension (F := fun v => j (h.symm v))
      (hj.continuous.comp (continuous_subtype_val.comp h.symm.continuous))
      (fun v w hvw => h.symm.injective (Subtype.ext (hj.injective hvw)))
      (fun ⟨v, hv⟩ => hp ⟨_, hv⟩) hlim
    refine ⟨f, hf, hfi, ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hy⟩
        have h0 : v ≠ 0 := fun h0 => hp (hf0 ▸ h0 ▸ hy)
        exact ⟨h.symm ⟨v, hv, h0⟩, (h.symm ⟨v, hv, h0⟩).2, (hfF ⟨v, hv, h0⟩).symm⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨h ⟨s, hs⟩, (h ⟨s, hs⟩).2.1, (hfF _).trans (by rw [h.symm_apply_apply])⟩, s, rfl⟩
    · rintro _ ⟨⟨v, hv, rfl⟩, hy⟩
      by_cases h0 : v = 0
      · rw [h0]
        rfl
      · exact absurd ⟨_, (hfF ⟨v, hv, h0⟩).symm⟩ hy

end DefectTQFT.AGS

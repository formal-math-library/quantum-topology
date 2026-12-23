/-
The sides and the rim vertices of a simplicial cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.MarkedCut

/-!
# Sides of simplicial cuts

Sides that are unions of edges are closed and locally connected, and so are the sides after a
simplicial cut; for a full cusp part the patterned part is the union of the boundary simplices
outside it and locally connected, too. The sides after a cut: the old ones are pulled back, and a piece of the rim in the cusp part is a union
of edges as the surface and the cusp part are full. A vertex of the new graph over the rim is old
and patterned as soon as the graph reaches the rim inside the cusp part only on sides.

## Main results

* `Manifold3.Pattern.locallyConnectedSpace_sides`: sides of edges are locally connected.
* `Manifold3.Pattern.locallyConnectedSpace_patterned`: the patterned part beside a full cusp part.
* `Manifold3.Pattern.vertices_old_rim_of_frontier`: the vertices over the rim.
-/

noncomputable section

open Set Geometry TopManifold Filter
open scoped Topology

namespace Manifold3.Pattern

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ E'} {q : E' →ₗ[ℝ] E}
  {S cusp sides G : Set E} {A B : Set E'} {T : Set (Finset E)}
  {left : Set ((unitInterval → E) × (unitInterval → E))}
  {left' : Set ((unitInterval → E') × (unitInterval → E'))}

/-- A union of finitely many hulls of finite sets is locally connected. -/
theorem locallyConnectedSpace_biUnion_convexHull {𝒯 : Set (Finset E)} (h : 𝒯.Finite) :
    LocallyConnectedSpace (⋃ t ∈ 𝒯, convexHull ℝ (t : Set E) : Set E) := by
  set G := ⋃ t ∈ 𝒯, convexHull ℝ (t : Set E)
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x U hU => ?_
  obtain ⟨U', hU', hsub⟩ := mem_nhds_subtype G x U |>.1 hU
  have hfar : IsClosed (⋃ t ∈ {t ∈ 𝒯 | (x : E) ∉ convexHull ℝ (t : Set E)},
      convexHull ℝ (t : Set E)) :=
    (h.sep _).isClosed_biUnion fun t _ => t.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU' (hfar.isOpen_compl.mem_nhds
    (show (x : E) ∈ _ᶜ from fun hx => by
      obtain ⟨t, ⟨-, ht⟩, hxt⟩ := mem_iUnion₂.1 hx
      exact ht hxt)))
  refine ⟨Subtype.val ⁻¹' Metric.ball (x : E) ε,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε), ?_,
    fun y hy => hsub (hball hy).1⟩
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rw [Subtype.image_preimage_coe]
  refine isPreconnected_of_forall (x : E) fun y hy => ?_
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy.1
  have hxt : (x : E) ∈ convexHull ℝ (t : Set E) := by
    by_contra hxt
    exact (hball hy.2).2 (mem_biUnion (x := t) ⟨ht, hxt⟩ hyt)
  exact ⟨convexHull ℝ (t : Set E) ∩ Metric.ball (x : E) ε,
    fun z hz => ⟨mem_biUnion ht hz.1, hz.2⟩, ⟨hxt, Metric.mem_ball_self hε⟩, ⟨hyt, hy.2⟩,
    ((convex_convexHull ℝ _).inter (convex_ball _ _)).isPreconnected⟩

/-- Sides made of edges are locally connected. -/
theorem locallyConnectedSpace_sides (hK : K.faces.Finite) (hs : IsEdgeUnion K sides) :
    LocallyConnectedSpace (complexMarking K cusp sides G left).sides := by
  have := locallyConnectedSpace_biUnion_convexHull (E := E)
    (hK.sep fun s => s.card ≤ 2 ∧ convexHull ℝ (s : Set E) ⊆ sides)
  rw [hs] at this
  have himg : Subtype.val '' (Subtype.val ⁻¹' sides : Set K.space) = sides := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hs.subset_space]
  exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage (Subtype.val ⁻¹' sides)).trans
    (Homeomorph.setCongr himg)).locallyConnectedSpace

/-- The closure of the boundary outside a full cusp part is the union of the boundary simplices
outside it. -/
theorem closure_spaceBoundary_sdiff (hK : K.faces.Finite) (hbd : IsFullIn K (spaceBoundary K))
    (hcusp : IsFullIn K cusp) : closure (spaceBoundary K \ cusp) =
      ⋃ c ∈ {c ∈ K.faces | (c : Set E) ⊆ spaceBoundary K ∧ ¬ (c : Set E) ⊆ cusp},
        convexHull ℝ (c : Set E) := by
  refine Subset.antisymm (closure_minimal ?_ ((hK.sep _).isClosed_biUnion fun c _ =>
    c.finite_toSet.isClosed_convexHull ℝ)) (iUnion₂_subset fun c ⟨hc, hcb, hcc⟩ z hz => ?_)
  · rintro x ⟨hxb, hxc⟩
    obtain ⟨c, hc, hxo⟩ := Canon.exists_face_mem_openFace K (hbd.subset_space hxb)
    have hxh := Canon.openFace_subset_convexHull c hxo
    exact mem_biUnion (x := c) ⟨hc, hbd.subset_of_mem hc hxo hxb,
      fun h => hxc (hcusp.convexHull_subset hc h hxh)⟩ hxh
  · obtain ⟨o, w, hw, hw1, rfl⟩ := Canon.openFace_nonempty (K.nonempty_of_mem_faces hc)
    obtain ⟨v, hv, hv1, rfl⟩ := Finset.mem_convexHull'.1 hz
    have hmem : ∀ a ∈ Ioc (0 : ℝ) 1,
        ∑ i ∈ c, ((1 - a) * v i + a * w i) • i ∈ spaceBoundary K \ cusp := by
      intro a ha
      have ho : ∑ i ∈ c, ((1 - a) * v i + a * w i) • i ∈ Canon.openFace c :=
        ⟨fun i => (1 - a) * v i + a * w i, fun i hi => add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith [ha.2]) (hv i hi)) (mul_pos ha.1 (hw i hi)), by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv1, hw1]
          ring, rfl⟩
      exact ⟨hbd.convexHull_subset hc hcb (Canon.openFace_subset_convexHull c ho),
        fun h => hcc (hcusp.subset_of_mem hc ho h)⟩
    refine closure_mono (s := (fun a : ℝ => ∑ i ∈ c, ((1 - a) * v i + a * w i) • i) '' Ioc 0 1)
      (image_subset_iff.2 hmem) (image_closure_subset_closure_image (by fun_prop) ⟨0, ?_, by simp⟩)
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.2 zero_le_one

/-- **The patterned part beside a full cusp part is locally connected.** -/
theorem locallyConnectedSpace_patterned (hK : K.faces.Finite)
    (hbd : IsFullIn K (spaceBoundary K)) (hcusp : IsFullIn K cusp) :
    LocallyConnectedSpace (complexMarking K cusp sides G left).patterned := by
  have := locallyConnectedSpace_biUnion_convexHull (E := E)
    (hK.sep fun c => (c : Set E) ⊆ spaceBoundary K ∧ ¬ (c : Set E) ⊆ cusp)
  rw [← closure_spaceBoundary_sdiff hK hbd hcusp] at this
  have hsub : closure (spaceBoundary K \ cusp) ⊆ K.space := by
    rw [closure_spaceBoundary_sdiff hK hbd hcusp]
    exact iUnion₂_subset fun c hc => K.convexHull_subset_space hc.1
  have himg : Subtype.val '' (complexMarking K cusp sides G left).patterned =
      closure (spaceBoundary K \ cusp) := by
    rw [Marking.patterned, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_sdiff Subtype.val_injective]
    rw [show Subtype.val '' (complexMarking K cusp sides G left).cusp = K.space ∩ cusp from
      Subtype.image_preimage_coe _ _, show Subtype.val '' boundary 3 K.space = spaceBoundary K
      from rfl, ← sdiff_self_inter, ← inter_assoc,
      inter_eq_left.2 hbd.subset_space, sdiff_self_inter, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub]
  exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr himg)).locallyConnectedSpace

/-- A point of the boundary outside the cusp part, and any limit of such points, is patterned. -/
theorem mem_patterned_of_mem_closure {y : K.space}
    (hy : (y : E) ∈ closure (spaceBoundary K \ cusp)) :
    y ∈ (complexMarking K cusp sides G left).patterned := by
  rw [Marking.patterned, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    mem_preimage, image_sdiff Subtype.val_injective]
  have h : spaceBoundary K \ cusp ⊆
      Subtype.val '' boundary 3 K.space \ Subtype.val '' (complexMarking K cusp sides G left).cusp := by
    rintro z ⟨hz, hzc⟩
    exact ⟨hz, fun ⟨w, hw, hwz⟩ => hzc (hwz ▸ hw)⟩
  exact closure_mono h hy

/-- **The vertices over the rim are old and patterned, or on sides**, if the graph after the cut
reaches the rim within the cusp part only on sides or on the frontier of the cusp part. -/
theorem vertices_old_rim_of_frontier (hq : IsSimplicialSplitting K K' q S A B)
    (C : Canon.TwoSidedCut K.space) (hC : C.surface = Subtype.val ⁻¹' S)
    (hrim : S ∩ spaceBoundary K ⊆ G)
    (hfront : ∀ y ∈ cutTraces K' q S G T, q y ∈ S ∩ cusp →
      y ∈ cutSides K' q S cusp sides ∨ q y ∈ closure (spaceBoundary K \ cusp)) :
    (complexMarking K' (K'.space ∩ q ⁻¹' cusp) (cutSides K' q S cusp sides)
        (cutTraces K' q S G T) left').vertices ∩
        hq.mapsTo.restrict ⁻¹' (C.surface ∩ boundary 3 K.space) ⊆
      hq.mapsTo.restrict ⁻¹' ((complexMarking K cusp sides G left).vertices ∩
        (complexMarking K cusp sides G left).patterned) ∪
        (complexMarking K' (K'.space ∩ q ⁻¹' cusp) (cutSides K' q S cusp sides)
          (cutTraces K' q S G T) left').sides := by
  rintro y ⟨⟨hyG, hyv⟩, hyS, hyb⟩
  rw [hC] at hyS
  have hS : q (y : E') ∈ S := hyS
  have hb : q (y : E') ∈ spaceBoundary K := ⟨_, hyb, rfl⟩
  have hv : (⟨q (y : E'), hq.mapsTo y.2⟩ : K.space) ∈ (complexMarking K cusp sides G left).vertices :=
    show q (y : E') ∈ G ∧ {q (y : E')} ∈ K.faces from
      ⟨hrim ⟨hS, hb⟩, hq.singleton_image_mem_faces hyv⟩
  by_cases hc : q (y : E') ∈ cusp
  · rcases hfront y hyG ⟨hS, hc⟩ with h | h
    · exact .inr h
    · exact .inl ⟨hv, mem_patterned_of_mem_closure h⟩
  · exact .inl ⟨hv, mem_patterned_of_mem_closure (subset_closure ⟨hb, hc⟩)⟩

end Manifold3.Pattern

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Validity

/-!
# Two decorated bordisms united along their common end

If renamings of the vertices of two bordisms agree on their common end and identify nothing
else, the union of the renamed complexes is a decorated bordism between the outer ends.

## Main results

* `DefectTQFT.Prebordism.meetAlong_union`: the renamed complexes meet along the common end.
* `DefectTQFT.Prebordism.isDecorated_of_union`: their union is a decorated bordism.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M N P : DefectObj D} {W : Prebordism M N}
  {V : Prebordism N P} {U : Prebordism M P} {r r' : ℕ → ℕ}

/-- The renamed common end is injective. -/
theorem injOn_union_mid (hW : W.HasEnds) (hr : Set.InjOn r W.complex.vertices) :
    Set.InjOn (r ∘ W.outMap) N.complex.vertices :=
  hr.comp hW.injOn_out fun _ hv => outMap_mem_vertices hW hv

/-- Two renamed bordisms that share only the common end meet along it. -/
theorem meetAlong_union (hW : W.HasEnds) (hV : V.HasEnds)
    (hr : Set.InjOn r W.complex.vertices) (hr' : Set.InjOn r' V.complex.vertices)
    (hmid : ∀ v ∈ N.complex.vertices, r (W.outMap v) = r' (V.inMap v))
    (hcap : ∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s) :
    MeetAlong (W.complex.map r) (V.complex.map r') N.complex.faces (r ∘ W.outMap) := by
  refine meetAlong_of_end fun s hsW hsV => ?_
  obtain ⟨t, ht, rfl⟩ := hcap s hsW hsV
  refine ⟨t, ht, rfl, (injOn_union_mid hW hr).mono (coe_subset_vertices ht), ?_, ?_⟩
  · rw [← image_image, label_map_image hr (subset_vertexFinset (image_out_mem_faces hW ht))]
    exact hW.label_out t ht
  · rw [show t.image (r ∘ W.outMap) = (t.image V.inMap).image r' by
        rw [image_image]; exact image_congr fun v hv => hmid v (mem_vertices_of_mem ht hv),
      label_map_image hr' (subset_vertexFinset (image_in_mem_faces hV ht))]
    exact hV.label_in t ht

/-- A vertex that the two renamed bordisms share is one of the common end. -/
theorem exists_mid_of_eq (hcap : ∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s)
    {u : ℕ} (hW : u ∈ (W.complex.map r).vertices) (hV : u ∈ (V.complex.map r').vertices) :
    ∃ v ∈ N.complex.vertices, r (W.outMap v) = u := by
  obtain ⟨t, ht, hts⟩ := hcap {u} hW hV
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces ht
  exact ⟨v, mem_vertices_of_mem ht hv,
    mem_singleton.1 (hts ▸ mem_image_of_mem (r ∘ W.outMap) hv)⟩

/-- Two decorated bordisms united along their common end are one. -/
theorem isDecorated_of_union (hW : W.IsDecorated) (hV : V.IsDecorated)
    (hr : Set.InjOn r W.complex.vertices) (hr' : Set.InjOn r' V.complex.vertices)
    (hmid : ∀ v ∈ N.complex.vertices, r (W.outMap v) = r' (V.inMap v))
    (hcap : ∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s)
    (hc : U.complex = (W.complex.map r).union (V.complex.map r'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap v = r (W.inMap v))
    (ho : ∀ v ∈ P.complex.vertices, U.outMap v = r' (V.outMap v)) : U.IsDecorated := by
  have hW' := hW.toHasEnds
  have hV' := hV.toHasEnds
  have meet := meetAlong_union hW' hV' hr hr' hmid hcap
  have sA : Sub (W.complex.map r) U.complex := hc ▸ Sub.union_left _ _
  have sB : Sub (V.complex.map r') U.complex := hc ▸ Sub.union_right meet.label_eq meet.orient_eq
  have hrA : ∀ a ∈ W.complex.vertices, r a ∈ (W.complex.map r).vertices := fun a ha =>
    (vertices_map hr).ge ⟨a, ha, rfl⟩
  have hrB : ∀ a ∈ V.complex.vertices, r' a ∈ (V.complex.map r').vertices := fun a ha =>
    (vertices_map hr').ge ⟨a, ha, rfl⟩
  have hA : ∀ a ∈ W.complex.vertices, a ∉ W.outMap '' N.complex.vertices →
      r a ∉ (V.complex.map r').vertices := fun a ha hao h => by
    obtain ⟨v, hv, he⟩ := exists_mid_of_eq hcap (hrA a ha) h
    exact hao ⟨v, hv, hr (outMap_mem_vertices hW' hv) ha he⟩
  have hB : ∀ a ∈ V.complex.vertices, a ∉ V.inMap '' N.complex.vertices →
      r' a ∉ (W.complex.map r).vertices := fun a ha hai h => by
    obtain ⟨v, hv, he⟩ := exists_mid_of_eq hcap h (hrB a ha)
    exact hai ⟨v, hv, hr' (inMap_mem_vertices hV' hv) ha ((hmid v hv).symm.trans he)⟩
  have lA : ∀ a ∈ W.complex.vertices, a ∉ W.outMap '' N.complex.vertices →
      U.complex.link (r a) = (W.complex.link a).map r := fun a ha hao => by
    rw [hc, link_union_left_of_notMem (hA a ha hao)]
    exact link_map hr ha
  have lB : ∀ a ∈ V.complex.vertices, a ∉ V.inMap '' N.complex.vertices →
      U.complex.link (r' a) = (V.complex.link a).map r' := fun a ha hai => by
    rw [hc, link_union_right_of_notMem (hB a ha hai)]
    exact link_map hr' ha
  have hinE : ∀ v ∈ M.complex.vertices, W.inMap v ∉ W.outMap '' N.complex.vertices :=
    fun v hv => Set.disjoint_left.1 hW'.disjoint_ends ⟨v, hv, rfl⟩
  have houtE : ∀ v ∈ P.complex.vertices, V.outMap v ∉ V.inMap '' N.complex.vertices :=
    fun v hv => Set.disjoint_right.1 hV'.disjoint_ends ⟨v, hv, rfl⟩
  refine
    { injOn_in := fun a ha b hb h => ?_
      injOn_out := fun a ha b hb h => ?_
      label_in := fun s hs => ?_
      label_out := fun s hs => ?_
      disjoint_ends := ?_
      isModelled := fun u hu hui huo => ?_
      cone_in := fun v hv => ?_
      cone_out := fun v hv => ?_ }
  · rw [hi a ha, hi b hb] at h
    exact hW'.injOn_in ha hb (hr (inMap_mem_vertices hW' ha) (inMap_mem_vertices hW' hb) h)
  · rw [ho a ha, ho b hb] at h
    exact hV'.injOn_out ha hb (hr' (outMap_mem_vertices hV' ha) (outMap_mem_vertices hV' hb) h)
  · have hsW := image_in_mem_faces hW' hs
    rw [image_congr fun v hv => hi v (mem_vertices_of_mem hs hv)]
    show U.complex.label (s.image (r ∘ W.inMap)) = _
    rw [← image_image, sA.label_eq _ ((mem_faces_map hr).2 ⟨_, hsW, rfl⟩),
      label_map_image hr (subset_vertexFinset hsW), hW'.label_in s hs]
  · have hsV := image_out_mem_faces hV' hs
    rw [image_congr fun v hv => ho v (mem_vertices_of_mem hs hv)]
    show U.complex.label (s.image (r' ∘ V.outMap)) = _
    rw [← image_image, sB.label_eq _ ((mem_faces_map hr').2 ⟨_, hsV, rfl⟩),
      label_map_image hr' (subset_vertexFinset hsV), hV'.label_out s hs]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    rw [hi a ha, ho b hb] at he
    exact hA _ (inMap_mem_vertices hW' ha) (hinE a ha)
      (he ▸ hrB _ (outMap_mem_vertices hV' hb))
  · have interface : ∀ v ∈ N.complex.vertices,
        IsModelledAt D.adjacency U.complex (r (W.outMap v)) := fun v hv => by
      have hlab : U.complex.label {r (W.outMap v)} = N.complex.label {v} := by
        have h := image_out_mem_faces hW' (s := {v}) hv
        rw [← image_singleton r, ← image_singleton W.outMap,
          sA.label_eq _ ((mem_faces_map hr).2 ⟨_, h, rfl⟩),
          label_map_image hr (subset_vertexFinset h)]
        exact hW'.label_out _ hv
      have e₁ := (hV.cone_in v hv).map (hr'.mono vertices_link_subset)
      rw [← link_map hr' (inMap_mem_vertices hV' hv), ← hmid v hv] at e₁
      obtain ⟨a₁, ha₁⟩ := e₁
      have e₁' : EquivalentRel (N.complex.link v).faces
          ((V.complex.map r').link (r (W.outMap v)), r ∘ W.outMap)
          (N.complex.endCone v (-1), (· + 1)) :=
        ⟨a₁, ha₁.congr (fun s hs w hw => (hmid w
          (vertices_link_subset (mem_vertices_of_mem hs hw))).symm) fun _ _ _ _ => rfl⟩
      have e₂ := (hW.cone_out v hv).map (hr.mono vertices_link_subset)
      rw [← link_map hr (outMap_mem_vertices hW' hv)] at e₂
      refine isModelledAt_of_link_cones hv _ _ hlab _ _ (sB.link _) (sA.link _) ?_ _
        (fun s hs₁ hs₂ => exists_link_of_meet meet (injOn_union_mid hW' hr) hv hs₂ hs₁) e₁' e₂
      rw [hc, link_union, faces_union, Set.union_comm]
    rw [hc, vertices_union] at hu
    rcases hu with h | h
    · obtain ⟨a, ha, rfl⟩ := (vertices_map hr).subset h
      by_cases hao : a ∈ W.outMap '' N.complex.vertices
      · obtain ⟨v, hv, rfl⟩ := hao
        exact interface v hv
      · exact ((hW.isModelled a ha (fun ⟨v, hv, he⟩ => hui ⟨v, hv, he ▸ hi v hv⟩) hao).map
          hr ha).of_sub sA h ((lA a ha hao).trans (link_map hr ha).symm)
    · obtain ⟨a, ha, rfl⟩ := (vertices_map hr').subset h
      by_cases hai : a ∈ V.inMap '' N.complex.vertices
      · obtain ⟨v, hv, rfl⟩ := hai
        exact hmid v hv ▸ interface v hv
      · exact ((hV.isModelled a ha hai (fun ⟨v, hv, he⟩ => huo ⟨v, hv, he ▸ ho v hv⟩)).map
          hr' ha).of_sub sB h ((lB a ha hai).trans (link_map hr' ha).symm)
  · obtain ⟨e, he⟩ := (hW.cone_in v hv).map (hr.mono vertices_link_subset)
    rw [hi v hv, lA _ (inMap_mem_vertices hW' hv) (hinE v hv)]
    exact ⟨e, he.congr (fun s hs w hw =>
      (hi w (vertices_link_subset (mem_vertices_of_mem hs hw))).symm) fun _ _ _ _ => rfl⟩
  · obtain ⟨e, he⟩ := (hV.cone_out v hv).map (hr'.mono vertices_link_subset)
    rw [ho v hv, lB _ (outMap_mem_vertices hV' hv) (houtE v hv)]
    exact ⟨e, he.congr (fun s hs w hw =>
      (ho w (vertices_link_subset (mem_vertices_of_mem hs hw))).symm) fun _ _ _ _ => rfl⟩

end Prebordism

end DefectTQFT

end

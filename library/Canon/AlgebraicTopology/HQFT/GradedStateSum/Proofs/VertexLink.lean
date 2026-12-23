/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Completion
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexReplace

/-!
# The links of the interior vertices of a filling

The link of a vertex of a triangulated three-manifold off the boundary is a closed connected
surface of Euler characteristic two.  A vertex of a filling outside the bases is off the
boundary, so its link in the ghost completion is such a sphere.

## Main results

* `TriangulationB.isSphereTriangles_link_of_notMem_boundary`: the link of an interior vertex.
* `HQFT.StateSum.Filling.isSphereTriangles_vertexLink`: the link in the ghost completion.
-/

open Canon PreAbstractSimplicialComplex
open Canon.Pachner (IsSphereTriangles edgesOf vertsOf mem_edgesOf mem_vertsOf)
open scoped Manifold

universe u v'

noncomputable section

namespace Canon.Pachner

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {L : Finset (Finset α)} (f : α ↪ β)

/-- The edges of renamed triangles are the renamed edges. -/
theorem edgesOf_image_map :
    edgesOf (L.image (Finset.map f)) = (edgesOf L).image (Finset.map f) := by
  ext e
  simp only [mem_edgesOf, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, he, hc⟩
    obtain ⟨e', he', rfl⟩ := Finset.subset_map_iff.1 he
    exact ⟨e', ⟨t, ht, he', by rwa [Finset.card_map] at hc⟩, rfl⟩
  · rintro ⟨e', ⟨t, ht, he', hc⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, Finset.map_subset_map.2 he', by rwa [Finset.card_map]⟩

/-- The vertices of renamed triangles are the renamed vertices. -/
theorem vertsOf_image_map : vertsOf (L.image (Finset.map f)) = (vertsOf L).map f := by
  ext a
  simp only [mem_vertsOf, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, ha⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, ⟨t, ht, hb⟩, rfl⟩
  · rintro ⟨b, ⟨t, ht, hb⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, Finset.mem_map_of_mem f hb⟩

/-- Being a sphere of triangles does not depend on the names of the vertices. -/
theorem isSphereTriangles_image_map_iff :
    IsSphereTriangles (L.image (Finset.map f)) ↔ IsSphereTriangles L := by
  have hdeg : ∀ e, ((L.image (Finset.map f)).filter fun t => e.map f ⊆ t).card =
      (L.filter fun t => e ⊆ t).card := fun e => by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Finset.map_injective f)]
    simp only [Finset.map_subset_map]
  have hinter : ∀ p q : Finset α, (p.map f ∩ q.map f).card = (p ∩ q).card := fun p q => by
    rw [← Finset.map_inter, Finset.card_map]
  have heuler : ((vertsOf (L.image (Finset.map f))).card : ℤ) -
      (edgesOf (L.image (Finset.map f))).card + (L.image (Finset.map f)).card =
        ((vertsOf L).card : ℤ) - (edgesOf L).card + L.card := by
    rw [edgesOf_image_map, vertsOf_image_map, Finset.card_map,
      Finset.card_image_of_injective _ (Finset.map_injective f),
      Finset.card_image_of_injective _ (Finset.map_injective f)]
  refine ⟨fun h => ⟨fun t ht => ?_, fun e he => ?_, fun s hs t ht => ?_, heuler ▸ h.euler⟩,
    fun h => ⟨?_, ?_, ?_, heuler.trans h.euler⟩⟩
  · rw [← Finset.card_map f]
    exact h.card_eq _ (Finset.mem_image_of_mem _ ht)
  · rw [← hdeg]
    exact h.edge _ (by rw [edgesOf_image_map]; exact Finset.mem_image_of_mem _ he)
  · have key : ∀ q, Relation.ReflTransGen (fun p q => p ∈ L.image (Finset.map f) ∧
        q ∈ L.image (Finset.map f) ∧ (p ∩ q).card = 2) (s.map f) q →
        ∀ q', q'.map f = q →
          Relation.ReflTransGen (fun p q => p ∈ L ∧ q ∈ L ∧ (p ∩ q).card = 2) s q' := by
      intro q hq
      induction hq with
      | refl =>
        intro q' hq'
        rw [Finset.map_injective f hq']
      | @tail p q _ hpq ih =>
        rintro q' rfl
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hpq.1
        obtain ⟨q'', hq'', hqq⟩ := Finset.mem_image.1 hpq.2.1
        exact (ih p' rfl).tail ⟨hp', Finset.map_injective f hqq ▸ hq'', by rw [← hinter, hpq.2.2]⟩
    exact key _ (h.connected _ (Finset.mem_image_of_mem _ hs) _ (Finset.mem_image_of_mem _ ht))
      t rfl
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    rw [Finset.card_map]
    exact h.card_eq t ht
  · simp only [edgesOf_image_map, Finset.mem_image]
    rintro _ ⟨e, he, rfl⟩
    rw [hdeg]
    exact h.edge e he
  · simp only [Finset.mem_image]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact Relation.ReflTransGen.lift (Finset.map f) (fun p q hpq =>
      ⟨⟨p, hpq.1, rfl⟩, ⟨q, hpq.2.1, rfl⟩, (hinter p q).trans hpq.2.2⟩) _ _ (h.connected s hs t ht)

/-- A closed connected surface of Euler characteristic two is a sphere of triangles. -/
theorem isSphereTriangles_of_isSurface (hS : TriangleSurface.IsSurface L)
    (hT : TriangleSurface.IsConnected L) (hb : TriangleSurface.boundary L = ∅)
    (hχ : TriangleSurface.eulerChar L = 2) : IsSphereTriangles L where
  card_eq := hS.card_eq
  edge e he := by
    have h1 : TriangleSurface.degree L e ≠ 1 := fun h =>
      Finset.notMem_empty e (hb ▸ Finset.mem_filter.2 ⟨he, h⟩)
    have h2 := hS.degree_le e he
    obtain ⟨t, ht, het, -⟩ := mem_edgesOf.1 he
    have h3 : 0 < TriangleSurface.degree L e :=
      Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, het⟩⟩
    change TriangleSurface.degree L e = 2
    omega
  connected s hs t ht := by
    induction hT.2 s hs t ht with
    | refl => exact .refl
    | @tail p q hsp hpq ih =>
      obtain ⟨hp, hq, e, he, -, hep, heq⟩ := hpq
      have ih := ih hp
      rcases eq_or_ne p q with rfl | hne
      · exact ih
      refine ih.tail ⟨hp, hq, le_antisymm ?_ ?_⟩
      · by_contra hlt
        have h3 : 3 ≤ (p ∩ q).card := by omega
        have hpc := hS.card_eq p hp
        have hqc := hS.card_eq q hq
        exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
      · obtain ⟨-, -, -, hec⟩ := mem_edgesOf.1 he
        exact hec ▸ Finset.card_le_card (Finset.subset_inter hep heq)
  euler := hχ

end Canon.Pachner

namespace TriangulationB

variable {M : Type u} [TopologicalSpace M] (T : TriangulationB M)

/-- The triangles opposite a vertex in the tetrahedra at it. -/
theorem mem_vertexLink_tets {v : Fin T.numVertices} {t : Finset (Fin T.numVertices)} :
    t ∈ Bistellar.vertexLink T.toPolyhedral.tetraComplex.tets v ↔
      v ∉ t ∧ insert v t ∈ T.faces ∧ t.card = 3 := by
  rw [Bistellar.mem_vertexLink, T.toPolyhedral.mem_tets]
  constructor
  · rintro ⟨⟨hf, h4⟩, hv⟩
    rw [Finset.card_insert_of_notMem hv] at h4
    exact ⟨hv, hf, by omega⟩
  · rintro ⟨hv, hf, h3⟩
    exact ⟨⟨hf, by rw [Finset.card_insert_of_notMem hv, h3]⟩, hv⟩

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The link of a vertex off the boundary is a sphere. -/
theorem isSphereTriangles_link_of_notMem_boundary {v : Fin T.numVertices}
    (hv : T.vertex v ∉ (𝓡∂ 3).boundary M) : IsSphereTriangles (Bistellar.vertexLink T.toPolyhedral.tetraComplex.tets v) := by
  classical
  have hK := T.toPolyhedral.finite_faces_geometricComplex
  have hM : IsTopologicalManifoldWithBoundary 3 T.toPolyhedral.geometricComplex.space :=
    isTopologicalManifoldWithBoundary_three.of_homeomorph T.toPolyhedral.spaceHomeo.symm
  have hv1 : ({Canon.unitVertex v} : Finset (Fin T.numVertices → ℝ)) ∈
      T.toPolyhedral.geometricComplex.faces :=
    ⟨{v}, T.singleton_mem v, Finset.map_singleton _ _⟩
  have hlink : Canon.linkTriangles hK (Canon.unitVertex v) =
      (Bistellar.vertexLink T.toPolyhedral.tetraComplex.tets v).image (Finset.map Canon.unitVertex) := by
    ext q
    simp only [mem_linkTriangles, Finset.mem_image]
    constructor
    · rintro ⟨hvq, hf, hc⟩
      obtain ⟨s, hs, hsq⟩ := (T.toPolyhedral.mem_faces_geometricComplex).1 hf
      obtain ⟨t, -, rfl⟩ := Finset.subset_map_iff.1 (hsq ▸ Finset.subset_insert _ q)
      rw [← Finset.map_insert] at hsq
      rw [Finset.card_map] at hc
      exact ⟨t, T.mem_vertexLink_tets.2 ⟨fun h => hvq (Finset.mem_map_of_mem _ h),
        Finset.map_injective _ hsq ▸ hs, hc⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hvt, hf, hc⟩ := T.mem_vertexLink_tets.1 ht
      exact ⟨fun h => hvt ((Finset.mem_map' _).1 h), ⟨_, hf, Finset.map_insert _ _ _⟩,
        by rwa [Finset.card_map]⟩
  rw [← Canon.Pachner.isSphereTriangles_image_map_iff Canon.unitVertex, ← hlink]
  rcases isDisc_linkTriangles_or_isSphere hK hM hv1 with hD | ⟨hS, hT, hb, hχ⟩
  swap
  · exact Canon.Pachner.isSphereTriangles_of_isSurface hS hT hb hχ
  -- a rim would put the vertex on the boundary
  exfalso
  obtain ⟨e, he⟩ := hD.boundary_nonempty
  obtain ⟨he, hdeg⟩ := Finset.mem_filter.1 he
  obtain ⟨q, hq, he'⟩ := Finset.mem_biUnion.1 he
  obtain ⟨heq, hec⟩ := Finset.mem_powersetCard.1 he'
  obtain ⟨hvq, -, -⟩ := (mem_linkTriangles hK).1 hq
  have hve : Canon.unitVertex v ∉ e := fun h => hvq (heq h)
  rw [degree_linkTriangles hK hve] at hdeg
  rw [hlink, Finset.mem_image] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  obtain ⟨e', he't, rfl⟩ := Finset.subset_map_iff.1 heq
  rw [← Finset.map_insert] at hdeg
  have hX := T.isPLManifoldSet_toPolyhedral
  have hbt : T.toPolyhedral.tetraComplex.IsBoundaryTriangle (insert v e') := by
    obtain ⟨hvt, hf, hc⟩ := T.mem_vertexLink_tets.1 ht
    rw [Finset.card_map] at hec
    refine ⟨(Canon.Triangulation.mem_triangles_iff hX).2 ⟨(T.down_closed _ hf _
      (Finset.insert_subset_insert v he't) (Finset.insert_nonempty _ _)),
      by rw [Finset.card_insert_of_notMem (fun h => hvt (he't h)), hec]⟩, ?_⟩
    rw [← T.toPolyhedral.degree_topFaces_map]
    exact hdeg
  refine hv ((T.mem_plBoundary_toPolyhedral_iff (T.complex.vertex v)).1
    (Canon.Triangulation.closedSimplex_subset_plBoundary hX hbt ?_))
  rw [AbstractSimplicialComplex.coe_vertex]
  exact AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self v e')

end TriangulationB

namespace HQFT.StateSum.Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁)

/-- A vertex outside the bases is off the boundary. -/
theorem vertex_notMem_boundary {v : Fin F.T.numVertices} (h₀ : v ∉ Set.range F.ι₀)
    (h₁ : v ∉ Set.range F.ι₁) : F.T.vertex v ∉ (𝓡∂ 3).boundary W.W := fun h => by
  obtain ⟨t, (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩), hvt, -⟩ := F.exists_triangle_of_vertex_mem_boundary h
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hvt
    exact h₀ ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hvt
    exact h₁ ⟨a, ha⟩

/-- In the ghost completion the link of a vertex outside the bases is a sphere. -/
theorem isSphereTriangles_vertexLink {V : Type*} [DecidableEq V] {f : Fin F.T.numVertices → V}
    (hf : Function.Injective f) {g : V} (hg : ∀ i, f i ≠ g) {Q : Finset (Finset V)}
    (hQ : ∀ t, t ∈ Q ↔ t ∈ ((F.T.complex.toPreAbstractSimplicialComplex.map f).coneCompletion
      (F.baseComplex.map f) g).faces ∧ t.card = 4)
    {v : Fin F.T.numVertices} (h₀ : v ∉ Set.range F.ι₀) (h₁ : v ∉ Set.range F.ι₁) :
    IsSphereTriangles (Bistellar.vertexLink Q (f v)) := by
  have hsphere := F.T.isSphereTriangles_link_of_notMem_boundary (F.vertex_notMem_boundary h₀ h₁)
  have hL : F.baseComplex.map f ≤ F.T.complex.toPreAbstractSimplicialComplex.map f :=
    (F.isManifoldPair.map hf).le
  have key : Bistellar.vertexLink Q (f v) =
      (Bistellar.vertexLink F.T.toPolyhedral.tetraComplex.tets v).image (Finset.map ⟨f, hf⟩) := by
    ext q
    rw [Bistellar.mem_vertexLink, hQ]
    simp only [Finset.mem_image, Finset.map_eq_image, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hF, h4⟩, hvq⟩
      have hgs : g ∉ insert (f v) q := fun hgs => by
        rw [← Finset.insert_erase hgs] at hF
        rcases hF with ⟨u, -, hu⟩ | ⟨-, hu | ⟨hu, -⟩⟩
        · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hu.symm.subset (Finset.mem_insert_self g _))
          exact hg i hi
        · rw [Finset.erase_insert (Finset.notMem_erase g _)] at hu
          obtain ⟨u, hu, hux⟩ := hu
          obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 (hux.symm.subset
            (Finset.mem_erase.2 ⟨hg v, Finset.mem_insert_self (f v) q⟩))
          obtain rfl := hf hiv
          rcases hu with ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
          · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hi
            exact h₀ ⟨a, ha⟩
          · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hi
            exact h₁ ⟨a, ha⟩
        · rw [Finset.insert_erase hgs] at hu
          rw [hu] at h4
          simp at h4
      obtain ⟨s, hs, hsq : s.image f = insert (f v) q⟩ :=
        (mem_coneCompletion_of_notMem hL hgs).1 hF
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (hsq.symm.subset (Finset.mem_insert_self _ q))
      obtain rfl := hf hwv
      refine ⟨s.erase w, F.T.mem_vertexLink_tets.2
        ⟨Finset.notMem_erase w s, by rwa [Finset.insert_erase hw], ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hw, ← Finset.card_image_of_injective _ hf, hsq, h4]
      · rw [Finset.image_erase hf, hsq, Finset.erase_insert hvq]
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hvt, hs, h3⟩ := F.T.mem_vertexLink_tets.1 ht
      refine ⟨⟨Or.inl ⟨_, hs, Finset.image_insert f v t⟩, ?_⟩, fun h => hvt ?_⟩
      · rw [← Finset.image_insert, Finset.card_image_of_injective _ hf,
          Finset.card_insert_of_notMem hvt, h3]
      · obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 h
        exact hf hiv ▸ hi
  rw [key]
  exact (Canon.Pachner.isSphereTriangles_image_map_iff _).2 hsphere

end HQFT.StateSum.Filling

end

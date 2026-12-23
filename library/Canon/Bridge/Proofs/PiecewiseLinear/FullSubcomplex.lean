/-
Open faces in full subcomplexes, edge unions and simplexwise injective linear maps.
-/
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Lemmas.Triangulation.SimplicialComplexLink
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Tower
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# Full subcomplexes and simplexwise injective linear maps

A point of a full subcomplex has the vertices of its open face in it, and a point of a union of
edges lies in an open face of at most two vertices inside the union. A linear map that is injective
on each simplex and carries it to a simplex carries open faces into open faces, so only vertices
lie over vertices. A full subcomplex is the realisation of the abstract complex on its vertices.

## Main results

* `Manifold3.exists_realisation`: a full subcomplex as a realised abstract complex.
* `Manifold3.IsSimplicialSplitting.singleton_mem_faces`: only vertices lie over vertices.
-/

open Set Geometry

namespace Manifold3

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ E'} {B : Set E}

/-- A face with all vertices in a full set has its hull in it. -/
theorem IsFullIn.convexHull_subset (hB : IsFullIn K B) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : (s : Set E) ⊆ B) : convexHull ℝ (s : Set E) ⊆ B := fun _ hx =>
  hB.subset (mem_biUnion (x := s) ⟨hs, hsB⟩ hx)

/-- The open face of a point of a full set has all vertices in it. -/
theorem IsFullIn.subset_of_mem (hB : IsFullIn K B) {c : Finset E} (hc : c ∈ K.faces) {x : E}
    (hxc : x ∈ Canon.openFace c) (hxB : x ∈ B) : (c : Set E) ⊆ B := by
  obtain ⟨t, ⟨ht, htB⟩, hxt⟩ := mem_iUnion₂.1 (hB.symm.subset hxB)
  exact (Finset.coe_subset.2 (Canon.face_subset_of_mem hc ht hxc hxt)).trans htB

/-- A full set lies in the space. -/
theorem IsFullIn.subset_space (hB : IsFullIn K B) : B ⊆ K.space := fun x hx => by
  obtain ⟨t, ⟨ht, -⟩, hxt⟩ := mem_iUnion₂.1 (hB.symm.subset hx)
  exact K.convexHull_subset_space ht hxt

/-- The open face of a point of an edge union has at most two vertices and lies in the union. -/
theorem IsEdgeUnion.carrier {G : Set E} (hG : IsEdgeUnion K G) {c : Finset E} (hc : c ∈ K.faces)
    {x : E} (hxc : x ∈ Canon.openFace c) (hxG : x ∈ G) :
    c.card ≤ 2 ∧ convexHull ℝ (c : Set E) ⊆ G := by
  obtain ⟨g, ⟨hg, hcard, hgG⟩, hxg⟩ := mem_iUnion₂.1 (hG.symm.subset hxG)
  have h := Canon.face_subset_of_mem hc hg hxc hxg
  exact ⟨(Finset.card_le_card h).trans hcard, (convexHull_mono (Finset.coe_subset.2 h)).trans hgG⟩

/-- An edge union lies in the space. -/
theorem IsEdgeUnion.subset_space {G : Set E} (hG : IsEdgeUnion K G) : G ⊆ K.space := fun x hx => by
  obtain ⟨t, ⟨ht, -⟩, hxt⟩ := mem_iUnion₂.1 (hG.symm.subset hx)
  exact K.convexHull_subset_space ht hxt

/-- An edge union of a finite complex is compact. -/
theorem IsEdgeUnion.isCompact (hK : K.faces.Finite) {G : Set E} (hG : IsEdgeUnion K G) :
    IsCompact G := by
  rw [← hG]
  exact (hK.sep _).isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- A set covered by small faces inside it is an edge union. -/
theorem IsEdgeUnion.of_forall_exists {G : Set E}
    (h : ∀ x ∈ G, ∃ g ∈ K.faces, g.card ≤ 2 ∧ convexHull ℝ (g : Set E) ⊆ G ∧
      x ∈ convexHull ℝ (g : Set E)) : IsEdgeUnion K G := by
  refine Subset.antisymm (iUnion₂_subset fun s hs => hs.2.2) fun x hx => ?_
  obtain ⟨g, hg, h2, hgG, hxg⟩ := h x hx
  exact mem_biUnion (x := g) ⟨hg, h2, hgG⟩ hxg

/-- A vertex lies in no open face but its own. -/
theorem eq_singleton_of_mem_openFace {c : Finset E} (hc : c ∈ K.faces) {x : E}
    (hxc : x ∈ Canon.openFace c) (hx : {x} ∈ K.faces) : c = {x} :=
  Canon.face_eq_of_mem_openFace hc hx hxc (by rw [Canon.openFace_singleton]; exact mem_singleton x)

/-- The vertices of a finite complex are finitely many. -/
theorem finite_singleton_faces (hK : K.faces.Finite) : {v | {v} ∈ K.faces}.Finite :=
  hK.preimage Finset.singleton_injective.injOn

/-- A full set of a finite complex is the realisation of the complex of the faces in it. -/
theorem exists_realisation (hK : K.faces.Finite) (hB : IsFullIn K B) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → E) (L : AbstractSimplicialComplex ι)
      (e : L.stdRealization ≃ₜ B), Function.Injective p ∧
      range p = {v | {v} ∈ K.faces ∧ v ∈ B} ∧
      (∀ s : Finset ι, s ∈ L.faces ↔ ∃ t ∈ K.faces, (t : Set E) = p '' s) ∧
      (∀ i, (e (L.vertex i) : E) = p i) ∧
      (∀ x, (e x : E) = ∑ i, (x : ι → ℝ) i • p i) ∧
      ∀ T : Set (Finset ι), T ⊆ L.faces →
        Subtype.val '' (e '' {x | ∃ s ∈ T, (x : ι → ℝ) ∈ AbstractSimplicialComplex.closedFace s}) =
          ⋃ s ∈ T, convexHull ℝ (p '' (s : Set ι)) := by
  classical
  have hfin : {v | {v} ∈ K.faces ∧ v ∈ B}.Finite :=
    (finite_singleton_faces hK).subset fun v hv => hv.1
  let V : Finset E := hfin.toFinset
  have hV : ∀ v, v ∈ V ↔ {v} ∈ K.faces ∧ v ∈ B := fun v => hfin.mem_toFinset
  let p : V → E := Subtype.val
  let emb : V ↪ E := Function.Embedding.subtype _
  let L : AbstractSimplicialComplex V :=
    { faces := {s | s.map emb ∈ K.faces}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces hs), fun t hts ht =>
          K.down_closed hs (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩
      singleton_mem := fun i => by
        show Finset.map emb {i} ∈ K.faces
        rw [Finset.map_singleton]
        exact ((hV i).1 i.2).1 }
  have hcoe : ∀ s : Finset V, p '' (s : Set V) = ((s.map emb : Finset E) : Set E) := fun s => by
    rw [Finset.coe_map]
    rfl
  have hind : ∀ u ∈ L.faces, AffineIndependent ℝ fun i : u => p i := fun u hu =>
    (K.indep hu).comp_embedding
      ⟨fun i : u => (⟨((i : V) : E), Finset.mem_map_of_mem emb i.2⟩ : ↥(u.map emb)),
        fun a b hab => Subtype.ext (Subtype.ext
          (congrArg (fun z : ↥(u.map emb) => (z : E)) hab))⟩
  let Φ : (V → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ p
  have himg : ∀ s : Finset V, Φ '' AbstractSimplicialComplex.closedFace s =
      convexHull ℝ (p '' (s : Set V)) := fun s =>
    TriangulationB.linearCombination_image_closedFace p s
  have hinj : InjOn Φ L.stdRealization := by
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hxz : Φ x ∈ convexHull ℝ ((s.map emb : Finset E) : Set E) := by
      rw [← hcoe, ← himg]
      exact mem_image_of_mem _ hxs
    have hyz : Φ x ∈ convexHull ℝ ((t.map emb : Finset E) : Set E) := by
      rw [hxy, ← hcoe, ← himg]
      exact mem_image_of_mem _ hyt
    have hz := K.inter_subset_convexHull hs ht ⟨hxz, hyz⟩
    rw [← Finset.coe_inter, ← Finset.map_inter, ← hcoe, ← himg] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hxw : x = w := TriangulationB.injOn_linearCombination_closedFace _ s (hind s hs) hxs
      (AbstractSimplicialComplex.closedFace_mono Finset.inter_subset_left hw) hwz.symm
    have hyw : y = w := TriangulationB.injOn_linearCombination_closedFace _ t (hind t ht) hyt
      (AbstractSimplicialComplex.closedFace_mono Finset.inter_subset_right hw) (hxy ▸ hwz.symm)
    rw [hxw, hyw]
  have hrange : Φ '' L.stdRealization = B := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
      refine hB.convexHull_subset hs ?_ ((hcoe s ▸ himg s).subset (mem_image_of_mem Φ hys))
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
      exact ((hV i).1 i.2).2
    · obtain ⟨t, ⟨ht, htB⟩, hxt⟩ := mem_iUnion₂.1 (hB.symm.subset hx)
      have htV : t ⊆ V := fun v hv => (hV v).2
        ⟨K.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v), htB hv⟩
      have hmap : (t.subtype (· ∈ V)).map emb = t := Finset.subtype_map_of_mem htV
      rw [← hmap, ← hcoe, ← himg] at hxt
      obtain ⟨y, hy, rfl⟩ := hxt
      exact ⟨y, mem_iUnion₂.2 ⟨_, show _ ∈ K.faces from hmap.symm ▸ ht, hy⟩, rfl⟩
  have hcont : Continuous Φ := Φ.continuous_of_finiteDimensional
  have : CompactSpace L.stdRealization := isCompact_iff_compactSpace.1 <|
    (toFinite L.faces).isCompact_biUnion fun s _ =>
      AbstractSimplicialComplex.isCompact_closedFace s
  have hg : Topology.IsClosedEmbedding fun x : L.stdRealization => Φ x :=
    (hcont.comp continuous_subtype_val).isClosedEmbedding fun x y h => Subtype.ext (hinj x.2 y.2 h)
  have hr : range (fun x : L.stdRealization => Φ x) = B :=
    (image_eq_range Φ L.stdRealization).symm.trans hrange
  let e : L.stdRealization ≃ₜ B := hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨V, inferInstance, p, L, e, Subtype.val_injective, ?_, fun s => ?_, fun i => ?_,
    fun x => Fintype.linearCombination_apply ℝ p (x : V → ℝ), fun T hT => ?_⟩
  · rw [Subtype.range_coe_subtype]
    exact Set.ext hV
  · constructor
    · exact fun hs => ⟨_, hs, (hcoe s).symm⟩
    · rintro ⟨t, ht, heq⟩
      rw [hcoe, Finset.coe_inj] at heq
      exact (heq ▸ ht : s.map emb ∈ K.faces)
  · show Φ (L.vertex i) = p i
    simp [Φ, Fintype.linearCombination_apply, AbstractSimplicialComplex.vertex, Pi.single_apply]
  · ext x
    simp only [mem_image, mem_iUnion₂]
    constructor
    · rintro ⟨_, ⟨y, ⟨s, hs, hys⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, (himg s).subset (mem_image_of_mem Φ hys)⟩
    · rintro ⟨s, hs, hxs⟩
      obtain ⟨y, hy, rfl⟩ := (himg s).symm.subset hxs
      exact ⟨e ⟨y, mem_iUnion₂.2 ⟨s, hT hs, hy⟩⟩, ⟨_, ⟨s, hs, hy⟩, rfl⟩, rfl⟩

namespace IsSimplicialSplitting

variable {q : E' →ₗ[ℝ] E} {S : Set E} {A B' : Set E'}

/-- The image of a face is a face with as many vertices. -/
theorem image_mem_faces [DecidableEq E] (hq : IsSimplicialSplitting K K' q S A B')
    {s : Finset E'} (hs : s ∈ K'.faces) : s.image q ∈ K.faces ∧ (s.image q).card = s.card := by
  obtain ⟨t, ht, hst⟩ := hq.exists_face s hs
  refine ⟨?_, Finset.card_image_of_injOn fun a ha b hb h => hq.injOn s hs
    (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) h⟩
  rw [← Finset.coe_image, Finset.coe_inj] at hst
  exact hst ▸ ht

/-- The map carries an open face into the open face of the image. -/
theorem mem_openFace [DecidableEq E] (hq : IsSimplicialSplitting K K' q S A B') {s : Finset E'}
    (hs : s ∈ K'.faces) {x : E'} (hx : x ∈ Canon.openFace s) :
    q x ∈ Canon.openFace (s.image q) := by
  classical
  obtain ⟨w, hw, hw1, rfl⟩ := hx
  let g := Function.invFunOn q (s : Set E')
  have hinj : InjOn q (s : Set E') := (hq.injOn s hs).mono (subset_convexHull ℝ _)
  have hg : ∀ a ∈ s, g (q a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
  refine ⟨fun v => w (g v), fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    simpa only [hg a ha] using hw a ha
  · rw [Finset.sum_image hinj]
    exact (Finset.sum_congr rfl fun a ha => by rw [hg a ha]).trans hw1
  · rw [Finset.sum_image hinj, map_sum]
    exact Finset.sum_congr rfl fun a ha => by simp only [map_smul, hg a ha]

/-- The hull of a face goes onto the hull of its image. -/
theorem image_convexHull [DecidableEq E] (_hq : IsSimplicialSplitting K K' q S A B')
    (s : Finset E') :
    q '' convexHull ℝ (s : Set E') = convexHull ℝ ((s.image q : Finset E) : Set E) := by
  rw [Finset.coe_image, q.image_convexHull]

/-- Only vertices lie over vertices. -/
theorem singleton_mem_faces (hq : IsSimplicialSplitting K K' q S A B') {x : E'}
    (hx : x ∈ K'.space) (hqx : {q x} ∈ K.faces) : {x} ∈ K'.faces := by
  classical
  obtain ⟨c, hc, hxc⟩ := Canon.exists_face_mem_openFace K' hx
  obtain ⟨hqc, hcard⟩ := hq.image_mem_faces hc
  rw [eq_singleton_of_mem_openFace hqc (hq.mem_openFace hc hxc) hqx, Finset.card_singleton]
    at hcard
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard.symm
  rw [Canon.openFace_singleton, mem_singleton_iff] at hxc
  rwa [hxc]

/-- A vertex goes to a vertex. -/
theorem singleton_image_mem_faces (hq : IsSimplicialSplitting K K' q S A B') {x : E'}
    (hx : {x} ∈ K'.faces) : {q x} ∈ K.faces := by
  classical
  simpa using (hq.image_mem_faces hx).1

end IsSimplicialSplitting

end Manifold3

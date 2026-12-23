/-
Images of link graphs under injections of their vertices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.VertexKinds

/-!
# Images of link graphs

An injection of the vertices carries branch vertices, arcs and their ends to those of the image
graph, and an isomorphism of complexes carries triangles at edges and links to those of the image.

## Main results

* `Canon.GluingSpines.branchVertices_image`, `arcLinked_image_iff`, `arcEnds_image`: graphs.
* `Canon.GluingSpines.IsVertexIso`, with `trianglesAt_image`, `linkEdges_image`: complexes.
-/

noncomputable section

open Finset

namespace Canon.GluingSpines

section Graph

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {Γ : Finset (Finset α)} {f : α → β}
  {S : Set α} (hS : ∀ e ∈ Γ, ↑e ⊆ S) (hf : S.InjOn f)

include hS hf

omit [DecidableEq α] in
/-- The image of an edge has the images of its vertices only. -/
theorem mem_image_edge_iff {e : Finset α} (he : e ∈ Γ) {x : α} (hx : x ∈ S) :
    f x ∈ e.image f ↔ x ∈ e := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_image_of_mem f h⟩
  obtain ⟨y, hy, hxy⟩ := mem_image.1 h
  exact hf (hS e he hy) hx hxy ▸ hy

omit [DecidableEq α] in
/-- Edges with one image are equal. -/
theorem injOn_image_edge : (Γ : Set (Finset α)).InjOn (Finset.image f) := by
  intro e he e' he' h
  ext x
  constructor <;> intro hx
  · exact (mem_image_edge_iff hS hf he' (hS e he hx)).1 (h ▸ mem_image_of_mem f hx)
  · exact (mem_image_edge_iff hS hf he (hS e' he' hx)).1 (h ▸ mem_image_of_mem f hx)

/-- The number of edges at the image of a vertex. -/
theorem card_filter_image {x : α} (hx : x ∈ S) :
    ((Γ.image (Finset.image f)).filter (f x ∈ ·)).card = (Γ.filter (x ∈ ·)).card := by
  rw [filter_image, card_image_of_injOn ((injOn_image_edge hS hf).mono (filter_subset _ _))]
  exact congrArg card (filter_congr fun e he ↦ mem_image_edge_iff hS hf he hx)

/-- The branch vertices of an image. -/
theorem branchVertices_image :
    branchVertices (Γ.image (Finset.image f)) = (branchVertices Γ).image f := by
  ext y
  simp only [branchVertices, mem_filter, mem_biUnion, mem_image, id]
  constructor
  · rintro ⟨⟨_, ⟨e, he, rfl⟩, hy⟩, hne⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, ⟨⟨e, he, hx⟩, by rwa [card_filter_image hS hf (hS e he hx)] at hne⟩, rfl⟩
  · rintro ⟨x, ⟨⟨e, he, hx⟩, hne⟩, rfl⟩
    exact ⟨⟨_, ⟨e, he, rfl⟩, mem_image_of_mem f hx⟩,
      by rwa [card_filter_image hS hf (hS e he hx)]⟩

/-- Two edges are on one arc exactly when their images are. -/
theorem arcLinked_image_iff {d e : Finset α} (hd : d ∈ Γ) (he : e ∈ Γ) :
    ArcLinked (Γ.image (Finset.image f)) (d.image f) (e.image f) ↔ ArcLinked Γ d e := by
  constructor
  · suffices key : ∀ e', ArcLinked (Γ.image (Finset.image f)) (d.image f) e' →
        ∃ e ∈ Γ, e' = e.image f ∧ ArcLinked Γ d e by
      intro h
      obtain ⟨e', he', heq, hlink⟩ := key _ h
      rwa [injOn_image_edge hS hf he he' heq]
    intro e' h
    induction h with
    | refl => exact ⟨d, hd, rfl, .refl⟩
    | tail _ h ih =>
      obtain ⟨a, ha, rfl, hlink⟩ := ih
      obtain ⟨-, hb, y, hya, hyb, h2⟩ := h
      obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hya
      rw [card_filter_image hS hf (hS a ha hx)] at h2
      exact ⟨b₁, hb₁, rfl, hlink.tail
        ⟨ha, hb₁, x, hx, (mem_image_edge_iff hS hf hb₁ (hS a ha hx)).1 hyb, h2⟩⟩
  · intro h
    clear he
    induction h with
    | refl => exact .refl
    | tail hab h ih =>
      obtain ⟨ha, hb, x, hxa, hxb, h2⟩ := h
      exact ih.tail ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, f x, mem_image_of_mem f hxa,
        mem_image_of_mem f hxb, by rwa [card_filter_image hS hf (hS _ ha hxa)]⟩

/-- The ends of the image of an arc. -/
theorem arcEnds_image {e : Finset α} (he : e ∈ Γ) :
    arcEnds (Γ.image (Finset.image f)) (e.image f) = f '' arcEnds Γ e := by
  ext y
  constructor
  · rintro ⟨hy, g', hlink, hyg⟩
    rw [branchVertices_image hS hf, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, hg, rfl⟩ := mem_image.1 (ArcLinked.mem hlink (mem_image_of_mem _ he))
    have hxS : x ∈ S := by
      obtain ⟨d, hd, hxd⟩ := mem_biUnion.1 (mem_filter.1 hx).1
      exact hS d hd hxd
    exact ⟨x, ⟨hx, g, (arcLinked_image_iff hS hf he hg).1 hlink,
      (mem_image_edge_iff hS hf hg hxS).1 hyg⟩, rfl⟩
  · rintro ⟨x, ⟨hx, g, hlink, hxg⟩, rfl⟩
    exact ⟨by rw [branchVertices_image hS hf]; exact mem_image_of_mem f hx, g.image f,
      (arcLinked_image_iff hS hf he (ArcLinked.mem hlink he)).2 hlink, mem_image_of_mem f hxg⟩

end Graph

section Complex

open Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {L' : SimplicialComplex ℝ F} {φ : E → F}

/-- The vertices of a complex. -/
def vertexSet (L : SimplicialComplex ℝ E) : Set E :=
  {v | {v} ∈ L.faces}

/-- A bijection of the vertices carrying the faces onto the faces. -/
structure IsVertexIso (φ : E → F) (L : SimplicialComplex ℝ E) (L' : SimplicialComplex ℝ F) :
    Prop where
  /-- Different vertices have different images. -/
  injOn : (vertexSet L).InjOn φ
  /-- The faces are the images of the faces. -/
  faces_eq : L'.faces = Finset.image φ '' L.faces

variable (h : IsVertexIso φ L L') {hL : L.faces.Finite} {hL' : L'.faces.Finite}

omit [DecidableEq E] [DecidableEq F] in
/-- The vertices of a face are vertices. -/
theorem coe_subset_vertexSet {s : Finset E} (hs : s ∈ L.faces) : ↑s ⊆ vertexSet L :=
  fun v hv ↦ L.down_closed hs (singleton_subset_iff.2 hv) (singleton_nonempty v)

include h

omit [DecidableEq E] in
/-- Images of faces are faces. -/
theorem IsVertexIso.image_mem {s : Finset E} (hs : s ∈ L.faces) : s.image φ ∈ L'.faces :=
  h.faces_eq ▸ ⟨s, hs, rfl⟩

omit [DecidableEq E] in
/-- An image of a face has as many vertices. -/
theorem IsVertexIso.card_image {s : Finset E} (hs : s ∈ L.faces) : (s.image φ).card = s.card :=
  Finset.card_image_of_injOn (h.injOn.mono (coe_subset_vertexSet hs))

omit [DecidableEq E] in
/-- Inclusion of faces is kept. -/
theorem IsVertexIso.image_subset_iff {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces) :
    s.image φ ⊆ t.image φ ↔ s ⊆ t := by
  refine ⟨fun hst x hx ↦ ?_, image_subset_image⟩
  obtain ⟨y, hy, hxy⟩ := mem_image.1 (hst (mem_image_of_mem φ hx))
  exact h.injOn (coe_subset_vertexSet ht hy) (coe_subset_vertexSet hs hx) hxy ▸ hy

omit [DecidableEq E] in
/-- Different faces have different images. -/
theorem IsVertexIso.image_injOn : L.faces.InjOn (Finset.image φ) := fun _ hs _ ht hst ↦
  ((h.image_subset_iff hs ht).1 hst.le).antisymm ((h.image_subset_iff ht hs).1 hst.ge)

/-- The triangles on the image of a face. -/
theorem IsVertexIso.trianglesAt_image {s : Finset E} (hs : s ∈ L.faces) :
    trianglesAt hL' (s.image φ) = (trianglesAt hL s).image (Finset.image φ) := by
  ext t'
  simp only [trianglesAt, mem_filter, mem_image, mem_topFaces]
  constructor
  · rintro ⟨⟨ht', hc⟩, hst⟩
    obtain ⟨t, ht, rfl⟩ := h.faces_eq ▸ ht'
    exact ⟨t, ⟨⟨ht, h.card_image ht ▸ hc⟩, (h.image_subset_iff hs ht).1 hst⟩, rfl⟩
  · rintro ⟨t, ⟨⟨ht, hc⟩, hst⟩, rfl⟩
    exact ⟨⟨h.image_mem ht, (h.card_image ht).trans hc⟩, image_subset_image hst⟩

/-- The number of triangles on the image of a face. -/
theorem IsVertexIso.card_trianglesAt_image {s : Finset E} (hs : s ∈ L.faces) :
    (trianglesAt hL' (s.image φ)).card = (trianglesAt hL s).card := by
  rw [h.trianglesAt_image (hL := hL) hs]
  exact Finset.card_image_of_injOn (h.image_injOn.mono fun t ht ↦
    ((mem_topFaces hL).1 (mem_filter.1 (Finset.mem_coe.1 ht)).1).1)

/-- The link of the image of a vertex. -/
theorem IsVertexIso.linkEdges_image {q : E} (hq : {q} ∈ L.faces) :
    linkEdges hL' (φ q) = (linkEdges hL q).image (Finset.image φ) := by
  ext ε'
  simp only [mem_linkEdges, mem_image]
  constructor
  · rintro ⟨hq', hc, ht'⟩
    obtain ⟨t, ht, he⟩ := h.faces_eq ▸ ht'
    have hqt : q ∈ t := by
      obtain ⟨y, hy, hyq⟩ := mem_image.1 (he.symm ▸ mem_insert_self (φ q) ε')
      exact h.injOn (coe_subset_vertexSet ht hy) hq hyq ▸ hy
    have himg : (t.erase q).image φ = ε' := by
      rw [← erase_insert hq', ← he]
      conv_rhs => rw [← insert_erase hqt, image_insert]
      refine (erase_insert fun hm ↦ ?_).symm
      obtain ⟨y, hy, hyq⟩ := mem_image.1 hm
      exact ne_of_mem_erase hy
        (h.injOn (coe_subset_vertexSet ht (mem_of_mem_erase hy)) hq hyq)
    refine ⟨t.erase q, ⟨notMem_erase q t, ?_, by rwa [insert_erase hqt]⟩, himg⟩
    rw [← hc, ← himg, Finset.card_image_of_injOn
      (h.injOn.mono ((coe_subset.2 (erase_subset q t)).trans (coe_subset_vertexSet ht)))]
  · rintro ⟨ε, ⟨hqε, hc, ht⟩, rfl⟩
    have hsub := coe_subset_vertexSet ht
    rw [coe_insert, Set.insert_subset_iff] at hsub
    refine ⟨fun hm ↦ ?_, (Finset.card_image_of_injOn (h.injOn.mono hsub.2)).trans hc,
      by simpa only [image_insert] using h.image_mem ht⟩
    obtain ⟨y, hy, hyq⟩ := mem_image.1 hm
    exact hqε (h.injOn (hsub.2 hy) hsub.1 hyq ▸ hy)

omit h in
/-- The edges of a link are made of vertices. -/
theorem linkEdges_subset_vertexSet {q : E} :
    ∀ e ∈ linkEdges hL q, ↑e ⊆ vertexSet L := fun e he ↦
  (Finset.coe_subset.2 (subset_insert q e)).trans
    (coe_subset_vertexSet ((mem_linkEdges hL).1 he).2.2)

end Complex

end Canon.GluingSpines

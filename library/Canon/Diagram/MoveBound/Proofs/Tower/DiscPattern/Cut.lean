/-
A piece of a zero set cut by a placed complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Cofaces
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Facets
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Arcs
import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossedFaces

/-!
# A cut piece

In a subdivision of a placed complex take a piece of the zero set of a vertex map.  Its crossed
edges and triangles in a polygon form a graph in which the nodes on the sides have degree one and
the others degree two, so the nodes on the sides are paired by paths.

## Main definitions

* `LowDimensionalTopology.Tower.IsPlacedCut`: the piece and the subdivision.
* `LowDimensionalTopology.Tower.IsPlacedCut.Joined`: joined by segments in a set.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.existsUnique_end`: the other end of an arc.
-/

open Set Module Canon NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A piece of the zero set of a vertex map on a complex in which the polytopes, polygons and
segments of a placed complex are unions of cells. -/
structure IsPlacedCut (Q : PatternedComplex) (pos : Fin Q.size → E)
    (K : Geometry.SimplicialComplex ℝ E) (h : E → ℝ) (D : Set E) : Prop where
  /-- The complex is placed. -/
  placed : IsPlaced Q pos
  /-- The space is a three-manifold. -/
  manifold : IsPLManifoldSet 3 K.space
  /-- The piece. -/
  piece : IsZeroPiece K h D
  /-- The complex fills the cells. -/
  space_eq : K.space = placedSpace Q pos
  /-- The polytopes are unions of cells. -/
  cell : ∀ d, IsCellUnion K (cellBody Q pos d)
  /-- The polygons are unions of cells. -/
  facet : ∀ d, IsCellUnion K (facet Q pos d)
  /-- The segments are unions of cells. -/
  side : ∀ d, IsCellUnion K (segment ℝ (pos d) (pos (Q.flip d)))

/-- A crossed edge on the rim of a polygon. -/
def IsRimNode (Q : PatternedComplex) (pos : Fin Q.size → E) (d : Fin Q.size) (a : Finset E) :
    Prop :=
  ∃ e, Q.SameRegion d e ∧ (a : Set E) ⊆ segment ℝ (pos e) (pos (Q.flip e))

/-- An affine function that vanishes on a set of smaller span and not on a larger one. -/
theorem exists_affine_zero [FiniteDimensional ℝ E] {a S : Set E}
    (hlt : finrank ℝ (vectorSpan ℝ a) < finrank ℝ (vectorSpan ℝ S)) :
    ∃ g : E →ᴬ[ℝ] ℝ, (∀ y ∈ a, g y = 0) ∧ ∃ y ∈ S, g y ≠ 0 := by
  rcases a.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · obtain ⟨y, hy⟩ : S.Nonempty := by
      by_contra hS
      exact hlt.ne (by rw [Set.not_nonempty_iff_eq_empty.1 hS])
    exact ⟨ContinuousAffineMap.const ℝ E 1, by simp, y, hy, by simp⟩
  obtain ⟨y, hy, hny⟩ : ∃ y ∈ S, y - p ∉ vectorSpan ℝ a := by
    by_contra! hall
    refine hlt.not_ge (Submodule.finrank_mono ?_)
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    simpa [vsub_eq_sub] using (vectorSpan ℝ a).sub_mem (hall u hu) (hall v hv)
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hny
  refine ⟨f.toContinuousLinearMap.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (f p),
    fun z hz => ?_, y, hy, ?_⟩
  · simpa [map_sub] using LinearMap.mem_ker.1 (hker (vsub_mem_vectorSpan ℝ hz hp))
  · simpa [map_sub] using hf

/-- The span of a simplex of a complex. -/
theorem finrank_vectorSpan_face {K : Geometry.SimplicialComplex ℝ E} {a : Finset E}
    (ha : a ∈ K.faces) : finrank ℝ (vectorSpan ℝ (a : Set E)) + 1 = a.card := by
  have h2 := (K.indep ha).finrank_vectorSpan (n := a.card - 1)
    (by simp only [Fintype.card_coe]; have := (K.nonempty_of_mem_faces ha).card_pos; omega)
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h2
  have := (K.nonempty_of_mem_faces ha).card_pos
  omega

namespace IsPlacedCut

variable {Q : PatternedComplex} {pos : Fin Q.size → E} {K : Geometry.SimplicialComplex ℝ E}
  {h : E → ℝ} {D A : Set E} (C : IsPlacedCut Q pos K h D) {a b τ σ : Finset E}
  {d e : Fin Q.size} {x : E}

include C

open scoped Classical in
/-- The crossed edges of the piece in a set. -/
def nodes (A : Set E) : Finset (Finset E) :=
  C.piece.faces.filter fun a => a.card = 2 ∧ (a : Set E) ⊆ A

open scoped Classical in
/-- The crossed triangles of the piece in a set. -/
def links (A : Set E) : Finset (Finset E) :=
  C.piece.faces.filter fun τ => τ.card = 3 ∧ (τ : Set E) ⊆ A

/-- Membership among the nodes. -/
theorem mem_nodes : a ∈ C.nodes A ↔ a ∈ C.piece.faces ∧ a.card = 2 ∧ (a : Set E) ⊆ A := by
  simp [nodes]

/-- Membership among the links. -/
theorem mem_links : τ ∈ C.links A ↔ τ ∈ C.piece.faces ∧ τ.card = 3 ∧ (τ : Set E) ⊆ A := by
  simp [links]

/-- A crossed edge of a link is a node. -/
theorem mem_nodes_of_link [FiniteDimensional ℝ E] (hτ : τ ∈ C.links A) (haτ : a ⊆ τ)
    (ha₂ : a.card = 2) (ha : IsCrossed h a) : a ∈ C.nodes A := by
  obtain ⟨hτP, -, hτA⟩ := C.mem_links.1 hτ
  exact C.mem_nodes.2
    ⟨C.piece.mem_faces_of_subset hτP haτ ha, ha₂, (Finset.coe_subset.2 haτ).trans hτA⟩

/-- The zero on a crossed face. -/
theorem zeroPoint_spec (ha : a ∈ C.piece.faces) :
    zeroPoint K h a ∈ openFace a ∧ zeroPoint K h a ∈ zeroCell K h a ∧ zeroPoint K h a ∈ D := by
  obtain ⟨haK, hac, haD⟩ := C.piece.mem_faces.1 ha
  exact ⟨(hac.zeroPoint_mem haK).1, (hac.zeroPoint_mem haK).2, haD (hac.zeroPoint_mem haK).2⟩

/-- Different nodes have different zeros. -/
theorem eq_of_zeroPoint_eq (ha : a ∈ C.piece.faces) (hb : b ∈ C.piece.faces)
    (he : zeroPoint K h a = zeroPoint K h b) : a = b :=
  face_eq_of_mem_openFace (C.piece.mem_faces.1 ha).1 (C.piece.mem_faces.1 hb).1
    (C.zeroPoint_spec ha).1 (he ▸ (C.zeroPoint_spec hb).1)

omit C in
/-- A face whose open face meets a union of cells lies in it. -/
theorem _root_.Canon.IsCellUnion.coe_subset (hA : IsCellUnion K A) (ha : a ∈ K.faces)
    (hx : x ∈ openFace a) (hxA : x ∈ A) : (a : Set E) ⊆ A :=
  (subset_convexHull ℝ _).trans (hA.convexHull_subset a ha ⟨x, hx, hxA⟩)

omit C in
/-- A face in a convex set has its inner points there. -/
theorem mem_facet_of_subset (haA : (a : Set E) ⊆ Tower.facet Q pos d) (hx : x ∈ openFace a) :
    x ∈ Tower.facet Q pos d :=
  convexHull_min haA (convex_convexHull ℝ _) (openFace_subset_convexHull a hx)

/-- Every face lies in a cell. -/
theorem exists_cell (ha : a ∈ K.faces) : ∃ d, (a : Set E) ⊆ cellBody Q pos d := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces ha)
  have hxS : x ∈ placedSpace Q pos := C.space_eq ▸ openFace_subset_space ha hx
  obtain ⟨d, hd⟩ := mem_iUnion.1 hxS
  exact ⟨d, (C.cell d).coe_subset ha hx hd⟩

variable [FiniteDimensional ℝ E]

omit C in
/-- A set of small span holds small simplices only. -/
theorem card_le_of_subset (ha : a ∈ K.faces) (haA : (a : Set E) ⊆ A) :
    a.card ≤ finrank ℝ (vectorSpan ℝ A) + 1 := by
  rw [← finrank_vectorSpan_face ha]
  exact Nat.add_le_add_right (Submodule.finrank_mono (vectorSpan_mono ℝ haA)) 1

/-- A triangle in a polygon has its inner points inside it. -/
theorem mem_interior_facet (hτ : τ ∈ K.faces) (h3 : τ.card = 3)
    (hτd : (τ : Set E) ⊆ Tower.facet Q pos d) (hx : x ∈ openFace τ) :
    x ∈ intrinsicInterior ℝ (Tower.facet Q pos d) := by
  refine mem_intrinsicInterior_of_notMem_frontier (mem_facet_of_subset hτd hx) fun hf => ?_
  obtain ⟨e, -, hxe⟩ := mem_iUnion₂.1 (C.placed.frontier_region d hf)
  have h2 := card_le_of_subset hτ ((C.side e).coe_subset hτ hx hxe)
  rw [finrank_vectorSpan_segment (C.placed.pos_flip_ne e)] at h2
  omega

/-- A tetrahedron in a polytope has its inner points inside it. -/
theorem mem_interior_cell (hτ : τ ∈ K.faces) (h4 : τ.card = 4)
    (hτd : (τ : Set E) ⊆ cellBody Q pos d) (hx : x ∈ openFace τ) :
    x ∈ intrinsicInterior ℝ (cellBody Q pos d) := by
  refine mem_intrinsicInterior_of_notMem_frontier
    (convexHull_min hτd (convex_convexHull ℝ _) (openFace_subset_convexHull τ hx)) fun hf => ?_
  obtain ⟨e, -, hxe⟩ := mem_iUnion₂.1 (C.placed.frontier_cell d hf)
  have h2 := card_le_of_subset hτ ((C.facet e).coe_subset hτ hx hxe)
  rw [C.placed.finrank_facet] at h2
  omega

/-- A tetrahedron lies in one cell. -/
theorem cell_unique (hτ : τ ∈ K.faces) (h4 : τ.card = 4) (hd : (τ : Set E) ⊆ cellBody Q pos d)
    (he : (τ : Set E) ⊆ cellBody Q pos e) : Q.cellSetoid d e := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hτ)
  exact C.placed.cell_of_mem_inner d e ⟨x, C.mem_interior_cell hτ h4 hd hx,
    convexHull_min he (convex_convexHull ℝ _) (openFace_subset_convexHull τ hx)⟩

/-- A triangle lies in the polygons of one region and of the glued one. -/
theorem sameRegion_or_glue (hτ : τ ∈ K.faces) (h3 : τ.card = 3)
    (hd : (τ : Set E) ⊆ Tower.facet Q pos d) (he : (τ : Set E) ⊆ Tower.facet Q pos e) :
    Q.SameRegion d e ∨ Q.kind d = .glued ∧ Q.SameRegion (Q.glue d) e := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hτ)
  exact C.placed.region_of_mem_inner d e
    ⟨x, C.mem_interior_facet hτ h3 hd hx, mem_facet_of_subset he hx⟩

/-- In one cell a triangle lies in one polygon. -/
theorem sameRegion_of_cellSetoid (hτ : τ ∈ K.faces) (h3 : τ.card = 3)
    (hd : (τ : Set E) ⊆ Tower.facet Q pos d) (he : (τ : Set E) ⊆ Tower.facet Q pos e)
    (hc : Q.cellSetoid d e) : Q.SameRegion d e :=
  (C.sameRegion_or_glue hτ h3 hd he).resolve_right fun ⟨hk, hg⟩ =>
    C.placed.not_cellSetoid_glue hk
      (Setoid.trans' _ hc (Setoid.symm' _ (PatternedComplex.cellSetoid_of_sameRegion hg)))

omit [FiniteDimensional ℝ E] in
/-- A triangle of a cell is in one of its polygons or in no other cell. -/
theorem facet_or_unique (hτ : τ ∈ K.faces)
    (hd : (τ : Set E) ⊆ cellBody Q pos d) :
    (∃ e, Q.cellSetoid d e ∧ (τ : Set E) ⊆ Tower.facet Q pos e) ∨
      ∀ e, (τ : Set E) ⊆ cellBody Q pos e → Q.cellSetoid d e := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hτ)
  have hxd : x ∈ cellBody Q pos d :=
    convexHull_min hd (convex_convexHull ℝ _) (openFace_subset_convexHull τ hx)
  by_cases hf : x ∈ intrinsicFrontier ℝ (cellBody Q pos d)
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (C.placed.frontier_cell d hf)
    exact .inl ⟨e, he, (C.facet e).coe_subset hτ hx hxe⟩
  · exact .inr fun e he => C.placed.cell_of_mem_inner d e
      ⟨x, mem_intrinsicInterior_of_notMem_frontier hxd hf,
        convexHull_min he (convex_convexHull ℝ _) (openFace_subset_convexHull τ hx)⟩

/-- The links at a node are its cofaces in the set. -/
theorem links_at [DecidableEq E] (ha : a ∈ C.nodes A) :
    (C.links A).filter (a ⊆ ·) = cofacesIn A C.piece.finite a := by
  obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 ha
  obtain ⟨haK, hac, -⟩ := C.piece.mem_faces.1 haP
  ext τ
  rw [Finset.mem_filter, C.mem_links, mem_cofacesIn, ha₂]
  exact ⟨fun ⟨⟨hτ, h3, hτA⟩, haτ⟩ => ⟨(C.piece.mem_faces.1 hτ).1, h3, haτ, hτA⟩,
    fun ⟨hτ, h3, haτ, hτA⟩ =>
      ⟨⟨(C.piece.mem_faces_iff_of_subset haK hac hτ haτ).1 haP, h3, hτA⟩, haτ⟩⟩

/-- A node on the rim is in one link. -/
theorem card_linksAt_rim [DecidableEq E] (ha : a ∈ C.nodes (Tower.facet Q pos d))
    (hr : IsRimNode Q pos d a) : ((C.links (Tower.facet Q pos d)).filter (a ⊆ ·)).card = 1 := by
  obtain ⟨haP, ha₂, haA⟩ := C.mem_nodes.1 ha
  obtain ⟨e, hde, hae⟩ := hr
  obtain ⟨g, hgle, hg0⟩ := C.placed.exists_side e
  rw [← facet_congr hde] at hgle hg0
  have hne : ∃ y ∈ Tower.facet Q pos d, g y ≠ 0 := by
    by_contra! hall
    have hfr := Submodule.finrank_mono (R := ℝ)
      (vectorSpan_mono ℝ fun y hy => (hg0 y hy).1 (hall y hy))
    rw [C.placed.finrank_facet, finrank_vectorSpan_segment (C.placed.pos_flip_ne e)] at hfr
    omega
  rw [C.links_at ha]
  exact card_cofacesIn_eq_one C.piece.finite (C.facet d) (convex_convexHull ℝ _)
    (C.placed.finrank_facet d) (C.piece.mem_faces.1 haP).1 ha₂ haA
    (fun y hy => (hg0 y (haA hy)).2 (hae hy)) hgle hne

omit [FiniteDimensional ℝ E] in
/-- A node off the rim has its zero inside the polygon. -/
theorem mem_interior_of_not_rim (ha : a ∈ C.nodes (Tower.facet Q pos d))
    (hr : ¬ IsRimNode Q pos d a) :
    zeroPoint K h a ∈ intrinsicInterior ℝ (Tower.facet Q pos d) := by
  obtain ⟨haP, -, haA⟩ := C.mem_nodes.1 ha
  refine mem_intrinsicInterior_of_notMem_frontier
    (mem_facet_of_subset haA (C.zeroPoint_spec haP).1) fun hf => ?_
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (C.placed.frontier_region d hf)
  exact hr ⟨e, he, (C.side e).coe_subset (C.piece.mem_faces.1 haP).1 (C.zeroPoint_spec haP).1 hxe⟩

/-- A node off the rim is in two links. -/
theorem card_linksAt_inner [DecidableEq E] (ha : a ∈ C.nodes (Tower.facet Q pos d))
    (hr : ¬ IsRimNode Q pos d a) : ((C.links (Tower.facet Q pos d)).filter (a ⊆ ·)).card = 2 := by
  obtain ⟨haP, ha₂, haA⟩ := C.mem_nodes.1 ha
  have haK := (C.piece.mem_faces.1 haP).1
  obtain ⟨g, hg, hne⟩ := exists_affine_zero (a := (a : Set E)) (S := Tower.facet Q pos d) (by
    rw [C.placed.finrank_facet]; have := finrank_vectorSpan_face haK; omega)
  rw [C.links_at ha]
  exact card_cofacesIn_eq_two C.piece.finite (C.facet d) (convex_convexHull ℝ _)
    (C.placed.finrank_facet d) haK ha₂ haA hg (C.zeroPoint_spec haP).1
    (C.mem_interior_of_not_rim ha hr) hne

/-- The two crossed edges of a link. -/
theorem exists_nodes_of_link (hτ : τ ∈ C.links A) : ∃ p q, p ≠ q ∧ p ⊆ τ ∧ q ⊆ τ ∧
    p ∈ C.nodes A ∧ q ∈ C.nodes A ∧ ∀ c ∈ C.nodes A, c ⊆ τ → c = p ∨ c = q := by
  classical
  obtain ⟨hτP, h3, -⟩ := C.mem_links.1 hτ
  obtain ⟨p, q, hpq, hp, hq, hp₂, hq₂, hpc, hqc, hall⟩ :=
    (C.piece.mem_faces.1 hτP).2.1.exists_pair C.piece.ne_zero h3
  refine ⟨p, q, hpq, hp, hq, C.mem_nodes_of_link hτ hp hp₂ hpc,
    C.mem_nodes_of_link hτ hq hq₂ hqc, fun c hc hcτ => ?_⟩
  obtain ⟨hcP, hc₂, -⟩ := C.mem_nodes.1 hc
  exact hall c hcτ hc₂ (C.piece.mem_faces.1 hcP).2.1

/-- The graph of the links in a set. -/
def graph (A : Set E) : SimpleGraph ↥(C.nodes A) where
  Adj a b := a ≠ b ∧ ∃ τ ∈ C.links A, a.1 ⊆ τ ∧ b.1 ⊆ τ
  symm := ⟨fun _ _ ⟨hne, τ, hτ, ha, hb⟩ => ⟨hne.symm, τ, hτ, hb, ha⟩⟩
  loopless := ⟨fun _ hab => hab.1 rfl⟩

/-- Two nodes joined by links. -/
def Joined (A : Set E) (a b : Finset E) : Prop :=
  ∃ (ha : a ∈ C.nodes A) (hb : b ∈ C.nodes A), (C.graph A).Reachable ⟨a, ha⟩ ⟨b, hb⟩

omit [FiniteDimensional ℝ E] in
/-- Being joined is reflexive. -/
theorem joined_refl (ha : a ∈ C.nodes A) : C.Joined A a a := ⟨ha, ha, .refl _⟩

omit [FiniteDimensional ℝ E] C in
/-- Being joined is symmetric. -/
theorem Joined.symm {C : IsPlacedCut Q pos K h D} (hab : C.Joined A a b) : C.Joined A b a :=
  let ⟨ha, hb, hr⟩ := hab; ⟨hb, ha, hr.symm⟩

omit [FiniteDimensional ℝ E] C in
/-- Being joined is transitive. -/
theorem Joined.trans {C : IsPlacedCut Q pos K h D} {c : Finset E} (hab : C.Joined A a b)
    (hbc : C.Joined A b c) :
    C.Joined A a c :=
  let ⟨ha, _, hr⟩ := hab; let ⟨_, hc, hr'⟩ := hbc; ⟨ha, hc, hr.trans hr'⟩

omit [FiniteDimensional ℝ E] in
/-- The two nodes of a link are joined. -/
theorem joined_of_link (hτ : τ ∈ C.links A) (ha : a ⊆ τ) (hb : b ⊆ τ) (haA : a ∈ C.nodes A)
    (hbA : b ∈ C.nodes A) : C.Joined A a b := by
  by_cases hab : a = b
  · exact hab ▸ C.joined_refl haA
  · exact ⟨haA, hbA, SimpleGraph.Adj.reachable
      ⟨fun e => hab (congrArg Subtype.val e), τ, hτ, ha, hb⟩⟩

omit [FiniteDimensional ℝ E] in
/-- What links keep is constant on joined nodes. -/
theorem eq_of_joined {α : Type*} {g : Finset E → α}
    (hg : ∀ τ ∈ C.links A, ∀ a ∈ C.nodes A, ∀ b ∈ C.nodes A, a ⊆ τ → b ⊆ τ → g a = g b)
    (hab : C.Joined A a b) : g a = g b := by
  obtain ⟨ha, hb, ⟨w⟩⟩ := hab
  have key : ∀ u v : ↥(C.nodes A), (C.graph A).Walk u v → g u.1 = g v.1 := fun u v w => by
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨-, τ, hτ, h₁, h₂⟩ := hadj
      exact (hg τ hτ _ (Subtype.prop _) _ (Subtype.prop _) h₁ h₂).trans ih
  exact key _ _ w

open scoped Classical in
/-- The degree of a node counts its links. -/
theorem degree_graph (a : ↥(C.nodes A)) :
    (C.graph A).degree a = ((C.links A).filter (a.1 ⊆ ·)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : ∀ b ∈ (C.graph A).neighborFinset a,
      b ≠ a ∧ ∃ τ ∈ C.links A, a.1 ⊆ τ ∧ b.1 ⊆ τ ∧ a.1 ∪ b.1 = τ := by
    intro b hb
    obtain ⟨hne, τ, hτ, haτ, hbτ⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hb
    refine ⟨hne.symm, τ, hτ, haτ, hbτ,
      Finset.eq_of_subset_of_card_le (Finset.union_subset haτ hbτ) ?_⟩
    rw [(C.mem_links.1 hτ).2.1]
    by_contra! hlt
    have ha₂ := (C.mem_nodes.1 a.2).2.1
    have h₁ : a.1 = a.1 ∪ b.1 :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.union_eq_left.1 h₁.symm)
      (by rw [(C.mem_nodes.1 b.2).2.1, ha₂])).symm)
  refine Finset.card_bij (fun b _ => a.1 ∪ b.1) (fun b hb => ?_) (fun b hb c hc e => ?_)
    fun τ hτ => ?_
  · obtain ⟨-, τ, hτ, haτ, -, e⟩ := hmem b hb
    exact e ▸ Finset.mem_filter.2 ⟨hτ, haτ⟩
  · obtain ⟨hba, τ, hτ, haτ, hbτ, e₁⟩ := hmem b hb
    obtain ⟨hca, τ', -, -, hcτ, e₂⟩ := hmem c hc
    have hcτ' : c.1 ⊆ τ := by rw [← e₁, e, e₂]; exact hcτ
    obtain ⟨p, q, -, -, -, -, -, hall⟩ := C.exists_nodes_of_link hτ
    have hba' : b.1 ≠ a.1 := fun e' => hba (Subtype.ext e')
    have hca' : c.1 ≠ a.1 := fun e' => hca (Subtype.ext e')
    refine Subtype.ext ?_
    rcases hall _ a.2 haτ with ha | ha <;> rcases hall _ b.2 hbτ with hb' | hb' <;>
      rcases hall _ c.2 hcτ' with hc' | hc' <;>
      simp only [ha, hb', hc', ne_eq, not_true] at hba' hca' ⊢
  · obtain ⟨hτ, haτ⟩ := Finset.mem_filter.1 hτ
    obtain ⟨p, q, hpq, hp, hq, hpA, hqA, hall⟩ := C.exists_nodes_of_link hτ
    obtain ⟨b, hbA, hbτ, hab⟩ : ∃ b, b ∈ C.nodes A ∧ b ⊆ τ ∧ a.1 ≠ b := by
      by_cases hap : a.1 = p
      · exact ⟨q, hqA, hq, hap ▸ hpq⟩
      · exact ⟨p, hpA, hp, hap⟩
    have hadj : (⟨b, hbA⟩ : ↥(C.nodes A)) ∈ (C.graph A).neighborFinset a :=
      (SimpleGraph.mem_neighborFinset _ _ _).2
        ⟨fun e => hab (congrArg Subtype.val e), τ, hτ, haτ, hbτ⟩
    obtain ⟨-, τ', hτ', haτ', hbτ', e'⟩ := hmem _ hadj
    refine ⟨⟨b, hbA⟩, hadj, e'.trans ?_⟩
    rw [← e']
    exact Finset.eq_of_subset_of_card_le (Finset.union_subset haτ hbτ)
      (by rw [e', (C.mem_links.1 hτ).2.1, (C.mem_links.1 hτ').2.1])

/-- A node on the rim of a polygon is joined to exactly one other. -/
theorem existsUnique_end (ha : a ∈ C.nodes (Tower.facet Q pos d)) (hr : IsRimNode Q pos d a) :
    ∃! b, b ≠ a ∧ IsRimNode Q pos d b ∧ C.Joined (Tower.facet Q pos d) a b := by
  classical
  have hiff : ∀ v : ↥(C.nodes (Tower.facet Q pos d)),
      ((C.graph _).degree v = 1 ↔ IsRimNode Q pos d v.1) ∧
        ((C.graph _).degree v = 1 ∨ (C.graph _).degree v = 2) := fun v => by
    rw [C.degree_graph]
    by_cases hv : IsRimNode Q pos d v.1
    · simp [C.card_linksAt_rim v.2 hv, hv]
    · simp [C.card_linksAt_inner v.2 hv, hv]
  obtain ⟨b, ⟨hba, hb, hab⟩, huniq⟩ := DiscPattern.existsUnique_reachable_degree_one
    (fun v => (hiff v).2) (v := ⟨a, ha⟩) ((hiff ⟨a, ha⟩).1.2 hr)
  refine ⟨b.1, ⟨fun e => hba (Subtype.ext e), (hiff b).1.1 hb, ha, b.2, hab⟩, ?_⟩
  rintro c ⟨hca, hcr, _, hc, hac⟩
  exact congrArg Subtype.val (huniq ⟨c, hc⟩
    ⟨fun e => hca (congrArg Subtype.val e), (hiff ⟨c, hc⟩).1.2 hcr, hac⟩)

end IsPlacedCut

end LowDimensionalTopology.Tower

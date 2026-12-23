import Canon.Lemmas.Covering.SimplicialUniqueness

/-!
# Edge holonomies of quotient covering maps of a simplicial complex

For a quotient covering map of the realisation of a finite simplicial complex with chosen points
over the vertices, the edge holonomies (`AbstractSimplicialComplex.edgeHolonomy`) are flat: along
the three edges of a triangle of the complex they multiply (`edgeHolonomy_mul`). They are
preserved by continuous equivariant maps over the base that respect the chosen points
(`edgeHolonomy_eq_of_map`). When the vertices are linearly ordered, the edge holonomies along the
edges `i < j` determine all of them, so two quotient covering maps with the same holonomies along
the ordered edges are isomorphic (`exists_isHomeomorph_of_edgeHolonomy_eq_of_lt`).
-/

open Set Topology unitInterval

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) {G : Type*} [Group G]
  {E : Type*} [TopologicalSpace E] [MulAction G E] {p : E → K.stdRealization}
  {E' : Type*} [TopologicalSpace E'] [MulAction G E'] {p' : E' → K.stdRealization}

/-- The segment between two vertices of a face of the complex lies in the realisation. -/
theorem lineMap_vertex_vertex_mem_realization {f : Finset ι} (hf : f ∈ K.faces) {i j : ι}
    (hi : i ∈ f) (hj : j ∈ f) (t : I) :
    (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) + (t : ℝ) • (K.vertex j : ι → ℝ) ∈ K.stdRealization := by
  classical
  refine closedFace_subset_realization K hf (convex_closedFace f ?_ ?_ (sub_nonneg.mpr t.2.2)
    t.2.1 (sub_add_cancel _ _))
  · rw [coe_vertex]
    exact single_mem_closedFace hi
  · rw [coe_vertex]
    exact single_mem_closedFace hj

/-- If the segment between two vertices lies in the realisation, the two vertices lie in a
common face of the complex. -/
theorem exists_face_of_lineMap_vertex_vertex_mem {i j : ι}
    (h : ∀ t : I, (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) + (t : ℝ) • (K.vertex j : ι → ℝ) ∈
      K.stdRealization) : ∃ f ∈ K.faces, i ∈ f ∧ j ∈ f := by
  classical
  have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  obtain ⟨f, hf, hmem⟩ := mem_iUnion₂.mp (h ⟨1 / 2, hhalf⟩)
  have hnn : ∀ a b : ι, 0 ≤ (K.vertex a : ι → ℝ) b := fun a b => by
    rw [vertex_apply]
    split_ifs <;> norm_num
  refine ⟨f, hf, mem_of_mem_closedFace_of_ne_zero hmem ?_, mem_of_mem_closedFace_of_ne_zero hmem ?_⟩
  · have h1 : (K.vertex i : ι → ℝ) i = 1 := by rw [vertex_apply, if_pos rfl]
    have h2 := hnn j i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
    norm_num
    positivity
  · have h1 : (K.vertex j : ι → ℝ) j = 1 := by rw [vertex_apply, if_pos rfl]
    have h2 := hnn i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
    norm_num
    positivity

/-- The edge holonomy along an edge of the complex is the path transport along the straight
path between its vertices, relative to any choice of points of the fibres that extends the chosen
points over the vertices. -/
theorem edgeHolonomy_eq_pathTransport (hp : IsQuotientCoveringMap p G)
    (s : ∀ i, p ⁻¹' {K.vertex i}) (S : ∀ x, p ⁻¹' {x}) (hS : ∀ i, S (K.vertex i) = s i)
    (i j : ι) (h) :
    K.edgeHolonomy hp s i j =
      (hp.pathTransport S).toFun (K.linePath (K.vertex i) (K.vertex j) h) := by
  rw [edgeHolonomy, dif_pos h]
  change _ = hp.fiberEquivGroup (S (K.vertex j)) (hp.isCoveringMap.monodromy _ (S (K.vertex i)))
  rw [hS, hS]

/-- Edge holonomies are flat: along the edges between three vertices of a face of the complex
they multiply. -/
theorem edgeHolonomy_mul (hp : IsQuotientCoveringMap p G) (s : ∀ i, p ⁻¹' {K.vertex i})
    {f : Finset ι} (hf : f ∈ K.faces) {i j k : ι} (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ f) :
    K.edgeHolonomy hp s i j * K.edgeHolonomy hp s j k = K.edgeHolonomy hp s i k := by
  classical
  choose v hv using K.exists_mem_openStar
  have hS := K.sectionOfVertices_vertex hp s v hv
  have hmem : ∀ a ∈ f, (K.vertex a : ι → ℝ) ∈ closedFace f := fun a ha => by
    rw [coe_vertex]
    exact single_mem_closedFace ha
  have hseg : ∀ a ∈ f, ∀ b ∈ f, ∀ t : I, (1 - (t : ℝ)) • (K.vertex a : ι → ℝ) +
      (t : ℝ) • (K.vertex b : ι → ℝ) ∈ K.stdRealization := fun a ha b hb =>
    K.lineMap_vertex_vertex_mem_realization hf ha hb
  rw [K.edgeHolonomy_eq_pathTransport hp s _ hS i j (hseg i hi j hj),
    K.edgeHolonomy_eq_pathTransport hp s _ hS j k (hseg j hj k hk),
    K.edgeHolonomy_eq_pathTransport hp s _ hS i k (hseg i hi k hk)]
  exact K.map_linePath_mul _ hf (hmem i hi) (hmem j hj) (hmem k hk) _ _ _

/-- The edge holonomy from a vertex to itself is trivial. -/
theorem edgeHolonomy_self (hp : IsQuotientCoveringMap p G) (s : ∀ i, p ⁻¹' {K.vertex i})
    (i : ι) : K.edgeHolonomy hp s i i = 1 := by
  classical
  have h := K.edgeHolonomy_mul hp s (K.singleton_mem i) (Finset.mem_singleton_self i)
    (Finset.mem_singleton_self i) (Finset.mem_singleton_self i)
  exact mul_eq_left.mp h

/-- The edge holonomies along an edge in its two directions are inverse to each other. -/
theorem edgeHolonomy_mul_symm (hp : IsQuotientCoveringMap p G) (s : ∀ i, p ⁻¹' {K.vertex i})
    {f : Finset ι} (hf : f ∈ K.faces) {i j : ι} (hi : i ∈ f) (hj : j ∈ f) :
    K.edgeHolonomy hp s i j * K.edgeHolonomy hp s j i = 1 := by
  rw [K.edgeHolonomy_mul hp s hf hi hj hi, K.edgeHolonomy_self]

/-- A continuous map between the total spaces of two quotient covering maps of the realisation
that commutes with the projections and carries the chosen points over the vertices to the chosen
points preserves the edge holonomies. -/
theorem edgeHolonomy_eq_of_map (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) {φ : E → E'} (hφ : Continuous φ)
    (hφp : ∀ a, p' (φ a) = p a) (hφG : ∀ (g : G) (a : E), φ (g • a) = g • φ a)
    (s : ∀ i, p ⁻¹' {K.vertex i}) (s' : ∀ i, p' ⁻¹' {K.vertex i})
    (hs : ∀ i, φ (s i) = s' i) (i j : ι) :
    K.edgeHolonomy hp s i j = K.edgeHolonomy hp' s' i j := by
  unfold edgeHolonomy
  split_ifs with h
  · symm
    rw [hp'.fiberEquivGroup_eq_iff]
    have h1 := hp.isCoveringMap.map_monodromy hp'.isCoveringMap hφ hφp
      (.mk (K.linePath (K.vertex i) (K.vertex j) h)) (s i)
    have h2 : (⟨φ (s i), (hφp (s i)).trans (s i).2⟩ : p' ⁻¹' {K.vertex i}) = s' i :=
      Subtype.ext (hs i)
    rw [h2] at h1
    rw [← h1, ← hs j, ← hφG, hp.fiberEquivGroup_smul_self]
  · rfl

section Ordered

variable [LinearOrder ι]

/-- Two families of edge holonomies that agree along the edges `i < j` of the complex agree
everywhere. -/
theorem edgeHolonomy_eq_of_lt (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) (s : ∀ i, p ⁻¹' {K.vertex i})
    (s' : ∀ i, p' ⁻¹' {K.vertex i})
    (h : ∀ i j, i < j → {i, j} ∈ K.faces →
      K.edgeHolonomy hp s i j = K.edgeHolonomy hp' s' i j) (i j : ι) :
    K.edgeHolonomy hp s i j = K.edgeHolonomy hp' s' i j := by
  by_cases hseg : ∀ t : I, (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) +
      (t : ℝ) • (K.vertex j : ι → ℝ) ∈ K.stdRealization
  · obtain ⟨f, hf, hi, hj⟩ := K.exists_face_of_lineMap_vertex_vertex_mem hseg
    have hij : ({i, j} : Finset ι) ∈ K.faces :=
      (K.isRelLowerSet_faces hf).2 (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
        (Finset.insert_nonempty _ _)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact h i j hlt hij
    · rw [K.edgeHolonomy_self, K.edgeHolonomy_self]
    · have hji : ({j, i} : Finset ι) ∈ K.faces := by rwa [Finset.pair_comm]
      rw [eq_inv_of_mul_eq_one_left (K.edgeHolonomy_mul_symm hp s hf hi hj),
        eq_inv_of_mul_eq_one_left (K.edgeHolonomy_mul_symm hp' s' hf hi hj), h j i hgt hji]
  · rw [edgeHolonomy, dif_neg hseg, edgeHolonomy, dif_neg hseg]

/-- Two quotient covering maps of the realisation of a simplicial complex with linearly ordered
vertices, for the same group and with chosen points over the vertices, that have the same
holonomies along the edges `i < j` of the complex are isomorphic: there is a homeomorphism over
the realisation that commutes with the group and carries the chosen points to the chosen
points. -/
theorem exists_isHomeomorph_of_edgeHolonomy_eq_of_lt (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) (s : ∀ i, p ⁻¹' {K.vertex i})
    (s' : ∀ i, p' ⁻¹' {K.vertex i})
    (h : ∀ i j, i < j → {i, j} ∈ K.faces →
      K.edgeHolonomy hp s i j = K.edgeHolonomy hp' s' i j) :
    ∃ φ : E → E', IsHomeomorph φ ∧ (∀ a, p' (φ a) = p a) ∧
      (∀ (g : G) (a : E), φ (g • a) = g • φ a) ∧ ∀ i, φ (s i) = s' i :=
  K.exists_isHomeomorph_of_edgeHolonomy_eq hp hp' s s' (K.edgeHolonomy_eq_of_lt hp hp' s s' h)

end Ordered

end AbstractSimplicialComplex

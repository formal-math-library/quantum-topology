/-
Tests for piecewise linear links.
-/
import Canon.Lemmas.SharedLemmasB.FiniteTriangulations
import Canon.Lemmas.ComparisonTheorems.TameLink.CrossPolytope
import Canon.Lemmas.ComparisonTheorems.TameLink.CrossingCircles
import Canon.Lemmas.ComparisonTheorems.TameLink.Submanifold
import Canon.Lemmas.ComparisonTheorems.TameLink.WildChain
import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.FurtherNotions.TameLink
import Canon.Published2.Triangulation.LinkEdges

/-!
# Tests for piecewise linear links

The piecewise linear links are the closed 1-manifolds among the unions of simplices.  So the
condition at the vertices holds for the edges of every triangulation that make up the link.  The
complex may lie in any Euclidean space, with any finite polyhedron homeomorphic to the space.

In the 3-sphere a great circle and the Hopf link are piecewise linear links.  Two great circles with
common points are not, and neither are all simple closed curves.
-/

namespace ComparisonTheorems.PLLinkTests

open Set Topology Metric Geometry TameLink SharedLemmasB.FiniteTriangulations
  AbstractSimplicialComplex

variable {W : Type*} [TopologicalSpace W] {L : Set W}

/-! ### Closed 1-manifolds -/

/-- The piecewise linear links are the unions of simplices of triangulations that are closed
1-manifolds. -/
theorem isPLLink_iff_isClosedManifold : IsPLLink L ↔ ∃ T : TriangulationB W,
    (∃ S ⊆ T.faces, ⋃ s ∈ S, T.simplex s = L) ∧ TopManifold.IsClosedManifold 1 L :=
  exists_congr fun T => (isClosedManifold_one_iff T).symm

/-- A point is no piecewise linear link. -/
theorem not_isPLLink_singleton (x : W) : ¬ IsPLLink {x} := fun h => by
  obtain ⟨-, -, h⟩ := isPLLink_iff_isClosedManifold.1 h
  exact not_isOpen_singleton_of_isClosedManifold h default (isOpen_discrete _)

/-- An arc is no piecewise linear link. -/
theorem not_isPLLink_range {f : unitInterval → W} (hf : IsEmbedding f) : ¬ IsPLLink (range f) :=
  fun h => by
    obtain ⟨-, -, h⟩ := isPLLink_iff_isClosedManifold.1 h
    exact TopManifold.not_isClosedManifold_unitInterval (h.of_homeomorph hf.toHomeomorph.symm)

/-- Homeomorphisms preserve piecewise linear links. -/
theorem isPLLink_image {W' : Type*} [TopologicalSpace W'] (f : W ≃ₜ W') (h : IsPLLink L) :
    IsPLLink (f '' L) := by
  obtain ⟨T, P, hP, h2, rfl⟩ := h
  refine ⟨{ T with toHomeomorph := T.toHomeomorph.trans f }, P, hP, h2, ?_⟩
  rw [image_iUnion₂]
  exact iUnion₂_congr fun e _ => image_comp f T.toHomeomorph _

/-- The empty set is a piecewise linear link of every triangulable space, and of no other. -/
theorem isPLLink_empty_iff : IsPLLink (∅ : Set W) ↔ Nonempty (TriangulationB W) :=
  ⟨fun ⟨T, _⟩ => ⟨T⟩, fun ⟨T⟩ => ⟨T, ∅, by simp, by simp, by simp⟩⟩

/-! ### The edges of a link -/

/-- The conditions on the edges are those of `Published2.Triangulation.RealizesLink`. -/
theorem realizesLink_iff {T : TriangulationB W} {P : Finset (Finset (Fin T.numVertices))} :
    Published2.Triangulation.RealizesLink T P L ↔ (∀ e ∈ P, e ∈ T.faces ∧ e.card = 2) ∧
      (∀ e ∈ P, ∀ v ∈ e, {e' ∈ P | v ∈ e'}.card = 2) ∧ ⋃ e ∈ P, T.simplex e = L := by
  refine ⟨fun h => ⟨h.isEdge, fun e he v hv => ?_, h.iUnion_eq⟩,
    fun h => ⟨h.1, fun v => ?_, h.2.2⟩⟩
  · exact (h.card_vertex v).resolve_right
      (Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hv⟩⟩).ne'
  · obtain h0 | ⟨e, he⟩ := {e ∈ P | v ∈ e}.eq_empty_or_nonempty
    · exact .inr (h0 ▸ Finset.card_empty)
    · exact .inl (h.2.1 e (Finset.mem_filter.1 he).1 v (Finset.mem_filter.1 he).2)

/-- A simplex in a union of simplices is a face of one of them. -/
theorem exists_subset_of_simplex_subset {T : TriangulationB W} {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) {P : Finset (Finset (Fin T.numVertices))}
    (h : T.simplex s ⊆ ⋃ e ∈ P, T.simplex e) : ∃ e ∈ P, s ⊆ e := by
  have hne := T.nonempty_of_mem s hs
  have hb : (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∈ stdSimplex ℝ (Fin T.numVertices) ∧
      ∀ i ∉ s, (fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0) i = 0 := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
    · dsimp only
      split_ifs <;> positivity
    · simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hne.card_pos.ne')
  obtain ⟨e, he, y, hy, hyb⟩ := mem_iUnion₂.1
    (h ⟨⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0, mem_iUnion₂.2 ⟨s, hs, hb⟩⟩, hb, rfl⟩)
  obtain rfl := T.toHomeomorph.injective hyb
  refine ⟨e, he, fun i hi => ?_⟩
  by_contra hi'
  have h0 : (if i ∈ s then (s.card : ℝ)⁻¹ else 0) = 0 := hy.2 i hi'
  simp [hi, hne.ne_empty] at h0

/-- When edges of any triangulation make up a piecewise linear link, two of them or none meet at
each vertex. -/
theorem realizesLink_of_isPLLink (h : IsPLLink L) {T : TriangulationB W}
    {P : Finset (Finset (Fin T.numVertices))} (hP : ∀ e ∈ P, e ∈ T.faces ∧ e.card = 2)
    (hL : ⋃ e ∈ P, T.simplex e = L) : Published2.Triangulation.RealizesLink T P L := by
  obtain ⟨-, -, h⟩ := isPLLink_iff_isClosedManifold.1 h
  obtain ⟨Q, hQ, h2, hQL⟩ := (isClosedManifold_one_iff T).1 ⟨⟨P, fun e he => (hP e he).1, hL⟩, h⟩
  have key : ∀ {P Q : Finset (Finset (Fin T.numVertices))}, (∀ e ∈ P, e ∈ T.faces ∧ e.card = 2) →
      (∀ e ∈ Q, e ∈ T.faces ∧ e.card = 2) → ⋃ e ∈ P, T.simplex e ⊆ ⋃ e ∈ Q, T.simplex e → P ⊆ Q :=
    fun hP hQ h e he => by
      obtain ⟨e', he', hee'⟩ := exists_subset_of_simplex_subset (hP e he).1
        ((subset_biUnion_of_mem (u := fun e => T.simplex e) he).trans h)
      rwa [Finset.eq_of_subset_of_card_le hee' ((hQ e' he').2.trans (hP e he).2.symm).le]
  obtain rfl : P = Q := (key hP hQ (hL.trans hQL.symm).subset).antisymm
    (key hQ hP (hQL.trans hL.symm).subset)
  exact realizesLink_iff.2 ⟨hP, h2, hL⟩

/-! ### Complexes in Euclidean spaces -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A placement of the vertices carries simplices to convex hulls. -/
theorem image_convexHull {T : TriangulationB W} {S : SpaceTriangulation W E}
    {Φ : Fin T.numVertices → E} (h : Agree T S Φ) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) :
    S.homeo '' {z | z.1 ∈ convexHull ℝ (Φ '' s)} = T.simplex s := by
  classical
  have hc : convexHull ℝ (Φ '' s) ⊆ S.complex.space := by
    rw [← Finset.coe_image]
    exact S.complex.convexHull_subset_space
      ((h.isPlacement.2 _).2 ⟨s, hs, Finset.coe_image⟩)
  rw [← TriangulationB.linearCombination_image_closedFace] at hc ⊢
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, hz⟩, rfl⟩
    exact ⟨⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩, hy,
      (h.homeo_eq ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩ z hz.symm).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨_, hc ⟨_, hy, rfl⟩⟩, ⟨_, hy, rfl⟩, h.homeo_eq y _ rfl⟩

/-- Edges of a triangulation form a piecewise linear link when their placed copies do. -/
theorem edges_iff [DecidableEq E] {T : TriangulationB W} {S : SpaceTriangulation W E}
    {Φ : Fin T.numVertices → E} (h : Agree T S Φ) (P : Finset (Finset (Fin T.numVertices))) :
    ((∀ e ∈ P, e ∈ T.faces ∧ e.card = 2) ∧ (∀ e ∈ P, ∀ v ∈ e, {e' ∈ P | v ∈ e'}.card = 2) ∧
        ⋃ e ∈ P, T.simplex e = L) ↔
      (∀ e ∈ P.image (Finset.image Φ), e ∈ S.complex.faces ∧ e.card = 2) ∧
        (∀ e ∈ P.image (Finset.image Φ), ∀ v ∈ e,
          {e' ∈ P.image (Finset.image Φ) | v ∈ e'}.card = 2) ∧
        S.homeo '' {z | ∃ e ∈ P.image (Finset.image Φ), z.1 ∈ convexHull ℝ (e : Set E)} = L := by
  have hi := h.isPlacement.1
  have hf : ∀ e : Finset (Fin T.numVertices), e.image Φ ∈ S.complex.faces ↔ e ∈ T.faces := by
    intro e
    rw [h.isPlacement.2]
    refine ⟨fun ⟨s, hs, h'⟩ => ?_, fun he => ⟨e, he, Finset.coe_image⟩⟩
    rw [Finset.coe_image] at h'
    exact (Finset.coe_injective (hi.image_injective h')) ▸ hs
  have hcard : ∀ v, {e' ∈ P.image (Finset.image Φ) | Φ v ∈ e'}.card = {e' ∈ P | v ∈ e'}.card := by
    intro v
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Finset.image_injective hi)]
    simp [hi.mem_finset_image]
  rw [Finset.forall_mem_image, Finset.forall_mem_image]
  simp only [Finset.forall_mem_image, hf, Finset.card_image_of_injective _ hi, hcard]
  refine and_congr_right fun hP => and_congr_right fun _ => ?_
  rw [show {z : S.complex.Polyhedron | ∃ e ∈ P.image (Finset.image Φ),
      z.1 ∈ convexHull ℝ (e : Set E)} = ⋃ e ∈ P, {z | z.1 ∈ convexHull ℝ (Φ '' e)} by
    ext z; simp, image_iUnion₂]
  rw [iUnion₂_congr fun e he => image_convexHull h (hP e he).1]

/-- The complex may be given in a Euclidean space. -/
theorem isPLLink_iff_exists_complex : IsPLLink L ↔
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (h : K.space ≃ₜ W)
      (P : Finset (Finset (EuclideanSpace ℝ (Fin n)))), K.faces.Finite ∧
        (∀ e ∈ P, e ∈ K.faces ∧ e.card = 2) ∧
          (∀ e ∈ P, ∀ v ∈ e, {e' | e' ∈ P ∧ v ∈ e'}.ncard = 2) ∧
            h '' {x | ∃ e ∈ P, x.1 ∈ convexHull ℝ (e : Set (EuclideanSpace ℝ (Fin n)))} = L := by
  have key : ∀ {n : ℕ} (P : Finset (Finset (EuclideanSpace ℝ (Fin n)))) (v),
      {e' | e' ∈ P ∧ v ∈ e'}.ncard = {e' ∈ P | v ∈ e'}.card := fun P v => by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [key]
  constructor
  · rintro ⟨T, P, hP⟩
    obtain ⟨S, hS⟩ := exists_spaceTriangulation T
    have h := (edges_iff hS P).1 hP
    refine ⟨_, S.complex, Homeomorph.ofTopologyEq S.homeo
      (SimplicialComplex.iSup_coinduced_eq_of_finite hS.finite).symm rfl,
      P.image (Finset.image fun i => EuclideanSpace.single i 1), hS.finite, h.1, h.2.1, ?_⟩
    rw [← h.2.2]
    exact image_congr fun x _ => Homeomorph.ofTopologyEq_apply S.homeo _ _ x
  · rintro ⟨n, K, h, P, hK, hP⟩
    let S : SpaceTriangulation W (EuclideanSpace ℝ (Fin n)) :=
      ⟨K, Homeomorph.ofTopologyEq h (SimplicialComplex.iSup_coinduced_eq_of_finite hK) rfl⟩
    obtain ⟨T, Φ, hT⟩ := exists_triangulation S hK
    have hPQ : (Finset.univ.filter fun e => e.image Φ ∈ P).image (Finset.image Φ) = P := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨e, he, h'⟩ => h' ▸ he, fun ht => ?_⟩
      obtain ⟨s, -, hs⟩ := (hT.isPlacement.2 t).1 (hP.1 t ht).1
      rw [← Finset.coe_image, Finset.coe_inj] at hs
      exact ⟨s, hs ▸ ht, hs.symm⟩
    refine ⟨T, Finset.univ.filter fun e => e.image Φ ∈ P, (edges_iff hT _).2 ?_⟩
    rw [hPQ]
    refine ⟨hP.1, hP.2.1, ?_⟩
    rw [← hP.2.2]
    exact image_congr fun x _ => Homeomorph.ofTopologyEq_apply h _ rfl x

/-! ### Links in the 3-sphere -/

/-- A great circle of the 3-sphere is a piecewise linear link. -/
theorem isPLLink_greatCircle :
    IsPLLink {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} :=
  ⟨crossPolytope 4, firstSquare, fun e he => isEdge_squares e (Finset.mem_union_left _ he),
    card_firstSquare, iUnion_firstSquare⟩

/-- The Hopf link, two great circles in complementary planes, is one. -/
theorem isPLLink_hopfLink : IsPLLink {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    x.1 2 = 0 ∧ x.1 3 = 0 ∨ x.1 0 = 0 ∧ x.1 1 = 0} :=
  ⟨crossPolytope 4, firstSquare ∪ secondSquare, isEdge_squares, fun _ _ v _ => card_squares v,
    iUnion_squares⟩

/-- Two great circles with common points are none. -/
theorem not_isPLLink_crossingCircles : ¬ IsPLLink {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    x.1 2 = 0 ∧ x.1 3 = 0 ∨ x.1 1 = 0 ∧ x.1 3 = 0} := fun h => by
  obtain ⟨-, -, h⟩ := isPLLink_iff_isClosedManifold.1 h
  exact not_isClosedManifold_crossingCircles h

/-- Some simple closed curve, with infinitely many wild points, is none. -/
theorem exists_isEmbedding_not_isPLLink : ∃ f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    IsEmbedding f ∧ ¬ IsPLLink (range f) :=
  exists_isEmbedding_iUnion_edges_ne.imp fun _ h =>
    ⟨h.1, fun ⟨T, P, hP, _, hL⟩ => h.2 T P (fun e he => (hP e he).2) hL⟩

end ComparisonTheorems.PLLinkTests

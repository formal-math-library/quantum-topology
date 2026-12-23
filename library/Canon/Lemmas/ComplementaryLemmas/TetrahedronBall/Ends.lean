/-
Two disjoint discs in the boundary of the tetrahedron, as complexes.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.Subdivision
import Canon.Lemmas.SimplicialComplex.Discs
import Canon.Lemmas.SimplicialComplex.HalvedSegment

/-!
# Two discs in the boundary of the tetrahedron

The face of the tetrahedron opposite to the first vertex, and the three triangles which the
midpoints of the edges at the first vertex cut off there, are two disjoint discs in the boundary.
Both are combinatorial surfaces with boundary; the first is a subcomplex of the boundary and the
second one of a subdivision of it.

## Main results

* `ComplementaryLemmas.TetrahedronBall.mem_space_boundary`: the points of the boundary.
* `ComplementaryLemmas.TetrahedronBall.face`, `ComplementaryLemmas.TetrahedronBall.corner`: the two discs.
* `ComplementaryLemmas.TetrahedronBall.exists_corner_le`: the subdivision which contains the second disc.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Manifold
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.TetrahedronBall

/-- In a standard realisation, a vertex whose link is a copy of the path with two edges has a
combinatorial segment as its link. -/
theorem isCombinatorialBall_link_of_path {ι : Type*} [Finite ι] [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) (i : ι) {f : Fin 3 → ι} (hf : Function.Injective f)
    (h : ∀ u : Finset ι, u ∈ (twoEdges.map f).faces ↔
      u ∈ P.faces ∧ Disjoint {i} u ∧ {i} ∪ u ∈ P.faces) :
    ((onFinsupp (𝕜 := ℝ) P).link {Finsupp.single i 1}).IsCombinatorialBall 1 := by
  rw [link_single_onFinsupp P _ i h]
  obtain ⟨Ψ, hΨ⟩ := (Finsupp.lmapDomain ℝ ℝ f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Finsupp.mapDomain_injective hf))
  have h1 : BijOn foldTwoEdges (onFinsupp (𝕜 := ℝ) twoEdges).space (stdSimplex 1).space :=
    image_foldTwoEdges ▸ injOn_foldTwoEdges.bijOn_image
  exact ⟨PLEquiv.ofLinearBijOn (finite_faces_onFinsupp _) (finite_faces_onFinsupp _)
    (foldTwoEdges ∘ₗ Ψ)
    (h1.comp (bijOn_leftInverse_lmapDomain twoEdges Ψ fun x => LinearMap.congr_fun hΨ x))⟩

/-- The faces of the cone over the boundary of a triangle which span a face with a corner of the
triangle form a path through the apex. -/
theorem link_conedTriangle_corner : ∀ i : Fin 4, i ≠ 3 → ∃ f : Fin 3 → Fin 4,
    Function.Injective f ∧ ∀ u : Finset (Fin 4),
      (∃ w : Finset (Fin 3), (w.Nonempty ∧ (w ⊆ {0, 1} ∨ w ⊆ {1, 2})) ∧ w.image f = u) ↔
        (u.Nonempty ∧ u ≠ Finset.univ ∧ u ≠ {0, 1, 2}) ∧ Disjoint {i} u ∧
          ({i} ∪ u).Nonempty ∧ {i} ∪ u ≠ Finset.univ ∧ {i} ∪ u ≠ {0, 1, 2} := by
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  exacts [⟨![1, 3, 2], by decide, by decide⟩, ⟨![0, 3, 2], by decide, by decide⟩,
    ⟨![0, 3, 1], by decide, by decide⟩]

/-- The faces of the cone over the boundary of a triangle which span a face with the apex form
the boundary of the triangle. -/
theorem link_conedTriangle_apex : ∀ u : Finset (Fin 4),
    (∃ w : Finset (Fin 3), (w.Nonempty ∧ w ≠ Finset.univ) ∧ w.image ![(0 : Fin 4), 1, 2] = u) ↔
      (u.Nonempty ∧ u ≠ Finset.univ ∧ u ≠ {0, 1, 2}) ∧ Disjoint {3} u ∧
        ({3} ∪ u).Nonempty ∧ {3} ∪ u ≠ Finset.univ ∧ {3} ∪ u ≠ {0, 1, 2} := by
  decide

/-- The cone over the boundary of a triangle is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_conedTriangle :
    (onFinsupp (𝕜 := ℝ) conedTriangle).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨i, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  by_cases hi : i = 3
  · subst hi
    exact Or.inl (isCombinatorialSphere_link_of_triangle conedTriangle 3 (by decide)
      link_conedTriangle_apex)
  · obtain ⟨f, hf, h⟩ := link_conedTriangle_corner i hi
    exact Or.inr (isCombinatorialBall_link_of_path conedTriangle i hf h)

/-- In the standard triangle the faces which span a face with a vertex are those of the opposite
edge. -/
theorem link_stdSimplex_two_aux : ∀ (k : Fin 3) (u : Finset (Fin 3)),
    (∃ w : Finset (Fin 2), w.Nonempty ∧ w.image k.succAbove = u) ↔
      u.Nonempty ∧ Disjoint {k} u ∧ ({k} ∪ u).Nonempty := by
  decide

/-- The standard triangle is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_stdSimplex_two :
    (stdSimplex 2).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [SimplicialComplex.stdSimplex, link_single_onFinsupp ⊤
    ((⊤ : PreAbstractSimplicialComplex (Fin 2)).map k.succAbove) k (link_stdSimplex_two_aux k)]
  exact Or.inr (nonempty_plEquiv_onFinsupp_map ⊤ (Fin.succAbove_right_injective (p := k)))

open scoped Classical in
/-- The faces of the boundary of the tetrahedron are the proper nonempty sets of vertices. -/
theorem mem_faces_boundary (t : Finset (EuclideanSpace ℝ (Fin 4))) : t ∈
    (complex.boundary 3).faces ↔
    ∃ u : Finset (Fin 4), (u.Nonempty ∧ u ≠ Finset.univ) ∧ u.image vertex = t := by
  have hc : ∀ u : Finset (Fin 4), (u.image vertex).card = u.card :=
    fun u => Finset.card_image_of_injective u vertex_injective
  constructor
  · rintro ⟨ht, w, hw, htw, hwc, -⟩
    obtain ⟨u, hu, rfl⟩ := (mem_faces t).1 ht
    obtain ⟨u', -, rfl⟩ := (mem_faces w).1 hw
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rintro rfl
    have := Finset.card_le_card htw
    rw [hwc, hc] at this
    simp at this
  · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k ∉ u := by
      by_contra h
      push Not at h
      exact hu' (Finset.eq_univ_iff_forall.2 h)
    have huk : u ⊆ Finset.univ.erase k := fun j hj =>
      Finset.mem_erase.2 ⟨fun h => hk (h ▸ hj), Finset.mem_univ j⟩
    have huniv : ∀ v : Finset (Fin 4), v.card = 4 → v = Finset.univ := by decide
    refine ⟨(mem_faces _).2 ⟨u, hu, rfl⟩, (Finset.univ.erase k).image vertex,
      (mem_faces _).2 ⟨_, hu.mono huk, rfl⟩, Finset.image_subset_image huk, ?_,
      Finset.univ.image vertex, ⟨(mem_faces _).2 ⟨_, Finset.univ_nonempty, rfl⟩,
        Finset.image_subset_image (Finset.subset_univ _), ?_⟩, ?_⟩
    · rw [hc, Finset.card_erase_of_mem (Finset.mem_univ k)]
      rfl
    · rw [hc]
      rfl
    · rintro w ⟨hw, -, hwc⟩
      obtain ⟨v, -, rfl⟩ := (mem_faces w).1 hw
      rw [huniv v (by rw [← hc, hwc])]

open scoped Classical in
/-- The boundary of the tetrahedron is the image of the boundary of the standard simplex. -/
theorem boundary_complex : complex.boundary 3 =
    (stdSimplexBoundary 3).imageOfInjOn coords.toLinearMap coords.injective.injOn := by
  refine SimplicialComplex.ext (Set.ext fun t => ?_)
  rw [mem_faces_boundary, mem_faces_imageOfInjOn]
  have hi : ∀ u : Finset (Fin 4), (u.image fun i => Finsupp.single i (1 : ℝ)).image
      coords.toLinearMap = u.image vertex := fun u => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => coords_single i
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, hi u⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (hi u).symm⟩

open scoped Classical in
/-- The boundary of the tetrahedron consists of its points with a vanishing coordinate. -/
theorem mem_space_boundary (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ (complex.boundary 3).space ↔ p ∈ complex.space ∧ ∃ i, p i = 0 := by
  rw [boundary_complex, space_imageOfInjOn, mem_space]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, i, hi⟩ := (mem_space_stdSimplexBoundary 3 x).1 hx
    exact ⟨⟨h0, h1⟩, i, hi⟩
  · rintro ⟨⟨h0, h1⟩, i, hi⟩
    exact ⟨coords.symm p, (mem_space_stdSimplexBoundary 3 _).2 ⟨h0, h1, i, hi⟩,
      coords.apply_symm_apply p⟩

/-! ### The bottom disc: the face opposite to the first vertex -/

/-- The linear map onto the face of the tetrahedron opposite to the first vertex. -/
def faceMap : (Fin (2 + 1) →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  coords.toLinearMap ∘ₗ Finsupp.lmapDomain ℝ ℝ Fin.succ

/-- The map onto the face is injective. -/
theorem faceMap_injective : Function.Injective faceMap :=
  coords.injective.comp (Finsupp.mapDomain_injective (Fin.succ_injective 3))

/-- The first coordinate vanishes on the face. -/
theorem faceMap_apply_zero (x : Fin (2 + 1) →₀ ℝ) : faceMap x 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- The other coordinates on the face. -/
theorem faceMap_apply_succ (x : Fin (2 + 1) →₀ ℝ) (i : Fin 3) : faceMap x i.succ = x i :=
  Finsupp.mapDomain_apply (Fin.succ_injective 3) _ _

/-- The vertices of the face. -/
theorem faceMap_single (i : Fin 3) : faceMap (Finsupp.single i 1) = vertex i.succ := by
  rw [faceMap, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact coords_single i.succ

open scoped Classical in
/-- The face of the tetrahedron opposite to the first vertex. -/
def face : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (stdSimplex 2).imageOfInjOn faceMap faceMap_injective.injOn

open scoped Classical in
/-- The face is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_face : face.IsCombinatorialManifoldWithBoundary 2 :=
  isCombinatorialManifoldWithBoundary_stdSimplex_two.imageOfInjOn _ faceMap_injective

open scoped Classical in
/-- The face belongs to the boundary of the tetrahedron. -/
theorem face_le : face ≤ complex.boundary 3 := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine (mem_faces_boundary _).2 ⟨u.image Fin.succ, ⟨hu.image _, fun h => ?_⟩, ?_⟩
  · have h0 : (0 : Fin 4) ∈ u.image Fin.succ := h ▸ Finset.mem_univ _
    simp at h0
  · rw [Finset.image_image]
    exact (Finset.image_congr fun i _ => (faceMap_single i).symm).trans Finset.image_image.symm

/-- The face consists of the points of the tetrahedron whose first coordinate vanishes. -/
theorem mem_space_face (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ face.space ↔ p ∈ complex.space ∧ p 0 = 0 := by
  classical
  rw [face, space_imageOfInjOn, mem_space]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hx
    refine ⟨⟨fun i => ?_, ?_⟩, faceMap_apply_zero x⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [faceMap_apply_zero]
      · rw [faceMap_apply_succ]
        exact h0 j
    · rw [Fin.sum_univ_succ, faceMap_apply_zero, zero_add, ← h1]
      exact Finset.sum_congr rfl fun j _ => faceMap_apply_succ x j
  · rintro ⟨⟨h0, h1⟩, h⟩
    rw [Fin.sum_univ_succ, h, zero_add] at h1
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => p i.succ, (mem_space_onFinsupp _ _).2
      ⟨Finset.univ, Finset.univ_nonempty, fun i => h0 i.succ, h1,
        fun i hi => absurd (Finset.mem_univ i) hi⟩, ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [faceMap_apply_zero, h]
    · exact faceMap_apply_succ _ j

/-! ### The top disc: the corner at the first vertex -/

/-- The linear map that takes the apex of the cone over the boundary of a triangle to the first
vertex of the tetrahedron and the corners of the triangle to the midpoints of the edges there. -/
def cornerMap : (Fin 4 →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x 3 + (x 0 + x 1 + x 2) / 2, x 0 / 2, x 1 / 2, x 2 / 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

/-- The coordinates on the corner. -/
theorem cornerMap_apply (x : Fin 4 →₀ ℝ) :
    cornerMap x = !₂[x 3 + (x 0 + x 1 + x 2) / 2, x 0 / 2, x 1 / 2, x 2 / 2] := rfl

/-- The map onto the corner is injective. -/
theorem cornerMap_injective : Function.Injective cornerMap := fun x y h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h
  have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) h
  simp [cornerMap_apply] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> linarith

open scoped Classical in
/-- The three triangles which the midpoints of the edges at the first vertex of the tetrahedron
cut off from the faces there. -/
def corner : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (onFinsupp conedTriangle).imageOfInjOn cornerMap cornerMap_injective.injOn

open scoped Classical in
/-- The corner is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_corner :
    corner.IsCombinatorialManifoldWithBoundary 2 :=
  isCombinatorialManifoldWithBoundary_conedTriangle.imageOfInjOn _ cornerMap_injective

/-- A set of vertices of the cone over the boundary of a triangle is a face when it misses a
corner of the triangle. -/
theorem mem_conedTriangle_iff : ∀ s : Finset (Fin 4), s.Nonempty →
    ((s.Nonempty ∧ s ≠ Finset.univ ∧ s ≠ {0, 1, 2}) ↔ ∃ i, i ≠ 3 ∧ i ∉ s) := by
  decide

/-- The corner consists of the points of the tetrahedron whose first coordinate is at least `1/2`
and which have another coordinate that vanishes. -/
theorem mem_space_corner (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ corner.space ↔ p ∈ complex.space ∧ 2⁻¹ ≤ p 0 ∧ ∃ i, i ≠ 0 ∧ p i = 0 := by
  classical
  rw [corner, space_imageOfInjOn, mem_space]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, h2⟩ := (mem_space_onFinsupp_iff_sum _ x).1 hx
    obtain ⟨i, hi, hix⟩ := (mem_conedTriangle_iff _ (support_nonempty_of_sum_eq_one h1)).1 h2
    rw [Finsupp.notMem_support_iff] at hix
    rw [Fin.sum_univ_four] at h1
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    refine ⟨⟨fun j => ?_, ?_⟩, ?_, ?_⟩
    · fin_cases j <;> simp [cornerMap_apply] <;> linarith
    · simp [cornerMap_apply, Fin.sum_univ_four]
      linarith
    · simp [cornerMap_apply]
      linarith
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 :=
        (by decide : ∀ i : Fin 4, i ≠ 3 → i = 0 ∨ i = 1 ∨ i = 2) i hi
      exacts [⟨1, by decide, by simp [cornerMap_apply, hix]⟩,
        ⟨2, by decide, by simp [cornerMap_apply, hix]⟩,
        ⟨3, by decide, by simp [cornerMap_apply, hix]⟩]
  · rintro ⟨⟨h0, h1⟩, h2, i, hi, hp⟩
    rw [Fin.sum_univ_four] at h1
    set x : Fin 4 →₀ ℝ := Finsupp.equivFunOnFinite.symm ![2 * p 1, 2 * p 2, 2 * p 3, 2 * p 0 - 1]
      with hx
    have x0 : x 0 = 2 * p 1 := rfl
    have x1 : x 1 = 2 * p 2 := rfl
    have x2 : x 2 = 2 * p 3 := rfl
    have x3 : x 3 = 2 * p 0 - 1 := rfl
    have hs : ∑ j, x j = 1 := by
      rw [Fin.sum_univ_four, x0, x1, x2, x3]
      linarith
    refine ⟨x, (mem_space_onFinsupp_iff_sum _ x).2 ⟨fun j => ?_, hs,
      (mem_conedTriangle_iff _ (support_nonempty_of_sum_eq_one hs)).2 ?_⟩, ?_⟩
    · have a1 := h0 1
      have a2 := h0 2
      have a3 := h0 3
      fin_cases j <;> simp [x0, x1, x2, x3] <;> linarith
    · simp only [Finsupp.notMem_support_iff]
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 :=
        (by decide : ∀ i : Fin 4, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3) i hi
      exacts [⟨0, by decide, by rw [x0, hp, mul_zero]⟩, ⟨1, by decide, by rw [x1, hp, mul_zero]⟩,
        ⟨2, by decide, by rw [x2, hp, mul_zero]⟩]
    · ext j
      fin_cases j <;> simp [cornerMap_apply, x0, x1, x2, x3]
      linarith

/-! ### The boundary, subdivided at the midpoints of the edges at the first vertex -/

/-- The weights of the midpoint of an edge. -/
def midWeights (a b : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →₀ ℝ :=
    Finsupp.single a 2⁻¹ + Finsupp.single b 2⁻¹

/-- The weights of the midpoint give the midpoint. -/
theorem linearCombination_midWeights (a b : EuclideanSpace ℝ (Fin 4)) :
    Finsupp.linearCombination ℝ id (midWeights a b) = (2⁻¹ : ℝ) • (a + b) := by
  simp [midWeights]

open scoped Classical in
/-- The weights of the midpoint do not vanish at the two ends. -/
theorem support_midWeights {a b : EuclideanSpace ℝ (Fin 4)} (h : a ≠ b) :
    (midWeights a b).support = {a, b} := by
  ext x
  rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : x = a
  · subst ha
    simp [midWeights, h.symm]
  · by_cases hb : x = b
    · subst hb
      simp [midWeights, h]
    · simp [midWeights, ha, hb]

open scoped Classical in
/-- The weights of the midpoint of an edge are barycentric weights. -/
theorem midWeights_mem {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))} {a b :
    EuclideanSpace ℝ (Fin 4)} (h : a ≠ b)
    (hK : {a, b} ∈ K.faces) : midWeights a b ∈ weights K.faces := by
  refine ⟨by rwa [support_midWeights h], fun x => ?_, ?_⟩
  · simp only [midWeights, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  · simp [midWeights]
    norm_num

open scoped Classical in
/-- A face which misses an end of the edge stays a face of the subdivision at the midpoint. -/
theorem mem_starring_of_notMem {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))} {a b :
    EuclideanSpace ℝ (Fin 4)} (h : a ≠ b)
    (hK : {a, b} ∈ K.faces) {t : Finset (EuclideanSpace ℝ (Fin 4))} (ht : t ∈ K.faces) (hb :
        b ∉ t) :
    t ∈ (K.starring (midWeights_mem h hK)).faces :=
  Or.inl ⟨ht, fun hs => hb (hs (by rw [support_midWeights h]; simp))⟩

open scoped Classical in
/-- The midpoint spans a face with the faces that miss an end of the edge and span a face with
it. -/
theorem insert_mem_starring {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))} {a b :
    EuclideanSpace ℝ (Fin 4)} (h : a ≠ b)
    (hK : {a, b} ∈ K.faces) {t : Finset (EuclideanSpace ℝ (Fin 4))} (ht :
        insert b t ∈ K.faces) (ha : a ∈ t) (hb : b ∉ t) :
    insert ((2⁻¹ : ℝ) • (a + b)) t ∈ (K.starring (midWeights_mem h hK)).faces := by
  refine Or.inr ⟨t, ⟨fun hs => hb (hs (by rw [support_midWeights h]; simp)), ?_⟩, ?_⟩
  · rw [support_midWeights h]
    have : t ∪ {a, b} = insert b t := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | rfl | rfl) <;> simp [*]
      · rintro (rfl | h) <;> simp [*]
    rwa [this]
  · rw [linearCombination_midWeights]

/-- The midpoint of the edge from the first vertex to another one. -/
def middle (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := (2⁻¹ : ℝ) • (vertex 0 + vertex i)

/-- The midpoints are no vertices. -/
theorem vertex_ne_middle {i : Fin 4} (hi : i ≠ 0) (j : Fin 4) : vertex j ≠ middle i := fun h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
  by_cases hj : j = 0
  · subst hj
    simp [vertex, middle, hi.symm] at h0
  · simp [vertex, middle, hi.symm, Ne.symm hj] at h0

open scoped Classical in
/-- The boundary of the tetrahedron has a subdivision which contains the corner. -/
theorem exists_corner_le : ∃ T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)),
    T.space = (complex.boundary 3).space ∧ (∀ t ∈ T.faces, ∃ s ∈ (complex.boundary 3).faces,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 4))) ⊆
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))) ∧ corner ≤ T := by
  set K := complex.boundary 3 with hK
  have hne : ∀ {i j : Fin 4}, i ≠ j → vertex i ≠ vertex j := fun h h' => h (vertex_injective h')
  have hF : ∀ u : Finset (Fin 4), u.Nonempty ∧ u ≠ Finset.univ → u.image vertex ∈ K.faces :=
    fun u hu => (mem_faces_boundary _).2 ⟨u, hu, rfl⟩
  have e01 : {vertex 0, vertex 1} ∈ K.faces := by simpa using hF {0, 1} (by decide)
  have e02 : {vertex 0, vertex 2} ∈ K.faces := by simpa using hF {0, 2} (by decide)
  have e03 : {vertex 0, vertex 3} ∈ K.faces := by simpa using hF {0, 3} (by decide)
  have f12 : {vertex 1, vertex 0, vertex 2} ∈ K.faces := by simpa using hF {1, 0, 2} (by decide)
  have f13 : {vertex 1, vertex 0, vertex 3} ∈ K.faces := by simpa using hF {1, 0, 3} (by decide)
  have f23 : {vertex 2, vertex 0, vertex 3} ∈ K.faces := by simpa using hF {2, 0, 3} (by decide)
  have n01 := hne (by decide : (0 : Fin 4) ≠ 1)
  have n02 := hne (by decide : (0 : Fin 4) ≠ 2)
  have n03 := hne (by decide : (0 : Fin 4) ≠ 3)
  have n12 := hne (by decide : (1 : Fin 4) ≠ 2)
  have n13 := hne (by decide : (1 : Fin 4) ≠ 3)
  have n23 := hne (by decide : (2 : Fin 4) ≠ 3)
  -- the subdivision at the midpoint of the first edge
  set T₁ := K.starring (midWeights_mem n01 e01) with hT₁
  have e02' : {vertex 0, vertex 2} ∈ T₁.faces :=
    mem_starring_of_notMem n01 e01 e02 (by simp [n01.symm, n12])
  have e03' : {vertex 0, vertex 3} ∈ T₁.faces :=
    mem_starring_of_notMem n01 e01 e03 (by simp [n01.symm, n13])
  have f23' : {vertex 2, vertex 0, vertex 3} ∈ T₁.faces :=
    mem_starring_of_notMem n01 e01 f23 (by simp [n01.symm, n12, n13])
  have g12 : {middle 1, vertex 0, vertex 2} ∈ T₁.faces :=
    insert_mem_starring n01 e01 f12 (by simp) (by simp [n01.symm, n12])
  have g13 : {middle 1, vertex 0, vertex 3} ∈ T₁.faces :=
    insert_mem_starring n01 e01 f13 (by simp) (by simp [n01.symm, n13])
  -- the subdivision at the midpoint of the second edge
  set T₂ := T₁.starring (midWeights_mem n02 e02') with hT₂
  have v21 := vertex_ne_middle (by decide : (1 : Fin 4) ≠ 0) 2
  have v31 := vertex_ne_middle (by decide : (1 : Fin 4) ≠ 0) 3
  have v32 := vertex_ne_middle (by decide : (2 : Fin 4) ≠ 0) 3
  have e03'' : {vertex 0, vertex 3} ∈ T₂.faces :=
    mem_starring_of_notMem n02 e02' e03' (by simp [n02.symm, n23])
  have g13' : {middle 1, vertex 0, vertex 3} ∈ T₂.faces :=
    mem_starring_of_notMem n02 e02' g13 (by simp [n02.symm, n23, v21])
  have h12 : {middle 2, middle 1, vertex 0} ∈ T₂.faces := by
    refine insert_mem_starring n02 e02' ?_ (by simp) (by simp [n02.symm, v21])
    convert g12 using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h23 : {middle 2, vertex 0, vertex 3} ∈ T₂.faces :=
    insert_mem_starring n02 e02' f23' (by simp) (by simp [n02.symm, n23])
  -- the subdivision at the midpoint of the third edge
  set T₃ := T₂.starring (midWeights_mem n03 e03'') with hT₃
  have k12 : {middle 2, middle 1, vertex 0} ∈ T₃.faces :=
    mem_starring_of_notMem n03 e03'' h12 (by simp [n03.symm, v31, v32])
  have k13 : {middle 3, middle 1, vertex 0} ∈ T₃.faces := by
    refine insert_mem_starring n03 e03'' ?_ (by simp) (by simp [n03.symm, v31])
    convert g13' using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have k23 : {middle 3, middle 2, vertex 0} ∈ T₃.faces := by
    refine insert_mem_starring n03 e03'' ?_ (by simp) (by simp [n03.symm, v32])
    convert h23 using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨T₃, ?_, fun t ht => ?_, ?_⟩
  · rw [hT₃, space_starring, hT₂, space_starring, hT₁, space_starring]
  · obtain ⟨t₂, ht₂, h₂⟩ := exists_convexHull_subset_of_mem_starring _ _ ht
    obtain ⟨t₁, ht₁, h₁⟩ := exists_convexHull_subset_of_mem_starring _ _ ht₂
    obtain ⟨t₀, ht₀, h₀⟩ := exists_convexHull_subset_of_mem_starring _ _ ht₁
    exact ⟨t₀, ht₀, h₂.trans (h₁.trans h₀)⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hpt : ∀ i : Fin 4, cornerMap (Finsupp.single i 1) =
        ![middle 1, middle 2, middle 3, vertex 0] i := by
      intro i
      ext j
      fin_cases i <;> fin_cases j <;> simp [cornerMap_apply, middle, vertex]
    have hu' : (u.image fun i => Finsupp.single i (1 : ℝ)).image cornerMap =
        u.image ![middle 1, middle 2, middle 3, vertex 0] := by
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ => hpt i
    show (u.image fun i => Finsupp.single i (1 : ℝ)).image cornerMap ∈ T₃.faces
    rw [hu']
    obtain ⟨i, hi, hiu⟩ := (mem_conedTriangle_iff u hu.1).1 hu
    have hsub : u ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨fun h => hiu (h ▸ hj), Finset.mem_univ j⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 :=
      (by decide : ∀ i : Fin 4, i ≠ 3 → i = 0 ∨ i = 1 ∨ i = 2) i hi
    · refine T₃.down_closed k23 ((Finset.image_subset_image hsub).trans ?_) (hu.1.image _)
      rw [(by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3})]
      simp [Finset.image_insert, Finset.insert_subset_iff]
    · refine T₃.down_closed k13 ((Finset.image_subset_image hsub).trans ?_) (hu.1.image _)
      rw [(by decide : Finset.univ.erase (1 : Fin 4) = {0, 2, 3})]
      simp [Finset.image_insert, Finset.insert_subset_iff]
    · refine T₃.down_closed k12 ((Finset.image_subset_image hsub).trans ?_) (hu.1.image _)
      rw [(by decide : Finset.univ.erase (2 : Fin 4) = {0, 1, 3})]
      simp [Finset.image_insert, Finset.insert_subset_iff]

end ComplementaryLemmas.TetrahedronBall

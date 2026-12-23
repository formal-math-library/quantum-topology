import Canon.Lemmas.Covering.EdgeHolonomy
import Canon.Lemmas.Covering.Equivariant

/-!
# Quotient covering maps of a simplicial complex with prescribed edge holonomies

Let `K` be a finite simplicial complex with vertex type `ι`, let `G` be a finite group and let
`c : ι → ι → G` be a colouring of the pairs of vertices. The *covering complex*
`K.coveringComplex c` has the vertices `(i, g)` with `i : ι` and `g : G`; its faces are the sets
of vertices that project injectively onto a face of `K` and in which any two different vertices
`(i, g)` and `(j, g')` satisfy `g' = g * c i j`. The group acts on it by left multiplication on
the second coordinate.

When `c` is flat (`c i j * c j k = c i k` whenever `i`, `j`, `k` lie in a common face), the
projection of the realisation of the covering complex onto that of `K` is a quotient covering map
for this action (`isQuotientCoveringMap_coveringProj`), and its edge holonomies relative to the
vertices `(i, 1)` are given by `c` (`edgeHolonomy_coveringProj`). Hence every flat colouring is
the family of edge holonomies of a quotient covering map
(`exists_isQuotientCoveringMap_edgeHolonomy_eq`); when the vertices are linearly ordered it is
enough to colour the edges `i < j`, flatly on the triangles `i < j < k`
(`exists_isQuotientCoveringMap_edgeHolonomy_eq_of_lt`).
-/

open Set Topology unitInterval

namespace AbstractSimplicialComplex

universe u v

section Covering

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {G : Type v} [Group G] [Fintype G]
  (K : AbstractSimplicialComplex ι) (c : ι → ι → G)

/-- The covering complex of a simplicial complex `K` attached to a colouring `c` of the pairs of
vertices by elements of a group `G`: its vertices are the pairs `(i, g)`, and a set of vertices is
a face when its projection is a face of `K` and any two different vertices `(i, g)`, `(j, g')` in
it have `i ≠ j` and `g' = g * c i j`. -/
def coveringComplex : AbstractSimplicialComplex (ι × G) where
  faces := {t | t.image Prod.fst ∈ K.faces ∧
    ∀ a ∈ t, ∀ b ∈ t, a ≠ b → a.1 ≠ b.1 ∧ b.2 = a.2 * c a.1 b.1}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨?_, fun u hut hu => ⟨?_, fun a ha b hb => ht.2 a (hut ha) b (hut hb)⟩⟩
    · exact Finset.image_nonempty.mp (K.isRelLowerSet_faces ht.1).1
    · exact (K.isRelLowerSet_faces ht.1).2 (Finset.image_subset_image hut) (hu.image _)
  singleton_mem v := by
    refine ⟨?_, ?_⟩
    · rw [Finset.image_singleton]
      exact K.singleton_mem v.1
    · intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab

variable {K c}

omit [Fintype ι] [Fintype G] in
/-- The faces of the covering complex. -/
theorem mem_faces_coveringComplex {t : Finset (ι × G)} :
    t ∈ (K.coveringComplex c).faces ↔ t.image Prod.fst ∈ K.faces ∧
      ∀ a ∈ t, ∀ b ∈ t, a ≠ b → a.1 ≠ b.1 ∧ b.2 = a.2 * c a.1 b.1 :=
  Iff.rfl

/-- A point of the realisation of the covering complex has at most one non-zero coordinate over
each vertex of the base. -/
theorem eq_of_coveringComplex_ne_zero {x : ι × G → ℝ}
    (hx : x ∈ (K.coveringComplex c).stdRealization) {i : ι} {g g' : G} (hg : x (i, g) ≠ 0)
    (hg' : x (i, g') ≠ 0) : g = g' := by
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  by_contra hne
  exact ((mem_faces_coveringComplex.mp ht).2 (i, g) (mem_of_mem_closedFace_of_ne_zero hxt hg)
    (i, g') (mem_of_mem_closedFace_of_ne_zero hxt hg') fun h => hne (congrArg Prod.snd h)).1 rfl

/-- The non-zero coordinates of a point of the realisation of the covering complex over two
different vertices of the base are related by the colouring. -/
theorem eq_mul_of_coveringComplex_ne_zero {x : ι × G → ℝ}
    (hx : x ∈ (K.coveringComplex c).stdRealization) {i j : ι} (hij : i ≠ j) {g g' : G}
    (hg : x (i, g) ≠ 0) (hg' : x (j, g') ≠ 0) : g' = g * c i j := by
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  exact ((mem_faces_coveringComplex.mp ht).2 (i, g) (mem_of_mem_closedFace_of_ne_zero hxt hg)
    (j, g') (mem_of_mem_closedFace_of_ne_zero hxt hg') fun h => hij (congrArg Prod.fst h)).2

variable (K c)

/-- The projection of the realisation of the covering complex onto the realisation of the base
complex: the coordinate at `i` is the sum of the coordinates at the vertices `(i, g)`. -/
def coveringProj (x : (K.coveringComplex c).stdRealization) : K.stdRealization :=
  ⟨fun i => ∑ g, (x : ι × G → ℝ) (i, g), by
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp x.2
    refine closedFace_subset_realization K (mem_faces_coveringComplex.mp ht).1
      ⟨⟨fun i => Finset.sum_nonneg fun g _ => hxt.1.1 _, ?_⟩, fun i hi => ?_⟩
    · exact (Fintype.sum_prod_type (fun a => (x : ι × G → ℝ) a)).symm.trans hxt.1.2
    · exact Finset.sum_eq_zero fun g _ =>
        hxt.2 _ fun h => hi (Finset.mem_image_of_mem Prod.fst h)⟩

/-- The coordinates of the projection. -/
theorem coe_coveringProj (x : (K.coveringComplex c).stdRealization) (i : ι) :
    (K.coveringProj c x : ι → ℝ) i = ∑ g, (x : ι × G → ℝ) (i, g) :=
  rfl

/-- The group acts on the realisation of the covering complex by left multiplication on the
group coordinate of the vertices. -/
instance coveringMulAction : MulAction G (K.coveringComplex c).stdRealization where
  smul h x := ⟨fun a => (x : ι × G → ℝ) (a.1, h⁻¹ * a.2), by
    classical
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp x.2
    rw [mem_faces_coveringComplex] at ht
    have ht' : t.image (fun a : ι × G => (a.1, h * a.2)) ∈ (K.coveringComplex c).faces := by
      refine mem_faces_coveringComplex.mpr ⟨?_, ?_⟩
      · rw [Finset.image_image]
        exact ht.1
      · intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        have := ht.2 a' ha' b' hb' (fun h' => hab (by rw [h']))
        exact ⟨this.1, by simp only; rw [this.2, mul_assoc]⟩
    refine closedFace_subset_realization _ ht'
      ⟨⟨fun a => hxt.1.1 _, ?_⟩, fun a ha => hxt.2 _ fun h' => ha ?_⟩
    · rw [← hxt.1.2]
      exact Fintype.sum_equiv ((Equiv.refl ι).prodCongr (Equiv.mulLeft h⁻¹)) _ _ fun a => rfl
    · exact Finset.mem_image.mpr ⟨(a.1, h⁻¹ * a.2), h', by simp⟩⟩
  one_smul x := by
    apply Subtype.ext
    funext a
    change (x : ι × G → ℝ) (a.1, 1⁻¹ * a.2) = _
    simp
  mul_smul h₁ h₂ x := by
    apply Subtype.ext
    funext a
    change (x : ι × G → ℝ) (a.1, (h₁ * h₂)⁻¹ * a.2) = (x : ι × G → ℝ) (a.1, h₂⁻¹ * (h₁⁻¹ * a.2))
    rw [mul_inv_rev, mul_assoc]

/-- The coordinates of a translate. -/
theorem coe_covering_smul (h : G) (x : (K.coveringComplex c).stdRealization) (a : ι × G) :
    ((h • x : (K.coveringComplex c).stdRealization) : ι × G → ℝ) a =
      (x : ι × G → ℝ) (a.1, h⁻¹ * a.2) :=
  rfl

/-- The projection of the covering complex is continuous. -/
theorem continuous_coveringProj : Continuous (K.coveringProj c) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_finsetSum _ fun g _ =>
    (continuous_apply (i, g)).comp continuous_subtype_val) _

/-- The elements of the group act continuously on the realisation of the covering complex. -/
instance continuousConstSMul_covering :
    ContinuousConstSMul G (K.coveringComplex c).stdRealization :=
  ⟨fun h => Continuous.subtype_mk (continuous_pi fun a =>
    (continuous_apply (a.1, h⁻¹ * a.2)).comp continuous_subtype_val) _⟩

/-- The projection of the covering complex is invariant under the group. -/
theorem coveringProj_smul (h : G) (x : (K.coveringComplex c).stdRealization) :
    K.coveringProj c (h • x) = K.coveringProj c x := by
  apply Subtype.ext
  funext i
  change ∑ g, (x : ι × G → ℝ) (i, h⁻¹ * g) = ∑ g, (x : ι × G → ℝ) (i, g)
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => rfl

variable {K c}

/-- A non-zero coordinate of a point of the covering complex is the corresponding coordinate of
its projection. -/
theorem coveringProj_apply_of_ne_zero (x : (K.coveringComplex c).stdRealization) {i : ι} {g : G}
    (hg : (x : ι × G → ℝ) (i, g) ≠ 0) :
    (K.coveringProj c x : ι → ℝ) i = (x : ι × G → ℝ) (i, g) := by
  rw [coe_coveringProj]
  refine Finset.sum_eq_single g (fun g' _ hne => ?_) (fun h => absurd (Finset.mem_univ g) h)
  by_contra h0
  exact hne (eq_of_coveringComplex_ne_zero x.2 h0 hg)

/-- Over a vertex at which the projection vanishes, all coordinates vanish. -/
theorem eq_zero_of_coveringProj_apply_eq_zero (x : (K.coveringComplex c).stdRealization) {i : ι}
    (h : (K.coveringProj c x : ι → ℝ) i = 0) (g : G) : (x : ι × G → ℝ) (i, g) = 0 := by
  have hnn : ∀ a, 0 ≤ (x : ι × G → ℝ) a := (realization_subset_stdSimplex _ x.2).1
  exact (Finset.sum_eq_zero_iff_of_nonneg fun g _ => hnn (i, g)).mp h g (Finset.mem_univ g)

/-- Over a vertex at which the projection does not vanish, some coordinate does not vanish. -/
theorem exists_ne_zero_of_coveringProj_apply_ne_zero (x : (K.coveringComplex c).stdRealization)
    {i : ι} (h : (K.coveringProj c x : ι → ℝ) i ≠ 0) : ∃ g, (x : ι × G → ℝ) (i, g) ≠ 0 := by
  by_contra h0
  exact h (Finset.sum_eq_zero fun g _ => not_not.mp fun hg => h0 ⟨g, hg⟩)

/-- The group acts freely on the realisation of the covering complex. -/
theorem eq_one_of_covering_smul_eq {h : G} {x : (K.coveringComplex c).stdRealization}
    (hx : h • x = x) : h = 1 := by
  obtain ⟨a, ha⟩ := (K.coveringComplex c).exists_mem_openStar x
  have h1 : (x : ι × G → ℝ) (a.1, h * a.2) ≠ 0 := by
    have h2 : ((h • x : (K.coveringComplex c).stdRealization) : ι × G → ℝ) (a.1, h * a.2) =
        (x : ι × G → ℝ) a := by
      rw [coe_covering_smul, inv_mul_cancel_left]
    rw [hx] at h2
    rw [h2]
    exact ne_of_gt ha
  exact mul_eq_right.mp (eq_of_coveringComplex_ne_zero x.2 h1
    (show (x : ι × G → ℝ) (a.1, a.2) ≠ 0 from ne_of_gt ha))

/-- Two points of the realisation of the covering complex have the same projection exactly when
they lie in one orbit of the group. -/
theorem coveringProj_eq_iff {x y : (K.coveringComplex c).stdRealization} :
    K.coveringProj c x = K.coveringProj c y ↔ x ∈ MulAction.orbit G y := by
  constructor
  · intro hxy
    obtain ⟨i₀, hi₀⟩ := K.exists_mem_openStar (K.coveringProj c x)
    have hx0 : (K.coveringProj c x : ι → ℝ) i₀ ≠ 0 := ne_of_gt hi₀
    have hy0 : (K.coveringProj c y : ι → ℝ) i₀ ≠ 0 := by rw [← hxy]; exact hx0
    obtain ⟨g₀, hg₀⟩ := exists_ne_zero_of_coveringProj_apply_ne_zero x hx0
    obtain ⟨g₀', hg₀'⟩ := exists_ne_zero_of_coveringProj_apply_ne_zero y hy0
    refine ⟨g₀ * g₀'⁻¹, Subtype.ext (funext fun a => ?_)⟩
    obtain ⟨i, g⟩ := a
    change (y : ι × G → ℝ) (i, (g₀ * g₀'⁻¹)⁻¹ * g) = (x : ι × G → ℝ) (i, g)
    by_cases hi : (K.coveringProj c x : ι → ℝ) i = 0
    · rw [eq_zero_of_coveringProj_apply_eq_zero x hi,
        eq_zero_of_coveringProj_apply_eq_zero y (hxy ▸ hi)]
    · have hi' : (K.coveringProj c y : ι → ℝ) i ≠ 0 := by rw [← hxy]; exact hi
      obtain ⟨gi, hgi⟩ := exists_ne_zero_of_coveringProj_apply_ne_zero x hi
      obtain ⟨gi', hgi'⟩ := exists_ne_zero_of_coveringProj_apply_ne_zero y hi'
      have hrel : gi = g₀ * g₀'⁻¹ * gi' := by
        by_cases hii : i₀ = i
        · subst hii
          rw [eq_of_coveringComplex_ne_zero x.2 hgi hg₀,
            eq_of_coveringComplex_ne_zero y.2 hgi' hg₀']
          group
        · rw [eq_mul_of_coveringComplex_ne_zero x.2 hii hg₀ hgi,
            eq_mul_of_coveringComplex_ne_zero y.2 hii hg₀' hgi']
          group
      by_cases hg : g = gi
      · subst hg
        have h3 : (g₀ * g₀'⁻¹)⁻¹ * g = gi' := by rw [hrel]; group
        rw [h3, ← coveringProj_apply_of_ne_zero x hgi, ← coveringProj_apply_of_ne_zero y hgi',
          hxy]
      · have hxg : (x : ι × G → ℝ) (i, g) = 0 := by
          by_contra h0
          exact hg (eq_of_coveringComplex_ne_zero x.2 h0 hgi)
        have hyg : (y : ι × G → ℝ) (i, (g₀ * g₀'⁻¹)⁻¹ * g) = 0 := by
          by_contra h0
          have h4 := eq_of_coveringComplex_ne_zero y.2 h0 hgi'
          exact hg (by rw [hrel, ← h4]; group)
        rw [hxg, hyg]
  · rintro ⟨h, rfl⟩
    exact K.coveringProj_smul c h y

variable (c) [DecidableEq G]

/-- The lift of a point `x` of a closed face of the base complex containing the vertex `i₀` to
the sheet of the covering complex through the vertex `(i₀, g₀)`: the coordinate of `x` at `i`
is placed at the vertex `(i, g₀ * c i₀ i)`. -/
def coveringLift (i₀ : ι) (g₀ : G) (x : ι → ℝ) : ι × G → ℝ :=
  fun a => if a.2 = g₀ * c i₀ a.1 then x a.1 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype G] in
/-- The lift to a sheet is continuous. -/
theorem continuous_coveringLift (i₀ : ι) (g₀ : G) : Continuous (coveringLift c i₀ g₀) :=
  continuous_pi fun a => by
    unfold coveringLift
    split_ifs
    exacts [continuous_apply _, continuous_const]

omit [Fintype ι] [Fintype G] in
/-- The lift of a vertex to a sheet is a vertex of the covering complex. -/
theorem coveringLift_single (i₀ : ι) (g₀ : G) (j : ι) :
    coveringLift c i₀ g₀ (Pi.single j 1) = Pi.single (j, g₀ * c i₀ j) 1 := by
  funext a
  obtain ⟨i, g⟩ := a
  simp only [coveringLift, Pi.single_apply, Prod.mk.injEq]
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi]

variable {c}

/-- For a flat colouring, the lift of a point of a closed face of the base complex to a sheet
is a point of the realisation of the covering complex. -/
theorem coveringLift_mem_realization
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k)
    {s : Finset ι} (hs : s ∈ K.faces) {i₀ : ι} (hi₀ : i₀ ∈ s) (g₀ : G) {x : ι → ℝ}
    (hx : x ∈ closedFace s) : coveringLift c i₀ g₀ x ∈ (K.coveringComplex c).stdRealization := by
  have ht : s.image (fun i => (i, g₀ * c i₀ i)) ∈ (K.coveringComplex c).faces := by
    refine mem_faces_coveringComplex.mpr ⟨?_, ?_⟩
    · have hid : (Prod.fst ∘ fun i : ι => (i, g₀ * c i₀ i)) = id := rfl
      rw [Finset.image_image, hid, Finset.image_id]
      exact hs
    · intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨fun h => hab (by simp only at h; rw [h]), ?_⟩
      simp only
      rw [mul_assoc, hc s hs i₀ hi₀ i hi j hj]
  refine closedFace_subset_realization _ ht ⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
  · unfold coveringLift
    split_ifs
    exacts [hx.1.1 _, le_rfl]
  · rw [Fintype.sum_prod_type]
    simp only [coveringLift, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hx.1.2
  · unfold coveringLift
    split_ifs with h
    · exact hx.2 _ fun hmem => ha (Finset.mem_image.mpr ⟨a.1, hmem, Prod.ext rfl h.symm⟩)
    · rfl

/-- The projection of the lift of a point to a sheet is that point. -/
theorem coveringProj_coveringLift (i₀ : ι) (g₀ : G) (x : ι → ℝ)
    (h : coveringLift c i₀ g₀ x ∈ (K.coveringComplex c).stdRealization) :
    (K.coveringProj c ⟨coveringLift c i₀ g₀ x, h⟩ : ι → ℝ) = x := by
  funext i
  rw [coe_coveringProj]
  simp [coveringLift]

omit [DecidableEq G] in
/-- For a flat colouring, the projection of the covering complex is surjective. -/
theorem coveringProj_surjective
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k) :
    Function.Surjective (K.coveringProj c) := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
  obtain ⟨i₀, hi₀⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨⟨coveringLift c i₀ 1 x, coveringLift_mem_realization hc hs hi₀ 1 hxs⟩,
    Subtype.ext (coveringProj_coveringLift i₀ 1 x _)⟩

omit [DecidableEq G] in
/-- For a flat colouring, the projection of the covering complex is a quotient covering map for
the action of the group. -/
theorem isQuotientCoveringMap_coveringProj
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k) :
    IsQuotientCoveringMap (K.coveringProj c) G := by
  have hcont := K.continuous_coveringProj c
  exact IsQuotientCoveringMap.of_free_finite
    (hcont.isClosedMap.isQuotientMap hcont (coveringProj_surjective hc))
    (fun {x y} => coveringProj_eq_iff) (fun h x hx => eq_one_of_covering_smul_eq hx)

variable (K c)

/-- The projection of a vertex of the covering complex is the corresponding vertex of the base
complex. -/
theorem coveringProj_vertex (a : ι × G) :
    K.coveringProj c ((K.coveringComplex c).vertex a) = K.vertex a.1 := by
  obtain ⟨i, g⟩ := a
  apply Subtype.ext
  funext j
  rw [coe_coveringProj, vertex_apply]
  simp only [vertex_apply, Prod.mk.injEq]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj]

/-- The group permutes the vertices of the covering complex by left multiplication on the group
coordinate. -/
theorem smul_vertex_coveringComplex (h : G) (a : ι × G) :
    h • (K.coveringComplex c).vertex a = (K.coveringComplex c).vertex (a.1, h * a.2) := by
  apply Subtype.ext
  funext b
  rw [coe_covering_smul, vertex_apply, vertex_apply]
  obtain ⟨i, g⟩ := a
  obtain ⟨j, g'⟩ := b
  simp only [Prod.mk.injEq, inv_mul_eq_iff_eq_mul]

/-- The vertices `(i, 1)` of the covering complex, as chosen points over the vertices of the
base complex. -/
noncomputable def coveringVertex (i : ι) : K.coveringProj c ⁻¹' {K.vertex i} :=
  ⟨(K.coveringComplex c).vertex (i, 1), K.coveringProj_vertex c (i, 1)⟩

variable {K c}

/-- For a flat colouring `c`, the edge holonomies of the covering complex relative to the
vertices `(i, 1)` are given by `c`. -/
theorem edgeHolonomy_coveringProj
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k)
    {s : Finset ι} (hs : s ∈ K.faces) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    K.edgeHolonomy (isQuotientCoveringMap_coveringProj hc) (K.coveringVertex c) i j = c i j := by
  have hvi : (K.vertex i : ι → ℝ) ∈ closedFace s := by
    rw [coe_vertex]
    exact single_mem_closedFace hi
  have hvj : (K.vertex j : ι → ℝ) ∈ closedFace s := by
    rw [coe_vertex]
    exact single_mem_closedFace hj
  have hseg : ∀ t : I, (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) + (t : ℝ) • (K.vertex j : ι → ℝ) ∈
      closedFace s := fun t =>
    convex_closedFace s hvi hvj (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have h : ∀ t : I, (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) + (t : ℝ) • (K.vertex j : ι → ℝ) ∈
      K.stdRealization := fun t => closedFace_subset_realization K hs (hseg t)
  have hcii : c i i = 1 := mul_eq_left.mp (hc s hs i hi i hi i hi)
  rw [edgeHolonomy, dif_pos h, IsQuotientCoveringMap.fiberEquivGroup_eq_iff]
  let Γ : I → (K.coveringComplex c).stdRealization := fun t =>
    ⟨coveringLift c i 1 (K.linePath (K.vertex i) (K.vertex j) h t),
      coveringLift_mem_realization hc hs hi 1 (hseg t)⟩
  have hΓ : Continuous Γ := Continuous.subtype_mk ((continuous_coveringLift c i 1).comp
    (continuous_subtype_val.comp (K.linePath _ _ h).continuous)) _
  have hΓp : ∀ t, K.coveringProj c (Γ t) = K.linePath (K.vertex i) (K.vertex j) h t := fun t =>
    Subtype.ext (coveringProj_coveringLift i 1 _ _)
  have hΓ0 : Γ 0 = (K.coveringVertex c i : (K.coveringComplex c).stdRealization) := by
    apply Subtype.ext
    change coveringLift c i 1 (K.linePath (K.vertex i) (K.vertex j) h 0 : ι → ℝ) =
      ((K.coveringComplex c).vertex (i, 1) : ι × G → ℝ)
    rw [Path.source, coe_vertex, coe_vertex, coveringLift_single, one_mul, hcii]
  rw [(isQuotientCoveringMap_coveringProj hc).isCoveringMap.monodromy_mk_eq_of_lift _
    (K.coveringVertex c i) hΓ hΓp hΓ0]
  apply Subtype.ext
  change coveringLift c i 1 (K.linePath (K.vertex i) (K.vertex j) h 1 : ι → ℝ) =
    ((c i j • (K.coveringComplex c).vertex (j, 1) : (K.coveringComplex c).stdRealization) :
      ι × G → ℝ)
  rw [Path.target, smul_vertex_coveringComplex, coe_vertex, coe_vertex, coveringLift_single,
    one_mul, mul_one]

end Covering

variable {ι : Type u} [Fintype ι] {G : Type v} [Group G] [Finite G]
  (K : AbstractSimplicialComplex ι)

/-- Every flat colouring of the pairs of vertices of a finite simplicial complex by elements of a
finite group is the family of edge holonomies of a quotient covering map of the realisation,
relative to suitable points over the vertices. -/
theorem exists_isQuotientCoveringMap_edgeHolonomy_eq (c : ι → ι → G)
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k) :
    ∃ (E : Type (max u v)) (_ : TopologicalSpace E) (_ : MulAction G E) (p : E → K.stdRealization)
      (hp : IsQuotientCoveringMap p G) (s : ∀ i, p ⁻¹' {K.vertex i}),
      ∀ f ∈ K.faces, ∀ i ∈ f, ∀ j ∈ f, K.edgeHolonomy hp s i j = c i j := by
  classical
  have := Fintype.ofFinite G
  exact ⟨_, _, _, K.coveringProj c, isQuotientCoveringMap_coveringProj hc, K.coveringVertex c,
    fun f hf i hi j hj => edgeHolonomy_coveringProj hc hf hi hj⟩

section Ordered

variable [LinearOrder ι]

/-- The extension of a colouring of the ordered pairs `i < j` to all pairs: the inverse on the
pairs `j < i`, and `1` on the diagonal. -/
def orderedExtend (c : ι → ι → G) (i j : ι) : G :=
  if i < j then c i j else if j < i then (c j i)⁻¹ else 1

omit [Fintype ι] [Finite G] in
/-- The extended colouring on an increasing pair. -/
theorem orderedExtend_of_lt (c : ι → ι → G) {i j : ι} (h : i < j) :
    orderedExtend c i j = c i j :=
  if_pos h

omit [Fintype ι] [Finite G] in
/-- The extended colouring on a decreasing pair. -/
theorem orderedExtend_of_gt (c : ι → ι → G) {i j : ι} (h : j < i) :
    orderedExtend c i j = (c j i)⁻¹ := by
  rw [orderedExtend, if_neg (lt_asymm h), if_pos h]

omit [Fintype ι] [Finite G] in
/-- The extended colouring on the diagonal. -/
theorem orderedExtend_self (c : ι → ι → G) (i : ι) : orderedExtend c i i = 1 := by
  rw [orderedExtend, if_neg (lt_irrefl i), if_neg (lt_irrefl i)]

omit [Fintype ι] [Finite G] in
/-- A colouring of the ordered pairs that is flat on the ordered triangles of the complex extends
to a flat colouring of all pairs. -/
theorem orderedExtend_mul (c : ι → ι → G)
    (hc : ∀ i j k, i < j → j < k → {i, j, k} ∈ K.faces → c i j * c j k = c i k)
    {f : Finset ι} (hf : f ∈ K.faces) {i j k : ι} (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ f) :
    orderedExtend c i j * orderedExtend c j k = orderedExtend c i k := by
  have key : ∀ a b d, a ∈ f → b ∈ f → d ∈ f → a < b → b < d → c a b * c b d = c a d :=
    fun a b d ha hb hd hab hbd => hc a b d hab hbd ((K.isRelLowerSet_faces hf).2
      (Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hd)))
      (Finset.insert_nonempty _ _))
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_trichotomy j k with hjk | hjk | hjk
    · rw [orderedExtend_of_lt c hij, orderedExtend_of_lt c hjk,
        orderedExtend_of_lt c (hij.trans hjk)]
      exact key i j k hi hj hk hij hjk
    · subst hjk
      rw [orderedExtend_self, mul_one]
    · rw [orderedExtend_of_lt c hij, orderedExtend_of_gt c hjk]
      rcases lt_trichotomy i k with hik | hik | hik
      · rw [orderedExtend_of_lt c hik, ← key i k j hi hk hj hik hjk, mul_inv_cancel_right]
      · subst hik
        rw [orderedExtend_self, mul_inv_cancel]
      · rw [orderedExtend_of_gt c hik, ← key k i j hk hi hj hik hij, mul_inv_rev,
          mul_inv_cancel_left]
  · subst hij
    rw [orderedExtend_self, one_mul]
  · rcases lt_trichotomy j k with hjk | hjk | hjk
    · rw [orderedExtend_of_gt c hij, orderedExtend_of_lt c hjk]
      rcases lt_trichotomy i k with hik | hik | hik
      · rw [orderedExtend_of_lt c hik, ← key j i k hj hi hk hij hik, inv_mul_cancel_left]
      · subst hik
        rw [orderedExtend_self, inv_mul_cancel]
      · rw [orderedExtend_of_gt c hik, ← key j k i hj hk hi hjk hik, mul_inv_rev,
          inv_mul_cancel_right]
    · subst hjk
      rw [orderedExtend_self, mul_one]
    · rw [orderedExtend_of_gt c hij, orderedExtend_of_gt c hjk,
        orderedExtend_of_gt c (hjk.trans hij), ← key k j i hk hj hi hjk hij, mul_inv_rev]

/-- Every colouring of the edges `i < j` of a finite simplicial complex with linearly ordered
vertices by elements of a finite group that is flat on the triangles `i < j < k` is the family of
holonomies along these edges of a quotient covering map of the realisation, relative to suitable
points over the vertices. -/
theorem exists_isQuotientCoveringMap_edgeHolonomy_eq_of_lt (c : ι → ι → G)
    (hc : ∀ i j k, i < j → j < k → {i, j, k} ∈ K.faces → c i j * c j k = c i k) :
    ∃ (E : Type (max u v)) (_ : TopologicalSpace E) (_ : MulAction G E) (p : E → K.stdRealization)
      (hp : IsQuotientCoveringMap p G) (s : ∀ i, p ⁻¹' {K.vertex i}),
      ∀ i j, i < j → {i, j} ∈ K.faces → K.edgeHolonomy hp s i j = c i j := by
  obtain ⟨E, tE, aE, p, hp, s, hs⟩ := K.exists_isQuotientCoveringMap_edgeHolonomy_eq
    (orderedExtend c) fun f hf i hi j hj k hk => K.orderedExtend_mul c hc hf hi hj hk
  refine ⟨E, tE, aE, p, hp, s, fun i j hij hf => ?_⟩
  rw [hs _ hf i (Finset.mem_insert_self i _) j
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)), orderedExtend_of_lt c hij]

end Ordered

end AbstractSimplicialComplex

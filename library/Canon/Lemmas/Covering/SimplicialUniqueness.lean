import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.Triangulation.Realization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Quotient covering maps of a simplicial complex are determined by their edge holonomies
-/

open Set Topology unitInterval

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] (τ : PathTransport X G)

/-- Transport along a path that is contracted to a point `c` by a homotopy: the transport of the
path is the quotient of the transports along the tracks of its two end points. -/
theorem map_mul_evalAt {x y c : X} (γ : Path x y)
    (F : ContinuousMap.Homotopy (γ : C(I, X)) (ContinuousMap.const I c)) :
    τ.toFun γ * τ.toFun (F.evalAt 1) = τ.toFun (F.evalAt 0) := by
  have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt F Path.id)
  rw [τ.map_trans, τ.map_trans] at h
  have h1 : Path.id.map (map_continuous (γ : C(I, X))) = γ.cast γ.source γ.target := by
    ext t
    rfl
  have h2 : τ.toFun (Path.id.map (map_continuous (ContinuousMap.const I c))) = 1 :=
    τ.map_refl c
  rw [h1, map_cast, h2, mul_one] at h
  exact h

end PathTransport

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) {G : Type*} [Group G]

/-- The homotopy contracting a path inside the open star of the vertex `i` to that vertex along
straight segments. -/
noncomputable def coneHomotopy {i : ι} {x y : K.stdRealization} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ K.openStarB i) :
    ContinuousMap.Homotopy (γ : C(I, K.stdRealization)) (ContinuousMap.const I (K.vertex i)) where
  toFun q := ⟨(1 - (q.1 : ℝ)) • (γ q.2 : ι → ℝ) + (q.1 : ℝ) • (K.vertex i : ι → ℝ),
    K.lineMap_vertex_mem_realization (hγ q.2) q.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  map_zero_left t := by ext; simp
  map_one_left t := by ext; simp

variable (τ : PathTransport K.stdRealization G)

/-- The straight path from a point to itself is the constant path. -/
theorem linePath_self (x : K.stdRealization) (h) : K.linePath x x h = Path.refl x := by
  ext t i
  simp [linePath_apply, ← add_mul]

/-- A point of the open star of `j` and the vertex `j` lie in a common closed face of the
complex. -/
theorem exists_face_of_mem_openStar {j : ι} {x : K.stdRealization} (hx : x ∈ K.openStarB j) :
    ∃ s ∈ K.faces, (x : ι → ℝ) ∈ closedFace s ∧ (K.vertex j : ι → ℝ) ∈ closedFace s := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp x.2
  refine ⟨s, hs, hxs, ?_⟩
  rw [coe_vertex]
  exact single_mem_closedFace (mem_of_mem_closedFace_of_ne_zero hxs (ne_of_gt hx))

/-- Transport along a straight path from a point to itself is trivial. -/
theorem map_linePath_self (x : K.stdRealization) (h) : τ.toFun (K.linePath x x h) = 1 := by
  rw [K.linePath_self, τ.map_refl]

/-- Transport along straight paths inside one closed face of the complex is multiplicative. -/
theorem map_linePath_mul {s : Finset ι} (hs : s ∈ K.faces) {x y z : K.stdRealization}
    (hx : (x : ι → ℝ) ∈ closedFace s) (hy : (y : ι → ℝ) ∈ closedFace s)
    (hz : (z : ι → ℝ) ∈ closedFace s) (hxy hyz hxz) :
    τ.toFun (K.linePath x y hxy) * τ.toFun (K.linePath y z hyz) =
      τ.toFun (K.linePath x z hxz) := by
  rw [← τ.map_trans]
  have hseg : ∀ {a b : K.stdRealization}, (a : ι → ℝ) ∈ closedFace s → (b : ι → ℝ) ∈ closedFace s →
      ∀ (hab) (t : I), (K.linePath a b hab t : ι → ℝ) ∈ closedFace s := fun ha hb _ t =>
    convex_closedFace s ha hb (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  refine τ.map_homotopic (K.homotopic_of_mem_closedFace hs _ _ (fun t => ?_) (hseg hx hz hxz))
  rw [Path.trans_apply]
  split_ifs
  · exact hseg hx hy hxy _
  · exact hseg hy hz hyz _

/-- Transport along a path inside the open star of the vertex `i`, in terms of the straight
paths from its end points to that vertex. -/
theorem map_mul_linePath_vertex {i : ι} {x y : K.stdRealization} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ K.openStarB i) (hx hy) :
    τ.toFun γ * τ.toFun (K.linePath y (K.vertex i) hy) =
      τ.toFun (K.linePath x (K.vertex i) hx) := by
  have h := τ.map_mul_evalAt γ (K.coneHomotopy γ hγ)
  have e0 : (K.coneHomotopy γ hγ).evalAt 0 =
      (K.linePath x (K.vertex i) hx).cast γ.source rfl := by
    ext t j
    change ((1 - (t : ℝ)) • ((γ 0 : K.stdRealization) : ι → ℝ) + (t : ℝ) • (K.vertex i : ι → ℝ)) j =
      ((1 - (t : ℝ)) • (x : ι → ℝ) + (t : ℝ) • (K.vertex i : ι → ℝ)) j
    rw [γ.source]
  have e1 : (K.coneHomotopy γ hγ).evalAt 1 =
      (K.linePath y (K.vertex i) hy).cast γ.target rfl := by
    ext t j
    change ((1 - (t : ℝ)) • ((γ 1 : K.stdRealization) : ι → ℝ) + (t : ℝ) • (K.vertex i : ι → ℝ)) j =
      ((1 - (t : ℝ)) • (y : ι → ℝ) + (t : ℝ) • (K.vertex i : ι → ℝ)) j
    rw [γ.target]
  have e0' : τ.toFun ((K.coneHomotopy γ hγ).evalAt 0) =
      τ.toFun (K.linePath x (K.vertex i) hx) :=
    (congrArg (fun q : Path (γ 0) (K.vertex i) => τ.toFun q) e0).trans (τ.map_cast _ _ _)
  have e1' : τ.toFun ((K.coneHomotopy γ hγ).evalAt 1) =
      τ.toFun (K.linePath y (K.vertex i) hy) :=
    (congrArg (fun q : Path (γ 1) (K.vertex i) => τ.toFun q) e1).trans (τ.map_cast _ _ _)
  rw [e0', e1'] at h
  exact h

/-- Transport along a straight path inside a closed face of the complex and back is trivial. -/
theorem map_linePath_mul_symm {s : Finset ι} (hs : s ∈ K.faces) {x y : K.stdRealization}
    (hx : (x : ι → ℝ) ∈ closedFace s) (hy : (y : ι → ℝ) ∈ closedFace s) (hxy hyx) :
    τ.toFun (K.linePath x y hxy) * τ.toFun (K.linePath y x hyx) = 1 := by
  have hxx : ∀ t : I, (1 - (t : ℝ)) • (x : ι → ℝ) + (t : ℝ) • (x : ι → ℝ) ∈ K.stdRealization :=
    fun t => by
      rw [← add_smul, sub_add_cancel, one_smul]
      exact x.2
  rw [K.map_linePath_mul τ hs hx hy hx hxy hyx hxx, K.map_linePath_self]

section Uniqueness

variable {E : Type*} [TopologicalSpace E] [MulAction G E] {p : E → K.stdRealization}

/-- The holonomy of a quotient covering map of the realisation along the edge from the vertex
`i` to the vertex `j`, relative to chosen points over the vertices: the group element by which
the monodromy image of the chosen point over `i` differs from the chosen point over `j`. It is
`1` if the segment between the two vertices does not lie in the realisation. -/
noncomputable def edgeHolonomy (hp : IsQuotientCoveringMap p G) (s : ∀ i, p ⁻¹' {K.vertex i})
    (i j : ι) : G :=
  open Classical in
  if h : ∀ t : I, (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) + (t : ℝ) • (K.vertex j : ι → ℝ) ∈
      K.stdRealization then
    hp.fiberEquivGroup (s j)
      (hp.isCoveringMap.monodromy (.mk (K.linePath (K.vertex i) (K.vertex j) h)) (s i))
  else 1

/-- Points over all points of the realisation obtained from points over the vertices: the point
over `x` is the monodromy image, along the straight path from a vertex `v x` whose open star
contains `x`, of the chosen point over that vertex. -/
noncomputable def sectionOfVertices (hp : IsQuotientCoveringMap p G)
    (s : ∀ i, p ⁻¹' {K.vertex i}) (v : K.stdRealization → ι) (hv : ∀ x, x ∈ K.openStarB (v x))
    (x : K.stdRealization) : p ⁻¹' {x} :=
  hp.isCoveringMap.monodromy
    (.mk (K.linePath (K.vertex (v x)) x (K.lineMap_vertex_mem_realization' (hv x)))) (s (v x))

/-- Over a vertex, `sectionOfVertices` gives back the chosen point. -/
theorem sectionOfVertices_vertex (hp : IsQuotientCoveringMap p G)
    (s : ∀ i, p ⁻¹' {K.vertex i}) (v : K.stdRealization → ι) (hv : ∀ x, x ∈ K.openStarB (v x))
    (i : ι) : K.sectionOfVertices hp s v hv (K.vertex i) = s i := by
  have key : ∀ (j : ι) (_ : j = i) (hh),
      (hp.isCoveringMap.monodromy (.mk (K.linePath (K.vertex j) (K.vertex i) hh)) (s j) : E) =
        s i := by
    rintro j rfl hh
    rw [K.linePath_self, Path.Homotopic.Quotient.mk_refl, hp.isCoveringMap.monodromy_refl]
    rfl
  exact Subtype.ext (key (v (K.vertex i)) (K.vertex_mem_openStar_iff.mp (hv (K.vertex i))) _)

/-- The path transport relative to `sectionOfVertices`, along a path inside the open star of a
vertex `j`, is expressed by the edge holonomies from `j`. -/
theorem pathTransport_sectionOfVertices (hp : IsQuotientCoveringMap p G)
    (s : ∀ i, p ⁻¹' {K.vertex i}) (v : K.stdRealization → ι) (hv : ∀ x, x ∈ K.openStarB (v x))
    {j : ι} {a b : K.stdRealization} (δ : Path a b) (hδ : ∀ t, δ t ∈ K.openStarB j) :
    (hp.pathTransport (K.sectionOfVertices hp s v hv)).toFun δ =
      (K.edgeHolonomy hp s j (v a))⁻¹ * K.edgeHolonomy hp s j (v b) := by
  classical
  set S := K.sectionOfVertices hp s v hv with hS
  set τ := hp.pathTransport S with hτ
  have hSv : ∀ i, S (K.vertex i) = s i := K.sectionOfVertices_vertex hp s v hv
  -- transport from the vertex `j` to a point of its open star
  have main : ∀ (x : K.stdRealization) (hx : x ∈ K.openStarB j),
      τ.toFun (K.linePath (K.vertex j) x (K.lineMap_vertex_mem_realization' hx)) =
        K.edgeHolonomy hp s j (v x) := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp x.2
    have hjf : (K.vertex j : ι → ℝ) ∈ closedFace f := by
      rw [coe_vertex]
      exact single_mem_closedFace (mem_of_mem_closedFace_of_ne_zero hxf (ne_of_gt hx))
    have hvf : (K.vertex (v x) : ι → ℝ) ∈ closedFace f := by
      rw [coe_vertex]
      exact single_mem_closedFace (mem_of_mem_closedFace_of_ne_zero hxf (ne_of_gt (hv x)))
    have h1 : ∀ t : I, (1 - (t : ℝ)) • (K.vertex j : ι → ℝ) +
        (t : ℝ) • (K.vertex (v x) : ι → ℝ) ∈ K.stdRealization := fun t =>
      closedFace_subset_realization K hf
        (convex_closedFace f hjf hvf (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _))
    rw [← K.map_linePath_mul τ hf hjf hvf hxf h1 (K.lineMap_vertex_mem_realization' (hv x))]
    have e1 : τ.toFun (K.linePath (K.vertex (v x)) x (K.lineMap_vertex_mem_realization' (hv x))) =
        1 := by
      change hp.fiberEquivGroup (S x) (hp.isCoveringMap.monodromy _ (S (K.vertex (v x)))) = 1
      rw [hSv (v x)]
      exact hp.fiberEquivGroup_self (S x)
    have e2 : τ.toFun (K.linePath (K.vertex j) (K.vertex (v x)) h1) =
        K.edgeHolonomy hp s j (v x) := by
      change hp.fiberEquivGroup (S (K.vertex (v x)))
        (hp.isCoveringMap.monodromy _ (S (K.vertex j))) = _
      rw [hSv (v x), hSv j, edgeHolonomy, dif_pos h1]
    rw [e1, e2, mul_one]
  have ha : a ∈ K.openStarB j := by have := hδ 0; rwa [δ.source] at this
  have hb : b ∈ K.openStarB j := by have := hδ 1; rwa [δ.target] at this
  obtain ⟨fa, hfa, hafa, hjfa⟩ := K.exists_face_of_mem_openStar ha
  obtain ⟨fb, hfb, hbfb, hjfb⟩ := K.exists_face_of_mem_openStar hb
  have t1 := K.map_mul_linePath_vertex τ δ hδ (K.lineMap_vertex_mem_realization ha)
    (K.lineMap_vertex_mem_realization hb)
  have t2 := K.map_linePath_mul_symm τ hfa hafa hjfa (K.lineMap_vertex_mem_realization ha)
    (K.lineMap_vertex_mem_realization' ha)
  have t3 := K.map_linePath_mul_symm τ hfb hbfb hjfb (K.lineMap_vertex_mem_realization hb)
    (K.lineMap_vertex_mem_realization' hb)
  rw [main a ha] at t2
  rw [main b hb] at t3
  rw [eq_inv_of_mul_eq_one_left t2, eq_inv_of_mul_eq_one_left t3] at t1
  rw [← t1, mul_assoc, inv_mul_cancel, mul_one]

variable {E' : Type*} [TopologicalSpace E'] [MulAction G E'] {p' : E' → K.stdRealization}

/-- Two quotient covering maps of the realisation of a simplicial complex, for the same group
and with chosen points over the vertices, that have the same edge holonomies are isomorphic: there
is a homeomorphism over the realisation that commutes with the group and carries the chosen
points to the chosen points. -/
theorem exists_isHomeomorph_of_edgeHolonomy_eq [LocallyPathConnectedSpace K.stdRealization]
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)
    (s : ∀ i, p ⁻¹' {K.vertex i}) (s' : ∀ i, p' ⁻¹' {K.vertex i})
    (h : ∀ i j, K.edgeHolonomy hp s i j = K.edgeHolonomy hp' s' i j) :
    ∃ φ : E → E', IsHomeomorph φ ∧ (∀ a, p' (φ a) = p a) ∧
      (∀ (g : G) (a : E), φ (g • a) = g • φ a) ∧ ∀ i, φ (s i) = s' i := by
  choose v hv using K.exists_mem_openStar
  have key : ∀ ⦃x y : K.stdRealization⦄ (γ : Path x y),
      (hp.pathTransport (K.sectionOfVertices hp s v hv)).toFun γ =
        (hp'.pathTransport (K.sectionOfVertices hp' s' v hv)).toFun γ := by
    intro x y γ
    refine PathTransport.eq_of_forall_nhds _ _ (fun z =>
      ⟨K.openStarB (v z), (K.isOpen_openStar _).mem_nhds (hv z), ?_⟩) γ
    intro a b δ hδ
    rw [K.pathTransport_sectionOfVertices hp s v hv δ hδ,
      K.pathTransport_sectionOfVertices hp' s' v hv δ hδ, h, h]
  obtain ⟨φ, hφ, hφp, hφG, hφS⟩ := IsQuotientCoveringMap.exists_isHomeomorph_of_pathTransport_eq
    hp hp' _ _ key
  refine ⟨φ, hφ, hφp, hφG, fun i => ?_⟩
  have := hφS (K.vertex i)
  rwa [K.sectionOfVertices_vertex hp s v hv i, K.sectionOfVertices_vertex hp' s' v hv i] at this

end Uniqueness

end AbstractSimplicialComplex

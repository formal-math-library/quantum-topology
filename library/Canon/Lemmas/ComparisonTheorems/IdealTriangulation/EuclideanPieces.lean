/-
Glued tetrahedra with all vertices truncated, made of truncated tetrahedra in Euclidean space.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Barycentric

/-!
# Glued tetrahedra in Euclidean space

A triangulation by glued tetrahedra is written in barycentric coordinates.  If all vertices are
truncated, its tetrahedra can be taken to be copies of one truncated tetrahedron in `ℝ³`, and its
gluing maps to be affine maps of `ℝ³` that permute the vertices.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_euclideanPieces`: the pieces, the gluing maps and the
  projection to the triangulated space.
-/

open Set Topology TuraevViro

namespace ComparisonTheorems.IdealTriangulation

variable (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The part of a tetrahedron where no barycentric coordinate exceeds `2 / 3`. -/
def standardPiece : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ convexHull ℝ (range b) ∧ ∀ a, b.coord a x ≤ 2 / 3}

/-- The affine function that vanishes where the barycentric coordinate at `a` is `2 / 3`. -/
noncomputable def standardCut (a : Fin 4) : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (2 / 3) - b.coord a

variable {b}

/-- The cutting function at `a` in terms of the barycentric coordinate at `a`. -/
theorem standardCut_apply (a : Fin 4) (x : EuclideanSpace ℝ (Fin 3)) :
    standardCut b a x = 2 / 3 - b.coord a x :=
  rfl

/-- The cutting function at a vertex is negative there: this corner is cut off. -/
theorem standardCut_vertex_neg (a : Fin 4) : standardCut b a (b a) < 0 := by
  rw [standardCut_apply, b.coord_apply_eq]
  norm_num

/-- The corners cut off at two vertices are disjoint. -/
theorem standardCut_pos {a c : Fin 4} (hac : a ≠ c) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ (range b)) (ha : standardCut b a x ≤ 0) : 0 < standardCut b c x := by
  have hx0 := mem_convexHull_iff.1 hx
  have h2 : ∑ k ∈ ({a, c} : Finset (Fin 4)), b.coord k x ≤ 1 :=
    b.sum_coord_apply_eq_one x ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hx0 k
  rw [Finset.sum_pair hac] at h2
  rw [standardCut_apply] at ha ⊢
  linarith

/-- The truncated tetrahedron is the part of the tetrahedron where no cutting function is
negative. -/
theorem standardPiece_eq :
    standardPiece b = {x | x ∈ convexHull ℝ (range b) ∧ ∀ a, 0 ≤ standardCut b a x} := by
  simp [standardPiece, standardCut_apply]

/-- A permutation of the vertices maps the truncated tetrahedron to itself. -/
theorem baryPerm_mem_standardPiece {σ : Equiv.Perm (Fin 4)} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ standardPiece b) : baryPerm b σ x ∈ standardPiece b :=
  ⟨mem_convexHull_iff.2 fun a => by
    rw [coord_baryPerm]
    exact mem_convexHull_iff.1 hx.1 _, fun a => by
    rw [coord_baryPerm]
    exact hx.2 _⟩

/-- A permutation of the vertices sends vertices to vertices. -/
theorem baryPerm_vertex (σ : Equiv.Perm (Fin 4)) (a : Fin 4) : baryPerm b σ (b a) = b (σ a) :=
  b.ext_elem fun c => by
    classical
    simp only [coord_baryPerm, b.coord_apply, Equiv.symm_apply_eq]

variable (b)

/-- The face of the truncated tetrahedron opposite to the vertex `a`. -/
def standardFace (a : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ standardPiece b ∧ b.coord a x = 0}

/-- The gluing of two faces given by a permutation of the vertices. -/
noncomputable def faceHomeomorph (σ : Equiv.Perm (Fin 4)) {a a' : Fin 4} (h : σ a = a') :
    standardFace b a ≃ₜ standardFace b a' where
  toFun x := ⟨baryPerm b σ x, baryPerm_mem_standardPiece x.2.1, by
    rw [coord_baryPerm, ← h, σ.symm_apply_apply]
    exact x.2.2⟩
  invFun x := ⟨baryPerm b σ.symm x, baryPerm_mem_standardPiece x.2.1, by
    rw [coord_baryPerm, Equiv.symm_symm, h]
    exact x.2.2⟩
  left_inv x := Subtype.ext (baryPerm_symm_baryPerm σ x.1)
  right_inv x := Subtype.ext (baryPerm_symm_baryPerm σ.symm x.1)
  continuous_toFun := ((baryPerm b σ).continuous_of_finiteDimensional.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((baryPerm b σ.symm).continuous_of_finiteDimensional.comp
    continuous_subtype_val).subtype_mk _

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The identifications of the truncated Euclidean tetrahedra by the gluing maps of `T`. -/
def StandardGlued (x y : Σ _ : T.Tet, standardPiece b) : Prop :=
  ∃ (f : T.Face) (u : standardFace b (T.side (f, false)).2),
    x = ⟨(T.side (f, false)).1, u, u.2.1⟩ ∧
      y = ⟨(T.side (f, true)).1, faceHomeomorph b _ (T.perm_apex f) u,
        (faceHomeomorph b _ (T.perm_apex f) u).2.1⟩

/-- The disjoint union of the tetrahedra of `T` is that of the truncated Euclidean tetrahedra. -/
noncomputable def sigmaHomeomorph (hI : ∀ t a, T.ideal t a) :
    (Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) ≃ₜ Σ _ : T.Tet, standardPiece b :=
  (IsHomeomorph.sigmaMap (Y := fun _ => standardPiece b) Function.bijective_id
    fun t => (truncatedHomeomorph b (hI t)).isHomeomorph).homeomorph _

/-- The identification with the truncated Euclidean tetrahedra keeps the barycentric coordinates. -/
theorem coord_sigmaHomeomorph (hI : ∀ t a, T.ideal t a)
    (p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) (a : Fin 4) :
    b.coord a (sigmaHomeomorph b hI p).2 = (p.2 : Fin 4 → ℝ) a :=
  coord_baryPoint p.2.2.1.2 a

/-- The gluing steps of `T` are those of the truncated Euclidean tetrahedra. -/
theorem glueStep_iff (hI : ∀ t a, T.ideal t a)
    (p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) :
    GlueStep T.side T.perm T.ideal p q ↔
      StandardGlued b (sigmaHomeomorph b hI p) (sigmaHomeomorph b hI q) := by
  constructor
  · rintro ⟨f, hp, h0, hq, hpq⟩
    obtain ⟨t, x⟩ := p
    obtain ⟨t', x'⟩ := q
    obtain rfl : t = (T.side (f, false)).1 := hp
    obtain rfl : t' = (T.side (f, true)).1 := hq
    refine ⟨f, ⟨(truncatedHomeomorph b (hI _) x).1, (truncatedHomeomorph b (hI _) x).2,
      (coord_baryPoint x.2.1.2 _).trans h0⟩, rfl, ?_⟩
    refine congrArg (Sigma.mk (T.side (f, true)).1) (Subtype.ext (b.ext_elem fun a => ?_))
    refine (coord_baryPoint x'.2.1.2 a).trans (Eq.trans ?_ (coord_baryPerm _ _ a).symm)
    exact (congrFun hpq a).trans (coord_baryPoint x.2.1.2 _).symm
  · rintro ⟨f, u, hp, hq⟩
    have h1 : p.1 = (T.side (f, false)).1 := congrArg Sigma.fst hp
    have h2 : q.1 = (T.side (f, true)).1 := congrArg Sigma.fst hq
    have hpu : ∀ a, (p.2 : Fin 4 → ℝ) a = b.coord a u := fun a => by
      rw [← coord_sigmaHomeomorph b hI, hp]
    have hqu : ∀ a, (q.2 : Fin 4 → ℝ) a = b.coord ((T.perm f).symm a) u := fun a => by
      rw [← coord_sigmaHomeomorph b hI, hq]
      exact coord_baryPerm _ _ a
    exact ⟨f, h1, (hpu _).trans u.2.2, h2, funext fun a => (hqu a).trans (hpu _).symm⟩

/-- **Glued tetrahedra in Euclidean space.**  If all vertices of the triangulation `T` of `M` are
truncated, `M` is the quotient space of copies of a truncated tetrahedron `P` in `ℝ³`, one for each
tetrahedron of `T`, by affine homeomorphisms between their faces, with the same barycentric
coordinates as in `T`. -/
theorem exists_euclideanPieces (hI : ∀ t a, T.ideal t a) :
    ∃ (v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
      (cut : Fin 4 → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (glue : ∀ f : T.Face, {x | x ∈ P ∧ v.coord (T.side (f, false)).2 x = 0} ≃ₜ
        {x | x ∈ P ∧ v.coord (T.side (f, true)).2 x = 0})
      (proj : (Σ _ : T.Tet, P) → M),
      (∀ a, cut a (v a) < 0) ∧
      (∀ a c, a ≠ c → ∀ x ∈ convexHull ℝ (range v), cut a x ≤ 0 → 0 < cut c x) ∧
      P = {x | x ∈ convexHull ℝ (range v) ∧ ∀ a, 0 ≤ cut a x} ∧
      (∀ f, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        (∀ x, (glue f x : EuclideanSpace ℝ (Fin 3)) = A x) ∧ ∀ a, A (v a) = v (T.perm f a)) ∧
      IsQuotientMap proj ∧
      (∀ x y, proj x = proj y ↔ Relation.EqvGen (fun x y : Σ _ : T.Tet, P =>
        ∃ (f : T.Face) (u : {x | x ∈ P ∧ v.coord (T.side (f, false)).2 x = 0}),
          x = ⟨(T.side (f, false)).1, u, u.2.1⟩ ∧
            y = ⟨(T.side (f, true)).1, glue f u, (glue f u).2.1⟩) x y) ∧
      ∀ (t : T.Tet) (x : Fin 4 → ℝ) (p : M),
        (∃ hx : x ∈ truncatedTetrahedron (T.ideal t), T.homeo (Quot.mk _ ⟨t, x, hx⟩) = p) ↔
          ∃ y : P, (∀ a, v.coord a y = x a) ∧ proj ⟨t, y⟩ = p := by
  obtain ⟨b⟩ := nonempty_affineBasis
  refine ⟨b, standardCut b, standardPiece b, fun f => faceHomeomorph b (T.perm f) (T.perm_apex f),
    fun y => T.homeo (Quot.mk _ ((sigmaHomeomorph b hI).symm y)), standardCut_vertex_neg,
    fun a c hac x hx => standardCut_pos hac hx, standardPiece_eq,
    fun f => ⟨baryPerm b (T.perm f), fun _ => rfl, baryPerm_vertex _⟩,
    T.homeo.isQuotientMap.comp
      (isQuotientMap_quot_mk.comp (sigmaHomeomorph b hI).symm.isQuotientMap),
    fun x y => T.homeo.injective.eq_iff.trans ?_, fun t x p => ⟨?_, ?_⟩⟩
  · let e := Quot.congr (sigmaHomeomorph b hI).toEquiv (glueStep_iff b hI)
    have h (z : Σ _ : T.Tet, standardPiece b) :
        e (Quot.mk _ ((sigmaHomeomorph b hI).symm z)) = Quot.mk _ z :=
      congrArg (Quot.mk _) ((sigmaHomeomorph b hI).apply_symm_apply z)
    exact e.apply_eq_iff_eq.symm.trans (by rw [h, h, Quot.eq]; rfl)
  · rintro ⟨hx, rfl⟩
    exact ⟨truncatedHomeomorph b (hI t) ⟨x, hx⟩, fun a => coord_baryPoint hx.1.2 a,
      congrArg (fun z => T.homeo (Quot.mk _ z))
        ((sigmaHomeomorph b hI).symm_apply_apply ⟨t, x, hx⟩)⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨⟨x', hx'⟩, rfl⟩ := (truncatedHomeomorph b (hI t)).surjective y
    obtain rfl : x' = x := funext fun a => (coord_baryPoint hx'.1.2 a).symm.trans (hy a)
    exact ⟨hx', congrArg (fun z => T.homeo (Quot.mk _ z))
      ((sigmaHomeomorph b hI).symm_apply_apply ⟨t, x', hx'⟩).symm⟩

end ComparisonTheorems.IdealTriangulation

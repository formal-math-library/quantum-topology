/-
Tests for orientations and fundamental classes of finite simplicial complexes.
-/
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Lemmas.SimplicialComplex.CycleOrientationReorder
import Canon.Lemmas.SimplicialComplex.DiscreteManifold
import Canon.Lemmas.SimplicialComplex.FreeFace
import Canon.Lemmas.SimplicialComplex.PointManifold
import Canon.Lemmas.SimplicialComplex.Points
import Canon.Lemmas.SimplicialComplex.ProjectivePlane
import Canon.Lemmas.SimplicialComplex.RelativeBoundaryLink
import Canon.Lemmas.SimplicialComplex.SegmentCircleManifold
import Canon.Lemmas.SimplicialComplex.SimplexRelative
import Canon.Lemmas.SimplicialComplex.SphereOrientation
import Canon.Lemmas.SimplicialComplex.UnitSegment
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# Tests for orientations and fundamental classes

The boundary of the standard `(n + 1)`-simplex, a triangulated `n`-sphere, has the orientation
with the signs `(-1) ^ k`; for `n ≥ 1` it has exactly two orientations, and the fundamental class
of each generates its simplicial homology in degree `n` freely.  The standard simplex of
dimension `n + 1` has no orientation in dimension `n + 1`: its top simplex is not a cycle.  A
complex with infinitely many simplices has none either.  In dimension `0` every choice of signs
is an orientation, and the fundamental class of a point generates its homology in degree `0`:
it is the class of the point with its sign, and of no other chain.
The orientations and their fundamental classes do not depend on the order of the vertices.  The
complex with one point is an oriented rational homology manifold of dimension `0` only.  A
complex of points of the real line is a rational homology manifold of dimension `0` exactly when
its set of points is discrete, and an oriented one exactly when it is finite: the sphere of
dimension `0` is one, the integers are a rational homology manifold which is not oriented, and
the points `1 / (k + 1)` with their limit `0` are not a rational homology manifold.

In dimension `1`: a locally finite complex whose polyhedron is a manifold of dimension `n`
without boundary is a rational homology manifold of dimension `n`, and of no other dimension
when it is not empty.  The boundary of a triangle, a circle, is a rational homology manifold of
dimension `1` only; it has exactly two orientations and is an oriented rational homology
manifold.  The segment `[0, 1]` has the local homology of a `1`-manifold exactly at the points
other than its two ends, where the local homology vanishes: it is not a rational homology
manifold of any dimension.

For complexes with boundary: the boundary modulo which the orientations are cycles is the
boundary `Geometry.SimplicialComplex.boundary` of the complex; the boundary of the standard
`m`-simplex as a complex of dimension `m` is the complex of its proper faces, the simplex has
exactly two orientations relative to it, and the fundamental class of each generates the
homology of the simplex relative to its boundary in degree `m` freely.  The triangulated sphere
has no boundary, and for a complex without boundary the orientations relative to the boundary are
the orientations, with the same fundamental classes.
A closed surface which cannot be oriented: the triangulation of the real projective plane with
six vertices and ten triangles has no boundary, each of its edges being a face of two triangles,
and no orientation in dimension `2`, whatever the order of its vertices.
-/

namespace Geometry.SimplicialComplex.RationalHomologySanity

section General

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] (K : SimplicialComplex ℝ E)
  [LinearOrder K.vertices]

/-- In dimension `0` every `0`-chain is a cycle, so that every choice of a sign for each vertex
of a finite complex is an orientation. -/
theorem bijective_sign_of_dim_zero (hK : K.faces.Finite) :
    Function.Bijective fun o : K.CycleOrientation 0 => o.sign := by
  refine ⟨fun o o' h => CycleOrientation.ext h, fun ε => ⟨⟨hK, ε, ?_⟩, rfl⟩⟩
  have h : (K.abstractComplex.simplicialChainComplex ℤ).d 0 (0 - 1) = 0 :=
    (K.abstractComplex.simplicialChainComplex ℤ).shape _ _ (by simp)
  rw [h]
  rfl

variable {K} {n : ℕ}

/-- In the sum of the oriented `n`-simplices of an orientation, each `n`-simplex has its sign as
coefficient. -/
theorem finsum_single_sign_apply (o : K.CycleOrientation n) (s : K.abstractComplex.Simplex n) :
    (∑ᶠ t, Finsupp.single t (o.sign t : ℤ)) s = o.sign s :=
  o.signedSum_sign_apply s

/-- The fundamental class of an orientation is the homology class of the sum of the
`n`-simplices with their signs. -/
theorem fundamentalClass_eq_cycleClass (o : K.CycleOrientation n) :
    o.fundamentalClass =
      AlgebraicTopology.cycleClass ℤ (K.abstractComplex.simplicialChainComplex ℤ) n
        (∑ᶠ s, Finsupp.single s (o.sign s : ℤ)) :=
  o.fundamentalClass_eq_cycleClass

/-- Giving every `n`-simplex the other orientation gives an orientation again, and its
fundamental class is the opposite class. -/
theorem exists_sign_eq_neg_fundamentalClass_eq_neg (o : K.CycleOrientation n) :
    ∃ o' : K.CycleOrientation n,
      (∀ s, o'.sign s = -o.sign s) ∧ o'.fundamentalClass = -o.fundamentalClass :=
  ⟨o.reverse, fun _ => rfl, o.fundamentalClass_reverse⟩

/-- The orientations of a complex and their fundamental classes do not depend on the order of
the vertices: for two orders there are a bijection between the orientations and an isomorphism
between the simplicial homology groups in degree `n` which carries the fundamental class of
each orientation to the fundamental class of the corresponding orientation. -/
theorem exists_equiv_forall_fundamentalClass_eq (K : SimplicialComplex ℝ E)
    (o₁ o₂ : LinearOrder K.vertices) (n : ℕ) :
    ∃ (f : @CycleOrientation E _ _ K o₁ n ≃ @CycleOrientation E _ _ K o₂ n)
      (φ : (@AbstractSimplicialComplex.simplicialChainComplex K.vertices o₁ K.abstractComplex
          ℤ _).homology n ≅
        (@AbstractSimplicialComplex.simplicialChainComplex K.vertices o₂ K.abstractComplex
          ℤ _).homology n),
      ∀ o : @CycleOrientation E _ _ K o₁ n,
        φ.hom.hom (@CycleOrientation.fundamentalClass E _ _ K o₁ n o) =
          @CycleOrientation.fundamentalClass E _ _ K o₂ n (f o) :=
  CycleOrientation.exists_equiv_forall_fundamentalClass_eq K o₁ o₂ n

/-! ### Orientations relative to the boundary -/

/-- A choice of signs on the `n`-simplices of `K` is an orientation relative to the boundary
exactly when `K` is finite and, in the boundary of the signed sum of the `n`-simplices, every
`(n - 1)`-simplex with a coefficient other than `0` lies in the boundary of `K`, that is, in an
`(n - 1)`-simplex which is a face of exactly one `n`-simplex. -/
theorem exists_relBoundary_sign_eq_iff (ε : K.abstractComplex.Simplex n → ℤˣ) :
    (∃ o : CycleOrientation.RelBoundary K n, o.sign = ε) ↔ K.faces.Finite ∧
      ∀ t : K.abstractComplex.Simplex (n - 1), t.vertices ∉ K.abstractComplex.boundary n →
        Finsupp.lapply (R := ℤ) t
          (((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom
            (∑ᶠ s, Finsupp.single s (ε s : ℤ))) = 0 :=
  CycleOrientation.RelBoundary.exists_sign_eq_iff ε

omit [LinearOrder K.vertices] in
/-- The boundary of `K` modulo which these orientations are cycles is the boundary
`Geometry.SimplicialComplex.boundary` of `K` as a complex of dimension `n`: a set of vertices of
`K` spans a simplex of the one exactly when it is a face of the other. -/
theorem mem_boundary_abstractComplex_iff (s : Finset K.vertices) :
    s ∈ K.abstractComplex.boundary n ↔
      s.map (Function.Embedding.subtype _) ∈ (K.boundary n).faces :=
  mem_boundary_abstractComplex_iff_mem_faces_boundary n s

/-- In terms of the boundary `Geometry.SimplicialComplex.boundary` of `K`: a choice of signs on
the `n`-simplices of `K` is an orientation relative to the boundary exactly when `K` is finite
and, in the boundary of the signed sum of the `n`-simplices, every `(n - 1)`-simplex which is
not a face of the boundary of `K` has the coefficient `0`. -/
theorem exists_relBoundary_sign_eq_iff_of_boundary (ε : K.abstractComplex.Simplex n → ℤˣ) :
    (∃ o : CycleOrientation.RelBoundary K n, o.sign = ε) ↔ K.faces.Finite ∧
      ∀ t : K.abstractComplex.Simplex (n - 1),
        t.vertices.map (Function.Embedding.subtype _) ∉ (K.boundary n).faces →
          Finsupp.lapply (R := ℤ) t
            (((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom
              (∑ᶠ s, Finsupp.single s (ε s : ℤ))) = 0 :=
  CycleOrientation.RelBoundary.exists_sign_eq_iff_of_boundary ε

/-- An orientation of `K`, whose signed sum is a cycle, is an orientation relative to the
boundary, and its fundamental class in `H_n(K, ∂K; ℤ)` is the image of its fundamental class in
`H_n(K; ℤ)` under the map induced by the quotient map of the chain complexes. -/
theorem exists_relBoundary_fundamentalClass_eq_homologyMap (o : K.CycleOrientation n) :
    ∃ r : CycleOrientation.RelBoundary K n, r.sign = o.sign ∧ r.fundamentalClass =
      (HomologicalComplex.homologyMap (K.abstractComplex.toRelativeChainComplex n) n).hom
        o.fundamentalClass :=
  ⟨o.toRelBoundary, rfl, o.fundamentalClass_toRelBoundary⟩

/-- When `K` has no boundary, the orientations relative to the boundary are the orientations,
and the homology modulo the boundary is the simplicial homology of `K`: every orientation
relative to the boundary has the signs of exactly one orientation, and the quotient map of the
chain complexes induces a bijection on homology in degree `n`. -/
theorem relBoundary_of_boundary_eq_bot (h : K.abstractComplex.boundary n = ⊥) :
    (∀ r : CycleOrientation.RelBoundary K n, ∃! o : K.CycleOrientation n, o.sign = r.sign) ∧
      Function.Bijective
        (HomologicalComplex.homologyMap (K.abstractComplex.toRelativeChainComplex n) n).hom :=
  ⟨fun r => ⟨(CycleOrientation.relBoundaryEquiv h).symm r, rfl,
      fun _ ho => CycleOrientation.ext ho⟩,
    AbstractSimplicialComplex.bijective_homologyMap_toRelativeChainComplex h n⟩

/-- The orientation and the fundamental class determine each other: in a complex without
`(n + 1)`-simplices, two orientations relative to the boundary with the same fundamental class
are equal. -/
theorem relBoundary_fundamentalClass_injective [IsEmpty (K.abstractComplex.Simplex (n + 1))] :
    Function.Injective fun o : CycleOrientation.RelBoundary K n => o.fundamentalClass :=
  CycleOrientation.RelBoundary.fundamentalClass_injective

/-- Giving every `n`-simplex the other orientation gives an orientation relative to the
boundary again, and its fundamental class is the opposite class. -/
theorem exists_relBoundary_sign_eq_neg_fundamentalClass_eq_neg
    (o : CycleOrientation.RelBoundary K n) :
    ∃ o' : CycleOrientation.RelBoundary K n,
      (∀ s, o'.sign s = -o.sign s) ∧ o'.fundamentalClass = -o.fundamentalClass :=
  ⟨o.reverse, fun _ => rfl, o.fundamentalClass_reverse⟩

end General

/-! ### A complex with infinitely many simplices -/

/-- The complex of the integer points of the real line has infinitely many simplices: it has no
orientation, although every `0`-chain is a cycle. -/
theorem isEmpty_cycleOrientation_integers :
    IsEmpty ((ofPoints (Set.range ((↑) : ℤ → ℝ))).CycleOrientation 0) :=
  ⟨fun o => Set.infinite_range_of_injective Int.cast_injective
    ((finite_faces_ofPoints_iff _).1 o.finite)⟩

/-- The complex of the integer points of the real line has no orientation relative to its
boundary either. -/
theorem isEmpty_relBoundary_integers :
    IsEmpty (CycleOrientation.RelBoundary (ofPoints (Set.range ((↑) : ℤ → ℝ))) 0) :=
  ⟨fun o => Set.infinite_range_of_injective Int.cast_injective
    ((finite_faces_ofPoints_iff _).1 o.finite)⟩

/-! ### The boundary of a simplex -/

/-- The boundary of the standard `(n + 1)`-simplex, a triangulated `n`-sphere with its vertices
`e₀ < ⋯ < e_{n+1}` ordered by their indices, has an orientation: the `n`-simplex which does not
contain the vertex `e_k` gets the sign `(-1) ^ k`. -/
theorem exists_cycleOrientation_stdSimplexBoundary (n : ℕ) :
    letI : LinearOrder (stdSimplexBoundary (n + 1)).vertices :=
      onFinsuppVertexOrder (AbstractSimplicialComplex.simplexSphere n)
    ∃ o : (stdSimplexBoundary (n + 1)).CycleOrientation n,
      ∀ (s : (stdSimplexBoundary (n + 1)).abstractComplex.Simplex n) (k : Fin (n + 2)),
        (∀ v ∈ s.vertices, (v : Fin (n + 2) →₀ ℝ) ≠ Finsupp.single k 1) →
          (o.sign s : ℤ) = (-1) ^ (k : ℕ) :=
  ⟨sphereOrientation n, sphereOrientation_sign_of_notMem n⟩

/-- The boundary of the standard `(q + 2)`-simplex, a triangulated sphere of dimension `q + 1`,
has exactly two orientations, whatever the order of its vertices. -/
theorem natCard_cycleOrientation_stdSimplexBoundary (q : ℕ)
    [inst : LinearOrder (stdSimplexBoundary (q + 2)).vertices] :
    Nat.card ((stdSimplexBoundary (q + 2)).CycleOrientation (q + 1)) = 2 :=
  @natCard_cycleOrientation_sphere q inst

/-- For every orientation of the boundary of the standard `(q + 2)`-simplex, whatever the order
of its vertices, every class of its simplicial homology in degree `q + 1` is a multiple of the
fundamental class by exactly one integer: the homology is infinite cyclic, generated by the
fundamental class. -/
theorem existsUnique_zsmul_fundamentalClass_stdSimplexBoundary (q : ℕ)
    [inst : LinearOrder (stdSimplexBoundary (q + 2)).vertices]
    (o : (stdSimplexBoundary (q + 2)).CycleOrientation (q + 1))
    (x : ((stdSimplexBoundary (q + 2)).abstractComplex.simplicialChainComplex ℤ).homology
      (q + 1)) :
    ∃! m : ℤ, x = m • o.fundamentalClass :=
  @existsUnique_zsmul_fundamentalClass_sphere q inst o x

/-! ### A simplex -/

/-- The standard `(n + 1)`-simplex has no orientation in dimension `n + 1`, whatever the order
of its vertices: its only `(n + 1)`-simplex has a boundary which is not zero. -/
theorem isEmpty_cycleOrientation_stdSimplex (n : ℕ)
    [inst : LinearOrder (stdSimplex (n + 1)).vertices] :
    IsEmpty ((stdSimplex (n + 1)).CycleOrientation (n + 1)) :=
  @isEmpty_cycleOrientation_simplex n inst

/-- The boundary of the standard `m`-simplex in dimension `m` is the complex of its proper
faces: a set of vertices lies in the boundary exactly when it is the set of vertices of a face
of the boundary of the standard `m`-simplex.  The standard `m`-simplex has exactly two
orientations relative to this boundary, whatever the order of its vertices, although for
`m ≥ 1` its only `m`-simplex is not a cycle. -/
theorem natCard_relBoundary_stdSimplex (m : ℕ) :
    (∀ s : Finset (stdSimplex m).vertices, s ∈ (stdSimplex m).abstractComplex.boundary m ↔
      s.map (Function.Embedding.subtype _) ∈ (stdSimplexBoundary m).faces) ∧
    ∀ [LinearOrder (stdSimplex m).vertices],
      Nat.card (CycleOrientation.RelBoundary (stdSimplex m) m) = 2 :=
  ⟨mem_boundary_abstractComplex_simplex_iff m _ (fun _ => Iff.rfl),
    fun {inst} => @natCard_relBoundary_simplex m inst⟩

/-- For every orientation of the standard `m`-simplex relative to its boundary, whatever the
order of its vertices, every class of the simplicial homology of the simplex modulo its
boundary in degree `m` is a multiple of the fundamental class by exactly one integer:
`H_m(Δ, ∂Δ; ℤ)` is infinite cyclic, generated by the fundamental class. -/
theorem existsUnique_zsmul_relBoundary_fundamentalClass_stdSimplex (m : ℕ)
    [inst : LinearOrder (stdSimplex m).vertices]
    (o : CycleOrientation.RelBoundary (stdSimplex m) m)
    (z : ((stdSimplex m).abstractComplex.relativeChainComplex m).homology m) :
    ∃! k : ℤ, z = k • o.fundamentalClass :=
  @existsUnique_zsmul_fundamentalClass_simplex m inst o z

/-! ### The boundary of a simplex has no boundary -/

/-- The boundary of the standard `(q + 2)`-simplex, a triangulated sphere of dimension `q + 1`,
has no boundary in dimension `q + 1`: each of its `q`-simplices is a face of two
`(q + 1)`-simplices.  It has exactly two orientations relative to its boundary, whatever the
order of its vertices: they are its two orientations. -/
theorem natCard_relBoundary_stdSimplexBoundary (q : ℕ) :
    (stdSimplexBoundary (q + 2)).abstractComplex.boundary (q + 1) = ⊥ ∧
    ∀ [LinearOrder (stdSimplexBoundary (q + 2)).vertices],
      Nat.card (CycleOrientation.RelBoundary (stdSimplexBoundary (q + 2)) (q + 1)) = 2 :=
  ⟨boundary_abstractComplex_sphere (q + 1), fun {inst} => @natCard_relBoundary_sphere q inst⟩

/-! ### A closed surface which cannot be oriented -/

/-- The triangulation of the real projective plane with six vertices is the complex on the
vertices `0, …, 5` whose simplices are the non-empty subsets of the ten triangles listed.  Its
standard realisation has no boundary in dimension `2`, each edge being a face of two triangles,
and no orientation in dimension `2`, whatever the order of its vertices: no choice of signs on
the ten triangles makes their sum a cycle. -/
theorem isEmpty_cycleOrientation_projectivePlane :
    (∀ s : Finset (Fin 6), s ∈ HemiIcosahedron.complex ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5},
        {1, 2, 4}, {1, 3, 4}, {1, 3, 5}, {2, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))),
        s ⊆ t) ∧
    (onFinsupp (𝕜 := ℝ)
      HemiIcosahedron.complex.toPreAbstractSimplicialComplex).abstractComplex.boundary 2 = ⊥ ∧
    ∀ [LinearOrder (onFinsupp (𝕜 := ℝ)
      HemiIcosahedron.complex.toPreAbstractSimplicialComplex).vertices],
      IsEmpty ((onFinsupp (𝕜 := ℝ)
        HemiIcosahedron.complex.toPreAbstractSimplicialComplex).CycleOrientation 2) :=
  ⟨HemiIcosahedron.mem_complex_iff, boundary_abstractComplex_hemiIcosahedron,
    fun {inst} => @isEmpty_cycleOrientation_hemiIcosahedron inst⟩

/-! ### A point -/

/-- A complex of points has no simplex of positive dimension. -/
theorem isEmpty_simplex_succ_ofPoints (S : Set ℝ) (n : ℕ) :
    IsEmpty ((ofPoints S).abstractComplex.Simplex (n + 1)) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨x, -, hx⟩ := s.mem
  have hc := congrArg Finset.card hx
  rw [Finset.card_map, s.card_eq, Finset.card_singleton] at hc
  omega

/-- The complex with one point has no simplex of positive dimension `n + 1`: the empty choice of
signs is its only orientation in that dimension, the sum of no simplices being a cycle. -/
theorem natCard_cycleOrientation_point_succ (n : ℕ) :
    Nat.card ((ofPoints ({0} : Set ℝ)).CycleOrientation (n + 1)) = 1 := by
  have := isEmpty_simplex_succ_ofPoints ({0} : Set ℝ) n
  have hfin : (ofPoints ({0} : Set ℝ)).faces.Finite :=
    (finite_faces_ofPoints_iff _).2 (Set.finite_singleton 0)
  have hsum : (ofPoints ({0} : Set ℝ)).signedSum (n + 1) isEmptyElim = 0 := finsum_of_isEmpty _
  have : Subsingleton ((ofPoints ({0} : Set ℝ)).CycleOrientation (n + 1)) :=
    ⟨fun o o' => CycleOrientation.ext (funext fun s => isEmptyElim s)⟩
  have : Nonempty ((ofPoints ({0} : Set ℝ)).CycleOrientation (n + 1)) :=
    ⟨⟨hfin, isEmptyElim, by rw [hsum]; exact map_zero _⟩⟩
  exact Nat.card_unique

/-- For each of the two orientations of the complex with one point, every class of the
simplicial homology in degree `0` is a multiple of the fundamental class by exactly one integer:
the homology is infinite cyclic, generated by the fundamental class. -/
theorem existsUnique_zsmul_fundamentalClass_point
    (o : (ofPoints ({0} : Set ℝ)).CycleOrientation 0)
    (x : ((ofPoints ({0} : Set ℝ)).abstractComplex.simplicialChainComplex ℤ).homology 0) :
    ∃! m : ℤ, x = m • o.fundamentalClass := by
  have := isEmpty_simplex_succ_ofPoints ({0} : Set ℝ) 0
  have hv : (0 : ℝ) ∈ (ofPoints ({0} : Set ℝ)).vertices := mem_faces_ofPoints.2 ⟨0, rfl, rfl⟩
  let v : (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0 :=
    ⟨{⟨0, hv⟩}, mem_faces_ofPoints.2 ⟨0, rfl, rfl⟩, rfl⟩
  have hsub : ∀ s : (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0, s = v := by
    intro s
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 s.card_eq
    obtain ⟨x, hx0, hx⟩ := s.mem
    refine AbstractSimplicialComplex.Simplex.ext (hy.trans ?_)
    rw [Finset.singleton_inj]
    refine Subtype.ext ?_
    rw [hy, Finset.map_singleton, Finset.singleton_inj] at hx
    exact hx.trans hx0
  have hμ : o.fundamentalClass = AlgebraicTopology.cycleClass ℤ _ 0
      ((o.sign v : ℤ) • (Finsupp.single v (1 : ℤ) :
        (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0 →₀ ℤ)) := by
    rw [o.fundamentalClass_eq_cycleClass]
    refine congrArg _ (Finsupp.ext fun s => ?_)
    rw [hsub s, o.signedSum_sign_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
  have hsmul : ∀ m : ℤ, m • o.fundamentalClass = AlgebraicTopology.cycleClass ℤ _ 0
      ((m * (o.sign v : ℤ)) • (Finsupp.single v (1 : ℤ) :
        (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0 →₀ ℤ)) := by
    intro m
    rw [hμ, mul_smul]
    exact ((AlgebraicTopology.cycleClass_smul ℤ 0 m _ (AlgebraicTopology.isCycle_zero ℤ _)).trans
      (int_smul_eq_zsmul _ m _)).symm
  obtain ⟨c, -, rfl⟩ := AlgebraicTopology.exists_cycleClass ℤ 0 x
  let c' : (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0 →₀ ℤ := c
  have hc : c' = (c' v * (o.sign v : ℤ) * (o.sign v : ℤ)) • Finsupp.single v (1 : ℤ) := by
    refine Finsupp.ext fun s => ?_
    rw [hsub s, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
  refine ⟨c' v * (o.sign v : ℤ), ?_, fun m hm => ?_⟩
  · dsimp only
    rw [hsmul]
    exact congrArg _ hc
  · dsimp only at hm
    rw [hsmul] at hm
    have h0 : AlgebraicTopology.cycleClass ℤ
        ((ofPoints ({0} : Set ℝ)).abstractComplex.simplicialChainComplex ℤ) 0
        (c' - (m * (o.sign v : ℤ)) • Finsupp.single v (1 : ℤ)) = 0 :=
      (AlgebraicTopology.cycleClass_sub ℤ 0 c _ (AlgebraicTopology.isCycle_zero ℤ _)
        (AlgebraicTopology.isCycle_zero ℤ _)).trans (sub_eq_zero.2 hm)
    have h1 := congrArg (fun f : (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0 →₀ ℤ => f v)
      ((AbstractSimplicialComplex.cycleClass_zero_eq_zero_iff _).1 h0)
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one, Finsupp.zero_apply] at h1
    have h2 : c' v = m * (o.sign v : ℤ) := sub_eq_zero.1 h1
    rw [h2, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

/-- In the complex with one point, a `0`-chain has the fundamental class of an orientation as
its homology class exactly when its coefficient at the vertex is the sign of the vertex: the
class is that of the vertex with its sign, and of no other chain.  For the sign `1` it is the
class of the vertex, which is not its own opposite. -/
theorem cycleClass_eq_fundamentalClass_point_iff
    (o : (ofPoints ({0} : Set ℝ)).CycleOrientation 0)
    (c : (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0 →₀ ℤ) :
    AlgebraicTopology.cycleClass ℤ
        ((ofPoints ({0} : Set ℝ)).abstractComplex.simplicialChainComplex ℤ) 0 c =
      o.fundamentalClass ↔ ∀ s, c s = o.sign s := by
  have := isEmpty_simplex_succ_ofPoints ({0} : Set ℝ) 0
  rw [o.fundamentalClass_eq_cycleClass]
  constructor
  · intro h s
    have h0 := (AlgebraicTopology.cycleClass_sub ℤ
      (K := (ofPoints ({0} : Set ℝ)).abstractComplex.simplicialChainComplex ℤ) 0 c
      ((ofPoints ({0} : Set ℝ)).signedSum 0 o.sign)
      (AlgebraicTopology.isCycle_zero ℤ _) (AlgebraicTopology.isCycle_zero ℤ _)).trans
        (sub_eq_zero.2 h)
    have h1 := congrArg (fun f : (ofPoints ({0} : Set ℝ)).abstractComplex.Simplex 0 →₀ ℤ => f s)
      ((AbstractSimplicialComplex.cycleClass_zero_eq_zero_iff _).1 h0)
    have h2 : c s - (ofPoints ({0} : Set ℝ)).signedSum 0 o.sign s = 0 := h1
    rw [o.signedSum_sign_apply] at h2
    exact sub_eq_zero.1 h2
  · intro h
    refine congrArg _ (Finsupp.ext fun s => ?_)
    rw [h s, o.signedSum_sign_apply]

/-! ### Rational homology manifolds -/

/-- The complex with one point is a rational homology manifold of dimension `0`: its local
homology at the point is `ℚ` in degree `0` and zero in the other degrees. -/
theorem isRationalHomologyManifold_point :
    (ofPoints ({0} : Set ℝ)).IsRationalHomologyManifold 0 :=
  isRationalHomologyManifold_ofPoints_singleton 0

/-- The complex with one point is not a rational homology manifold of a positive dimension
`n + 1`: its local homology in degree `n + 1` is zero, not `ℚ`. -/
theorem not_isRationalHomologyManifold_point_succ (n : ℕ) :
    ¬ (ofPoints ({0} : Set ℝ)).IsRationalHomologyManifold (n + 1) :=
  not_isRationalHomologyManifold_ofPoints_singleton_succ 0 n

/-- The complex with one point is an oriented rational homology manifold of dimension `0`. -/
theorem isOrientedRationalHomologyManifold_point :
    (ofPoints ({0} : Set ℝ)).IsOrientedRationalHomologyManifold 0 :=
  ⟨isRationalHomologyManifold_ofPoints_singleton 0, inferInstance,
    ((bijective_sign_of_dim_zero _
      ((finite_faces_ofPoints_iff _).2 (Set.finite_singleton 0))).2 fun _ => 1).nonempty⟩

/-- The complex with one point is not an oriented rational homology manifold of a positive
dimension `n + 1`, although it has an orientation in that dimension: it is not a rational
homology manifold of that dimension. -/
theorem not_isOrientedRationalHomologyManifold_point_succ (n : ℕ) :
    ¬ (ofPoints ({0} : Set ℝ)).IsOrientedRationalHomologyManifold (n + 1) :=
  fun h => not_isRationalHomologyManifold_ofPoints_singleton_succ 0 n h.1

/-- The segment `[0, 1]` is not an oriented rational homology manifold of dimension `1`: for no
order of its two vertices is the signed sum of its only `1`-simplex a cycle. -/
theorem not_isOrientedRationalHomologyManifold_unitSegment :
    ¬ unitSegment.IsOrientedRationalHomologyManifold 1 :=
  fun h => by
    obtain ⟨inst, ⟨o⟩⟩ := h.2
    exact (@isEmpty_cycleOrientation_unitSegment inst).false o

/-! ### Complexes of points -/

/-- A complex of points of the real line is a rational homology manifold of dimension `0`
exactly when its set of points is discrete: it is then locally finite, and its local homology at
each point is `ℚ` in degree `0` and zero in the other degrees. -/
theorem isRationalHomologyManifold_ofPoints_zero_iff (S : Set ℝ) :
    (ofPoints S).IsRationalHomologyManifold 0 ↔ DiscreteTopology S :=
  Geometry.SimplicialComplex.isRationalHomologyManifold_ofPoints_zero_iff S

/-- A complex of points of the real line is an oriented rational homology manifold of dimension
`0` exactly when it has finitely many points. -/
theorem isOrientedRationalHomologyManifold_ofPoints_zero_iff (S : Set ℝ) :
    (ofPoints S).IsOrientedRationalHomologyManifold 0 ↔ S.Finite :=
  Geometry.SimplicialComplex.isOrientedRationalHomologyManifold_ofPoints_zero_iff S

/-- The sphere of dimension `0`, the two points `-1` and `1` of the real line, is an oriented
rational homology manifold of dimension `0`. -/
theorem isOrientedRationalHomologyManifold_zeroSphere :
    (ofPoints ({-1, 1} : Set ℝ)).IsOrientedRationalHomologyManifold 0 :=
  (Geometry.SimplicialComplex.isOrientedRationalHomologyManifold_ofPoints_zero_iff _).2
    (Set.toFinite _)

/-- The integer points of the real line form a rational homology manifold of dimension `0`. -/
theorem isRationalHomologyManifold_integers :
    (ofPoints (Set.range ((↑) : ℤ → ℝ))).IsRationalHomologyManifold 0 :=
  (Geometry.SimplicialComplex.isRationalHomologyManifold_ofPoints_zero_iff _).2 inferInstance

/-- The rational homology manifold of the integer points of the real line is not compact: it is
not an oriented rational homology manifold, for want of an orientation. -/
theorem not_isOrientedRationalHomologyManifold_integers :
    ¬ (ofPoints (Set.range ((↑) : ℤ → ℝ))).IsOrientedRationalHomologyManifold 0 :=
  fun h => Set.infinite_range_of_injective Int.cast_injective
    ((Geometry.SimplicialComplex.isOrientedRationalHomologyManifold_ofPoints_zero_iff _).1 h)

/-- The complex of the points `1 / (k + 1)` of the real line and their limit `0` has the local
rational homology of a `0`-manifold at each of its points, but it is not locally finite at `0`:
it is not a rational homology manifold. -/
theorem not_isRationalHomologyManifold_ofPoints_sequence :
    (∀ x ∈ insert (0 : ℝ) (Set.range fun k : ℕ => 1 / ((k : ℝ) + 1)),
        (ofPoints (insert (0 : ℝ)
          (Set.range fun k : ℕ => 1 / ((k : ℝ) + 1)))).IsRationalManifoldPoint x 0) ∧
      ¬ (ofPoints (insert (0 : ℝ)
        (Set.range fun k : ℕ => 1 / ((k : ℝ) + 1)))).IsRationalHomologyManifold 0 :=
  ⟨fun _ hx => isRationalManifoldPoint_ofPoints_harmonicPoints hx, fun h =>
    not_discreteTopology_harmonicPoints
      ((Geometry.SimplicialComplex.isRationalHomologyManifold_ofPoints_zero_iff harmonicPoints).1
        h)⟩

/-! ### The circle and the segment -/

/-- A locally finite simplicial complex whose polyhedron is homeomorphic to a manifold of
dimension `n` without boundary, a space with charts in `ℝⁿ`, is a rational homology manifold of
dimension `n`. -/
theorem isRationalHomologyManifold_of_homeomorph {E : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {K : SimplicialComplex ℝ E} (hK : K.IsLocallyFinite) {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : K.space ≃ₜ M) :
    K.IsRationalHomologyManifold n := by
  have key := hK.isRationalHomologyManifold_of_homeomorph (F := EuclideanSpace ℝ (Fin n)) h
  rwa [finrank_euclideanSpace_fin] at key

/-- The dimension of a rational homology manifold which is not empty is determined: the local
homology at a point is `ℚ` in one degree only. -/
theorem eq_of_isRationalHomologyManifold {E : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {K : SimplicialComplex ℝ E} (hK : K.space.Nonempty) {m n : ℕ}
    (hm : K.IsRationalHomologyManifold m) (hn : K.IsRationalHomologyManifold n) : m = n := by
  obtain ⟨x, hx⟩ := hK
  exact (hm.isRationalManifoldPoint x hx).eq (hn.isRationalManifoldPoint x hx)

/-- The boundary of a triangle, a triangulated circle, is a rational homology manifold of
dimension `1` and of no other dimension: its local homology at each point is `ℚ` in degree `1`
and zero in the other degrees. -/
theorem isRationalHomologyManifold_triangleBoundary_iff (n : ℕ) :
    triangleBoundary.IsRationalHomologyManifold n ↔ n = 1 :=
  Geometry.SimplicialComplex.isRationalHomologyManifold_triangleBoundary_iff n

/-- The boundary of a triangle has exactly two orientations in dimension `1`, for every order of
its three vertices. -/
theorem natCard_cycleOrientation_triangleBoundary [LinearOrder triangleBoundary.vertices] :
    Nat.card (triangleBoundary.CycleOrientation 1) = 2 :=
  Geometry.SimplicialComplex.natCard_cycleOrientation_triangleBoundary

/-- The boundary of a triangle, a triangulated circle, is an oriented rational homology manifold
of dimension `1`. -/
theorem isOrientedRationalHomologyManifold_triangleBoundary :
    triangleBoundary.IsOrientedRationalHomologyManifold 1 :=
  Geometry.SimplicialComplex.isOrientedRationalHomologyManifold_triangleBoundary

/-- The local homology of the segment `[0, 1]` at its end `0` vanishes in every degree. -/
theorem isZero_localHomology_unitSegment_zero (i : ℕ) :
    CategoryTheory.Limits.IsZero (unitSegment.localHomology 0 i) :=
  Geometry.SimplicialComplex.isZero_localHomology_unitSegment_zero i

/-- The segment `[0, 1]` has the local rational homology of a `1`-manifold at the point `x`
exactly when `0 < x < 1`: not at its two ends, where the local homology vanishes in every
degree, and not off the segment. -/
theorem isRationalManifoldPoint_unitSegment_iff (x : ℝ) :
    unitSegment.IsRationalManifoldPoint x 1 ↔ 0 < x ∧ x < 1 :=
  Geometry.SimplicialComplex.isRationalManifoldPoint_unitSegment_iff x

/-- The segment `[0, 1]`, a manifold with boundary, is not a rational homology manifold of any
dimension: at its end `0` the local homology is not `ℚ` in any degree. -/
theorem not_isRationalHomologyManifold_unitSegment (n : ℕ) :
    ¬ unitSegment.IsRationalHomologyManifold n :=
  Geometry.SimplicialComplex.not_isRationalHomologyManifold_unitSegment n

/-- To be an oriented rational homology manifold does not depend on the order of the vertices:
a complex is one exactly when it is a rational homology manifold and has an orientation for
every order of its vertices. -/
theorem isOrientedRationalHomologyManifold_iff_forall_linearOrder {E : Type} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (K : SimplicialComplex ℝ E) (n : ℕ) :
    K.IsOrientedRationalHomologyManifold n ↔ K.IsRationalHomologyManifold n ∧
      ∀ o : LinearOrder K.vertices, Nonempty (@CycleOrientation E _ _ K o n) := by
  refine ⟨fun h => ⟨h.1, fun o => ?_⟩, fun h => ?_⟩
  · obtain ⟨o₀, ho₀⟩ := h.2
    exact (CycleOrientation.nonempty_iff_of_linearOrder K o₀ o n).1 ho₀
  · obtain ⟨o, -⟩ := exists_wellFoundedLT K.vertices
    exact ⟨h.1, o, h.2 o⟩

end Geometry.SimplicialComplex.RationalHomologySanity

/-
Tests for collared bordisms between bordisms and their equivalence.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.TwoSum
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SideSegments
import Canon.Bordism.Witnesses.SqueezedCylinder
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Analysis.SegmentReparam
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.Oriented.TwistSides
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Bordism.TwoChiral
import Canon.Lemmas.Bordism.TwoCollarUnique
import Canon.Lemmas.Bordism.TwoEquiv
import Canon.Lemmas.Bordism.TwoOrientation
import Canon.Lemmas.Bordism.TwoPseudoIsotopy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.DoubledPoint

/-!
# Tests for `Canon.Bordism.TwoBordism`

Bordisms between bordisms: the charts are smoothly compatible; the four collars are open
embeddings; the collars of the source and of the target do not meet, nor do the collars of the two
sides; the four faces lie in the boundary and are closed, the source and the target together a
copy of their disjoint union, and likewise the two sides; there is no boundary exactly when the
source and the target have no points; at each of the four corners the face and the side have the
same corner points, the ends `{0}` of the sides at the source and the ends `{1}` at the target,
and near the corners each collar runs along the neighbouring faces; the orientation conventions of
the collars of the source and of the target cannot be exchanged, and they force those of the two
sides: the collar of the side over `M` reverses orientation and the collar of the side over `N`
preserves it; the collars of the source and of the target are not onto, and a bordism with a
nonempty source is infinite; a space with a doubled point is not a bordism between bordisms.

Equivalence: it is an equivalence relation; an equivalence gives a homeomorphism that commutes
with the inclusions of the four faces; a bordism without points is not equivalent to one with a
point; diffeomorphic bordisms need not be equivalent, as the Heisenberg nilmanifold has no
diffeomorphism that reverses its orientation; between closed bordisms, where there are no sides,
two bordisms are equivalent as soon as an orientation-preserving diffeomorphism respects the
parametrisations of the source and of the target, by the uniqueness of collars, so that the
collars are no part of the class; the cylinder with a squeezed collar is another bordism than the
cylinder and is equivalent to it; without ends, the mapping cylinders of pseudo-isotopic
diffeomorphisms are equivalent, with no condition on the pseudo-isotopy near the faces.

The identifications of the sides: replacing the identifications of the two sides of a bordism
with ends by pseudo-isotopic ones, relative to the ends of the cylinders, gives an equivalent
bordism (Lemma 3.11 of the source); in particular the class does not depend on the
parametrisation of the segments of the sides.  So every bordism is equivalent to the bordism on
the same manifold with the segments of its two sides run through reparametrisations, whose
collars of the sides are others.

Examples: the cylinder over a bordism `S`, from `S` to `S`, with source face `{0} × S`, target
face `{1} × S` and sides `[0, 1] × M` and `[0, 1] × N` inside `[0, 1] × S` through the collars of
`S`; the cylinder over the interval, the unit square, whose boundary is the union of its four
edges; the mapping cylinder of a diffeomorphism between equivalent bordisms, so that the interval
and the interval with a squeezed collar are joined by a bordism; the mapping cylinder of the
identity, equivalent to the cylinder; over two spheres, the mapping cylinder of the exchange of
the two spheres, which is the cylinder except for the collar of its target and is not equivalent
to it; the disjoint union of two bordisms, with the collars of its summands.

A bordism with no inverse: the solid torus `S¹ × D²`, a connected bordism from the surface
without points to the torus, between two surfaces which are not equivalent; no bordism glued to
it, along the torus or along the surface without points, gives a cylinder.
-/

namespace BordismB.TwoBordismSanity

open scoped Manifold ContDiff Topology
open Set

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N} (W : TwoBordism S T)

/-! ### The four collars -/

/-- The four collars are smooth, and not only continuously differentiable. -/
theorem contMDiff_collars :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.sourceCollar ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.targetCollar ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.inCollar ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.outCollar :=
  ⟨W.isLocalDiffeomorph_sourceCollar.contMDiff, W.isLocalDiffeomorph_targetCollar.contMDiff,
    W.isLocalDiffeomorph_inCollar.contMDiff, W.isLocalDiffeomorph_outCollar.contMDiff⟩

/-- Every chart of the atlas of a bordism with corners is a smooth map, not only of class `C¹`: the
charts are smoothly compatible. -/
theorem contMDiffOn_atlas
    {e : OpenPartialHomeomorph W.carrier
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1)))}
    (he : e ∈ atlas (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W.carrier) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e e.source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)

/-- The collar of the source is an open embedding of `[0, ∞) × S`. -/
theorem isOpenEmbedding_sourceCollar : Topology.IsOpenEmbedding W.sourceCollar :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous W.injective_sourceCollar
    W.isLocalDiffeomorph_sourceCollar.isOpenMap

/-- The collar of the target is an open embedding of `[0, ∞) × T`. -/
theorem isOpenEmbedding_targetCollar : Topology.IsOpenEmbedding W.targetCollar :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_targetCollar.contMDiff.continuous W.injective_targetCollar
    W.isLocalDiffeomorph_targetCollar.isOpenMap

/-- The collar of the side over `M` is an open embedding of `[0, ∞) × ([0, 1] × M)`. -/
theorem isOpenEmbedding_inCollar : Topology.IsOpenEmbedding W.inCollar :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous W.injective_inCollar
    W.isLocalDiffeomorph_inCollar.isOpenMap

/-- The collar of the side over `N` is an open embedding of `[0, ∞) × ([0, 1] × N)`. -/
theorem isOpenEmbedding_outCollar : Topology.IsOpenEmbedding W.outCollar :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar
    W.isLocalDiffeomorph_outCollar.isOpenMap

/-- The collars of the source and of the target do not meet. -/
theorem sourceCollar_ne_targetCollar (p : EuclideanHalfSpace 1 × S.carrier)
    (q : EuclideanHalfSpace 1 × T.carrier) : W.sourceCollar p ≠ W.targetCollar q := fun h =>
  Set.disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar (mem_range_self p)
    (h ▸ mem_range_self q)

/-- The collars of the two sides do not meet. -/
theorem inCollar_ne_outCollar (p : EuclideanHalfSpace 1 × (cylinder M).carrier)
    (q : EuclideanHalfSpace 1 × (cylinder N).carrier) : W.inCollar p ≠ W.outCollar q := fun h =>
  Set.disjoint_left.1 W.disjoint_range_inCollar_outCollar (mem_range_self p)
    (h ▸ mem_range_self q)

/-- The source face lies in the boundary. -/
theorem sourceCollar_zero_mem_boundary (p : S.carrier) :
    W.sourceCollar (Manifold.halfLineMk 0, p) ∈
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := by
  rw [W.boundary_eq]
  exact Or.inl (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)

/-- The target face lies in the boundary. -/
theorem targetCollar_zero_mem_boundary (q : T.carrier) :
    W.targetCollar (Manifold.halfLineMk 0, q) ∈
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := by
  rw [W.boundary_eq]
  exact Or.inl (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)

/-- The side over `M` lies in the boundary. -/
theorem inCollar_zero_mem_boundary (q : (cylinder M).carrier) :
    W.inCollar (Manifold.halfLineMk 0, q) ∈
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := by
  rw [W.boundary_eq]
  exact Or.inr (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)

/-- The side over `N` lies in the boundary. -/
theorem outCollar_zero_mem_boundary (q : (cylinder N).carrier) :
    W.outCollar (Manifold.halfLineMk 0, q) ∈
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := by
  rw [W.boundary_eq]
  exact Or.inr (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)

/-- A bordism between bordisms has no boundary exactly when its source and its target have no
points: the bordisms between bordisms without points are manifolds without boundary. -/
theorem boundary_eq_empty_iff :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier = ∅ ↔
      IsEmpty S.carrier ∧ IsEmpty T.carrier := by
  constructor
  · intro h
    exact ⟨⟨fun p => by simpa [h] using sourceCollar_zero_mem_boundary W p⟩,
      ⟨fun q => by simpa [h] using targetCollar_zero_mem_boundary W q⟩⟩
  · rintro ⟨hS, hT⟩
    have hM : IsEmpty M.carrier := ⟨fun x => hS.false (S.inCollar (Manifold.halfLineMk 0, x))⟩
    have hN : IsEmpty N.carrier := ⟨fun y => hS.false (S.outCollar (Manifold.halfLineMk 0, y))⟩
    have hcM : IsEmpty (cylinder M).carrier :=
      ⟨fun q => hM.false (cylinderDiffeomorph M q).2⟩
    have hcN : IsEmpty (cylinder N).carrier :=
      ⟨fun q => hN.false (cylinderDiffeomorph N q).2⟩
    rw [W.boundary_eq]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ((⟨p, -, -⟩ | ⟨p, -, -⟩) | (⟨p, -, -⟩ | ⟨p, -, -⟩))
    · exact hS.false p.2
    · exact hT.false p.2
    · exact hcM.false p.2
    · exact hcN.false p.2

/-! ### Corners -/

/-- The half-line coordinate of the end point of the half line is below every positive bound. -/
theorem halfLineMk_zero_lt {ε : ℝ} (hε : 0 < ε) : (Manifold.halfLineMk 0).1 0 < ε := by
  simpa [Manifold.halfLineMk] using hε

/-- The corner over `M` at the source: the point over `x` of the incoming end of `S`, in the
source face, is the point over `x` of the end `{0} × M` of the side over `M`. -/
theorem sourceCollar_inCollar_zero (x : M.carrier) :
    W.sourceCollar (Manifold.halfLineMk 0, S.inCollar (Manifold.halfLineMk 0, x)) =
      W.inCollar (Manifold.halfLineMk 0, (cylinder M).inCollar (Manifold.halfLineMk 0, x)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
  exact h _ _ x (halfLineMk_zero_lt hε) (halfLineMk_zero_lt hε)

/-- The corner over `N` at the source: the point over `y` of the outgoing end of `S`, in the
source face, is the point over `y` of the end `{0} × N` of the side over `N`. -/
theorem sourceCollar_outCollar_zero (y : N.carrier) :
    W.sourceCollar (Manifold.halfLineMk 0, S.outCollar (Manifold.halfLineMk 0, y)) =
      W.outCollar (Manifold.halfLineMk 0, (cylinder N).inCollar (Manifold.halfLineMk 0, y)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
  exact h _ _ y (halfLineMk_zero_lt hε) (halfLineMk_zero_lt hε)

/-- The corner over `M` at the target: the point over `x` of the incoming end of `T`, in the
target face, is the point over `x` of the end `{1} × M` of the side over `M`. -/
theorem targetCollar_inCollar_zero (x : M.carrier) :
    W.targetCollar (Manifold.halfLineMk 0, T.inCollar (Manifold.halfLineMk 0, x)) =
      W.inCollar (Manifold.halfLineMk 0, (cylinder M).outCollar (Manifold.halfLineMk 0, x)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
  exact h _ _ x (halfLineMk_zero_lt hε) (halfLineMk_zero_lt hε)

/-- The corner over `N` at the target: the point over `y` of the outgoing end of `T`, in the
target face, is the point over `y` of the end `{1} × N` of the side over `N`. -/
theorem targetCollar_outCollar_zero (y : N.carrier) :
    W.targetCollar (Manifold.halfLineMk 0, T.outCollar (Manifold.halfLineMk 0, y)) =
      W.outCollar (Manifold.halfLineMk 0, (cylinder N).outCollar (Manifold.halfLineMk 0, y)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
  exact h _ _ y (halfLineMk_zero_lt hε) (halfLineMk_zero_lt hε)

/-- Near the corner over `M` the source face lies in the collar of the side: the point of the
source face over the point `S.inCollar (t, x)` of `S` is the point of the collar of the side at
half-line coordinate `t` over the point `x` of the end `{0} × M` of the side. -/
theorem exists_sourceCollar_zero_eq_inCollar :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (x : M.carrier), t.1 0 < ε →
      W.sourceCollar (Manifold.halfLineMk 0, S.inCollar (t, x)) =
        W.inCollar (t, (cylinder M).inCollar (Manifold.halfLineMk 0, x)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
  exact ⟨ε, hε, fun t x ht => h _ t x (halfLineMk_zero_lt hε) ht⟩

/-- Near the four corners the collars of the source and of the target run along the sides: their
points over the ends of the source and of the target lie on the sides, at the same half-line
coordinate in the collar of the end of the cylinder. -/
theorem exists_faceCollars_eq_sides :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : EuclideanHalfSpace 1, s.1 0 < ε →
      (∀ x, W.sourceCollar (s, S.inCollar (Manifold.halfLineMk 0, x)) =
        W.inCollar (Manifold.halfLineMk 0, (cylinder M).inCollar (s, x))) ∧
      (∀ y, W.sourceCollar (s, S.outCollar (Manifold.halfLineMk 0, y)) =
        W.outCollar (Manifold.halfLineMk 0, (cylinder N).inCollar (s, y))) ∧
      (∀ x, W.targetCollar (s, T.inCollar (Manifold.halfLineMk 0, x)) =
        W.inCollar (Manifold.halfLineMk 0, (cylinder M).outCollar (s, x))) ∧
      ∀ y, W.targetCollar (s, T.outCollar (Manifold.halfLineMk 0, y)) =
        W.outCollar (Manifold.halfLineMk 0, (cylinder N).outCollar (s, y)) := by
  obtain ⟨a, ha, h1⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨b, hb, h2⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨c, hc, h3⟩ := W.exists_targetCollar_inCollar
  obtain ⟨d, hd, h4⟩ := W.exists_targetCollar_outCollar
  refine ⟨min (min a b) (min c d), by positivity, fun s hs => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hs
  exact ⟨fun x => h1 s _ x hs.1.1 (halfLineMk_zero_lt ha),
    fun y => h2 s _ y hs.1.2 (halfLineMk_zero_lt hb),
    fun x => h3 s _ x hs.2.1 (halfLineMk_zero_lt hc),
    fun y => h4 s _ y hs.2.2 (halfLineMk_zero_lt hd)⟩

/-- Near the four corners the collars of the sides run along the source and the target: their
points over the ends of the cylinders lie on the source and on the target, at the same half-line
coordinate in the collar of the end. -/
theorem exists_sideCollars_eq_faces :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
      (∀ x, W.inCollar (t, (cylinder M).inCollar (Manifold.halfLineMk 0, x)) =
        W.sourceCollar (Manifold.halfLineMk 0, S.inCollar (t, x))) ∧
      (∀ y, W.outCollar (t, (cylinder N).inCollar (Manifold.halfLineMk 0, y)) =
        W.sourceCollar (Manifold.halfLineMk 0, S.outCollar (t, y))) ∧
      (∀ x, W.inCollar (t, (cylinder M).outCollar (Manifold.halfLineMk 0, x)) =
        W.targetCollar (Manifold.halfLineMk 0, T.inCollar (t, x))) ∧
      ∀ y, W.outCollar (t, (cylinder N).outCollar (Manifold.halfLineMk 0, y)) =
        W.targetCollar (Manifold.halfLineMk 0, T.outCollar (t, y)) := by
  obtain ⟨a, ha, h1⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨b, hb, h2⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨c, hc, h3⟩ := W.exists_targetCollar_inCollar
  obtain ⟨d, hd, h4⟩ := W.exists_targetCollar_outCollar
  refine ⟨min (min a b) (min c d), by positivity, fun t ht => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at ht
  exact ⟨fun x => (h1 _ t x (halfLineMk_zero_lt ha) ht.1.1).symm,
    fun y => (h2 _ t y (halfLineMk_zero_lt hb) ht.1.2).symm,
    fun x => (h3 _ t x (halfLineMk_zero_lt hc) ht.2.1).symm,
    fun y => (h4 _ t y (halfLineMk_zero_lt hd) ht.2.2).symm⟩

/-! ### Orientations and compactness -/

/-- The collar of the source does not reverse orientation: the convention cannot be read the
other way. -/
theorem not_reverses_sourceCollar [Nonempty S.carrier] :
    ¬ (halfLine.prod S.orientation).Reverses W.orientation W.sourceCollar := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  exact (W.preserves_sourceCollar (Manifold.halfLineMk 0, p)).not_neg (h _)

/-- The collar of the target does not preserve orientation. -/
theorem not_preserves_targetCollar [Nonempty T.carrier] :
    ¬ (halfLine.prod T.orientation).Preserves W.orientation W.targetCollar := by
  intro h
  obtain ⟨q⟩ := ‹Nonempty T.carrier›
  exact (h (Manifold.halfLineMk 0, q)).not_neg (W.reverses_targetCollar _)

/-- The collar of the side over `M` reverses the product orientation, half-line first.  The
structure asks nothing of the orientations of the two sides: they are forced by the collar of the
source through the corners. -/
theorem reverses_inCollar :
    (halfLine.prod (cylinder M).orientation).Reverses W.orientation W.inCollar :=
  W.reverses_inCollar

/-- The collar of the side over `N` preserves the product orientation, half-line first. -/
theorem preserves_outCollar :
    (halfLine.prod (cylinder N).orientation).Preserves W.orientation W.outCollar :=
  W.preserves_outCollar

/-- The collar of the side over `M` does not preserve orientation. -/
theorem not_preserves_inCollar [Nonempty M.carrier] :
    ¬ (halfLine.prod (cylinder M).orientation).Preserves W.orientation W.inCollar := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  exact (h (Manifold.halfLineMk 0, (cylinder M).inCollar (Manifold.halfLineMk 0, x))).not_neg
    (W.reverses_inCollar _)

/-- The collar of the side over `N` does not reverse orientation. -/
theorem not_reverses_outCollar [Nonempty N.carrier] :
    ¬ (halfLine.prod (cylinder N).orientation).Reverses W.orientation W.outCollar := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty N.carrier›
  exact (W.preserves_outCollar
    (Manifold.halfLineMk 0, (cylinder N).inCollar (Manifold.halfLineMk 0, y))).not_neg (h _)

/-- A space in which a point that is not isolated is doubled, such as a torus with two origins, is
not a bordism between bordisms, compact and locally Euclidean as it may be: the two copies of the
point cannot be separated. -/
theorem not_homeomorph_doubledPoint {X : Type} [TopologicalSpace X] [T1Space X] {P : X}
    (hP : ¬ IsOpen ({P} : Set X)) : ¬ Nonempty (W.carrier ≃ₜ DoubledPoint X P) := fun ⟨e⟩ =>
  DoubledPoint.not_t2Space hP e.t2Space

/-- The half line times a nonempty space is not compact. -/
theorem not_compactSpace_halfLine_prod (X : Type) [TopologicalSpace X] [Nonempty X] :
    ¬ CompactSpace (EuclideanHalfSpace 1 × X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hc : Continuous fun p : EuclideanHalfSpace 1 × X => Manifold.halfLineCoord p.1 :=
    Manifold.continuous_halfLineCoord.comp continuous_fst
  obtain ⟨b, hb⟩ := (isCompact_univ.image hc).bddAbove
  have : Manifold.halfLineCoord (Manifold.halfLineMk (|b| + 1)) ≤ b :=
    hb ⟨(Manifold.halfLineMk (|b| + 1), x), mem_univ _, rfl⟩
  rw [Manifold.halfLineCoord_mk_of_nonneg (by positivity)] at this
  linarith [le_abs_self b]

/-- The collar of the source is a proper part of the bordism: it is not onto, because the
bordism is compact. -/
theorem not_surjective_sourceCollar [Nonempty S.carrier] :
    ¬ Function.Surjective W.sourceCollar := by
  intro h
  have e : EuclideanHalfSpace 1 × S.carrier ≃ₜ W.carrier :=
    (isOpenEmbedding_sourceCollar W).isEmbedding.toHomeomorphOfSurjective h
  exact not_compactSpace_halfLine_prod S.carrier e.symm.compactSpace

/-- The collar of the target is not onto. -/
theorem not_surjective_targetCollar [Nonempty T.carrier] :
    ¬ Function.Surjective W.targetCollar := by
  intro h
  have e : EuclideanHalfSpace 1 × T.carrier ≃ₜ W.carrier :=
    (isOpenEmbedding_targetCollar W).isEmbedding.toHomeomorphOfSurjective h
  exact not_compactSpace_halfLine_prod T.carrier e.symm.compactSpace

/-- A bordism with a nonempty source is infinite: it has positive dimension. -/
theorem infinite_carrier [Nonempty S.carrier] : Infinite W.carrier := by
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  refine Infinite.of_injective (fun n : ℕ => W.sourceCollar (Manifold.halfLineMk n, p)) ?_
  intro a b h
  have h1 := congrArg (fun q => Manifold.halfLineCoord q.1) (W.injective_sourceCollar h)
  simp only [Manifold.halfLineCoord_mk_of_nonneg (Nat.cast_nonneg _)] at h1
  exact_mod_cast h1

/-- The inclusion of the source face is a closed embedding of `S`. -/
theorem isClosedEmbedding_sourceCollar_zero :
    Topology.IsClosedEmbedding fun p : S.carrier => W.sourceCollar (Manifold.halfLineMk 0, p) :=
  ((isOpenEmbedding_sourceCollar W).continuous.comp
    (Continuous.prodMk_right _)).isClosedEmbedding
      fun _ _ h => (Prod.mk.inj (W.injective_sourceCollar h)).2

/-- The inclusion of the target face is a closed embedding of `T`. -/
theorem isClosedEmbedding_targetCollar_zero :
    Topology.IsClosedEmbedding fun q : T.carrier => W.targetCollar (Manifold.halfLineMk 0, q) :=
  ((isOpenEmbedding_targetCollar W).continuous.comp
    (Continuous.prodMk_right _)).isClosedEmbedding
      fun _ _ h => (Prod.mk.inj (W.injective_targetCollar h)).2

/-- The inclusion of the side over `M` is a closed embedding of `[0, 1] × M`. -/
theorem isClosedEmbedding_inCollar_zero :
    Topology.IsClosedEmbedding
      fun a : (cylinder M).carrier => W.inCollar (Manifold.halfLineMk 0, a) :=
  ((isOpenEmbedding_inCollar W).continuous.comp
    (Continuous.prodMk_right _)).isClosedEmbedding
      fun _ _ h => (Prod.mk.inj (W.injective_inCollar h)).2

/-- The inclusion of the side over `N` is a closed embedding of `[0, 1] × N`. -/
theorem isClosedEmbedding_outCollar_zero :
    Topology.IsClosedEmbedding
      fun b : (cylinder N).carrier => W.outCollar (Manifold.halfLineMk 0, b) :=
  ((isOpenEmbedding_outCollar W).continuous.comp
    (Continuous.prodMk_right _)).isClosedEmbedding
      fun _ _ h => (Prod.mk.inj (W.injective_outCollar h)).2

/-- The faces of the first kind split as the source and the target: the two inclusions together
are a closed embedding of the disjoint union of `S` and `T`. -/
theorem isClosedEmbedding_sourceCollar_targetCollar_zero :
    Topology.IsClosedEmbedding
      (Sum.elim (fun p : S.carrier => W.sourceCollar (Manifold.halfLineMk 0, p))
        (fun q : T.carrier => W.targetCollar (Manifold.halfLineMk 0, q))) := by
  refine (continuous_sum_dom.2 ⟨?_, ?_⟩).isClosedEmbedding ?_
  · exact W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp (Continuous.prodMk_right _)
  · exact W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp (Continuous.prodMk_right _)
  · rintro (p | q) (p' | q') h
    · exact congrArg Sum.inl (Prod.mk.inj (W.injective_sourceCollar h)).2
    · exact absurd (Set.mem_range_self _) (Set.disjoint_left.1
        W.disjoint_range_sourceCollar_targetCollar ⟨_, h⟩)
    · exact absurd (Set.mem_range_self _) (Set.disjoint_left.1
        W.disjoint_range_sourceCollar_targetCollar ⟨_, h.symm⟩)
    · exact congrArg Sum.inr (Prod.mk.inj (W.injective_targetCollar h)).2

/-- The faces of the second kind split as the two sides: the two inclusions together are a
closed embedding of the disjoint union of `[0, 1] × M` and `[0, 1] × N`. -/
theorem isClosedEmbedding_inCollar_outCollar_zero :
    Topology.IsClosedEmbedding
      (Sum.elim (fun a : (cylinder M).carrier => W.inCollar (Manifold.halfLineMk 0, a))
        (fun b : (cylinder N).carrier => W.outCollar (Manifold.halfLineMk 0, b))) := by
  refine (continuous_sum_dom.2 ⟨?_, ?_⟩).isClosedEmbedding ?_
  · exact W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp (Continuous.prodMk_right _)
  · exact W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp (Continuous.prodMk_right _)
  · rintro (p | q) (p' | q') h
    · exact congrArg Sum.inl (Prod.mk.inj (W.injective_inCollar h)).2
    · exact absurd (Set.mem_range_self _) (Set.disjoint_left.1
        W.disjoint_range_inCollar_outCollar ⟨_, h⟩)
    · exact absurd (Set.mem_range_self _) (Set.disjoint_left.1
        W.disjoint_range_inCollar_outCollar ⟨_, h.symm⟩)
    · exact congrArg Sum.inr (Prod.mk.inj (W.injective_outCollar h)).2

/-! ### Equivalence -/

variable {W} {W' : TwoBordism S T}

/-- Equivalence of bordisms between bordisms is an equivalence relation. -/
theorem equivalence_equiv :
    Equivalence (TwoBordism.Equiv : TwoBordism S T → TwoBordism S T → Prop) :=
  TwoBordism.equiv_equivalence S T

/-- Equivalent bordisms have homeomorphic underlying spaces, by a homeomorphism that commutes
with the inclusions of the four faces. -/
theorem exists_homeomorph_of_equiv (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₜ W'.carrier,
      (∀ p, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
        W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
      (∀ q, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
        W'.targetCollar (Manifold.halfLineMk 0, q)) ∧
      (∀ a, ψ (W.inCollar (Manifold.halfLineMk 0, a)) =
        W'.inCollar (Manifold.halfLineMk 0, a)) ∧
      ∀ b, ψ (W.outCollar (Manifold.halfLineMk 0, b)) =
        W'.outCollar (Manifold.halfLineMk 0, b) := by
  obtain ⟨ψ, -, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ.toHomeomorph, fun p => hs _ (halfLineMk_zero_lt hε),
    fun q => ht _ (halfLineMk_zero_lt hε), fun a => hi _ (halfLineMk_zero_lt hε),
    fun b => ho _ (halfLineMk_zero_lt hε)⟩

/-- A bordism without points is not equivalent to a bordism with a point. -/
theorem not_equiv_of_isEmpty_of_nonempty [IsEmpty W.carrier] [Nonempty W'.carrier] :
    ¬ W.Equiv W' := by
  rintro ⟨ψ, -⟩
  obtain ⟨x⟩ := ‹Nonempty W'.carrier›
  exact isEmptyElim (ψ.symm x)

/-- The collars are no part of the class when the ends are closed.  For bordisms `S` and `T`
between manifolds without points, two bordisms from `S` to `T` are equivalent exactly when some
orientation-preserving diffeomorphism between them is compatible with the parametrisations of
the source and of the target alone, whatever the collars: this is the uniqueness of collars. -/
theorem equiv_iff_exists_boundary [IsEmpty M.carrier] [IsEmpty N.carrier] :
    W.Equiv W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧
        (∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
          W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
        ∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
          W'.targetCollar (Manifold.halfLineMk 0, q) :=
  TwoBordism.equiv_iff_exists_boundary

/-- Other collars, the same class: the cylinder with a squeezed collar of its source is not the
cylinder, as soon as `S` has a point, and it is equivalent to the cylinder. -/
theorem cylinder_equiv_squeezedCylinder (S : BordismB M N) [Nonempty S.carrier] :
    TwoBordism.squeezedCylinder S ≠ TwoBordism.cylinder S ∧
      (TwoBordism.cylinder S).Equiv (TwoBordism.squeezedCylinder S) :=
  ⟨TwoBordism.squeezedCylinder_ne_cylinder S, TwoBordism.cylinder_equiv_squeezedCylinder S⟩

/-! ### Examples -/

/-- Every bordism has a bordism to itself, the cylinder over it. -/
theorem nonempty_twoBordism_self (S : BordismB M N) : Nonempty (TwoBordism S S) :=
  ⟨TwoBordism.cylinder S⟩

/-- Equivalent bordisms are joined by a bordism: the mapping cylinder of a diffeomorphism of the
equivalence. -/
theorem nonempty_twoBordism_of_equiv (h : S.Equiv T) : Nonempty (TwoBordism S T) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact ⟨TwoBordism.mappingCylinder ψ hψ hin hout⟩

/-- The interval and the interval with a squeezed collar, two bordisms between the same points,
are joined by a bordism. -/
theorem nonempty_twoBordism_interval_squeezedInterval :
    Nonempty (TwoBordism interval squeezedInterval) :=
  nonempty_twoBordism_of_equiv interval_equiv_squeezedInterval

/-- The source face of the cylinder over `S` is `{0} × S`. -/
theorem cylinder_sourceCollar_zero (S : BordismB M N) (p : S.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.cylinder S).sourceCollar (Manifold.halfLineMk 0, p)) = (⊥, p) :=
  Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The target face of the cylinder over `S` is `{1} × S`. -/
theorem cylinder_targetCollar_zero (S : BordismB M N) (p : S.carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.cylinder S).targetCollar (Manifold.halfLineMk 0, p)) = (⊤, p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The collar of the source of the cylinder moves away from `{0} × S` and never reaches the
middle: at half-line coordinate `t` it is at `t / (1 + 2 t) < 1 / 2`. -/
theorem cylinder_sourceCollar_fst_lt (S : BordismB M N) (p : EuclideanHalfSpace 1 × S.carrier) :
    ((show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).sourceCollar p).1 : ℝ) <
      1 / 2 :=
  cylinderInCollar_fst_lt p

/-- The collar of the target of the cylinder stays in the other half. -/
theorem cylinder_targetCollar_fst_gt (S : BordismB M N) (p : EuclideanHalfSpace 1 × S.carrier) :
    1 / 2 <
      ((show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).targetCollar p).1 : ℝ) :=
  cylinderOutCollar_fst_gt p

/-- The side over `M` of the cylinder over `S` is `[0, 1] × M`, inside `[0, 1] × S` through the
collar of `M` in `S`: the point `(t, (u, x))` goes to `(u, S.inCollar (t, x))`. -/
theorem cylinder_inCollar (S : BordismB M N) (t : EuclideanHalfSpace 1)
    (q : (cylinder M).carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).inCollar (t, q)) =
      ((cylinderDiffeomorph M q).1, S.inCollar (t, (cylinderDiffeomorph M q).2)) :=
  rfl

/-- The side over `N` of the cylinder over `S`: the point `(t, (u, y))` goes to
`(u, S.outCollar (t, y))`. -/
theorem cylinder_outCollar (S : BordismB M N) (t : EuclideanHalfSpace 1)
    (q : (cylinder N).carrier) :
    (show Set.Icc (0 : ℝ) 1 × S.carrier from (TwoBordism.cylinder S).outCollar (t, q)) =
      ((cylinderDiffeomorph N q).1, S.outCollar (t, (cylinderDiffeomorph N q).2)) :=
  rfl

/-- The cylinder over the interval is the unit square: a point `(u, v)` lies on its boundary
exactly when one of its coordinates is `0` or `1`. -/
theorem mem_boundary_cylinder_interval_iff (q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (show (TwoBordism.cylinder interval).carrier from q) ∈
        ((𝓡∂ 1).prod (𝓡∂ (0 + 1))).boundary (TwoBordism.cylinder interval).carrier ↔
      ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1) := by
  have h : ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) =
      Set.univ ×ˢ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ∪
        ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Set.univ := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    rfl
  show q ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ↔ _
  rw [h]
  constructor
  · rintro (⟨-, h2 | h2⟩ | ⟨h1 | h1, -⟩)
    · exact Or.inr (Or.inl (congrArg Subtype.val h2))
    · exact Or.inr (Or.inr (congrArg Subtype.val h2))
    · exact Or.inl (Or.inl (congrArg Subtype.val h1))
    · exact Or.inl (Or.inr (congrArg Subtype.val h1))
  · rintro ((h1 | h1) | (h2 | h2))
    · exact Or.inr ⟨Or.inl (Subtype.ext h1), mem_univ _⟩
    · exact Or.inr ⟨Or.inr (Subtype.ext h1), mem_univ _⟩
    · exact Or.inl ⟨mem_univ _, Or.inl (Subtype.ext h2)⟩
    · exact Or.inl ⟨mem_univ _, Or.inr (Subtype.ext h2)⟩

/-- The mapping cylinder of the identity is equivalent to the cylinder, by the identity. -/
theorem cylinder_equiv_mappingCylinder_refl (S : BordismB M N) :
    (TwoBordism.cylinder S).Equiv
      (TwoBordism.mappingCylinder (S := S) (T := S) (Diffeomorph.refl _ _ _)
        (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
        ⟨1, one_pos, fun _ _ => rfl⟩) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Non-example with non-empty ends: on the cylinder over the annulus `[0, 1] × S¹` a Dehn twist of
the target gives two bordisms which an orientation-preserving diffeomorphism carries into one
another respecting the collars of source and target, and which are not equivalent. -/
theorem exists_not_equiv_of_sides :
    ∃ (M : ClosedOrientedManifold 1) (_ : Nonempty M.carrier) (S : BordismB M M)
      (W W' : TwoBordism S S),
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧ ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
      ¬ W.Equiv W' :=
  _root_.BordismB.exists_endsDiffeomorph_not_equiv

/-- Equivalence asks for more than a diffeomorphism of oriented manifolds which respects the
collars of the source: over two spheres, the cylinder and the mapping cylinder of the exchange of
the two spheres are the same oriented manifold with the same collar of the source, and they are
not equivalent. -/
theorem not_equiv_cylinder_swapCylinder (k : ℕ) :
    ¬ (TwoBordism.cylinder ((sphere k).sum (sphere k))).Equiv
      (TwoBordism.swapCylinder (sphere k)) :=
  TwoBordism.not_equiv_cylinder_swapCylinder (sphere k)

/-- The mapping cylinder of the exchange of two spheres has the collar of the source and the
collars of the sides of the cylinder, and the collar of its target is that of the cylinder with
the two spheres exchanged. -/
theorem swapCylinder_collars (k : ℕ) :
    (TwoBordism.swapCylinder (sphere k)).sourceCollar =
        (TwoBordism.cylinder ((sphere k).sum (sphere k))).sourceCollar ∧
      (TwoBordism.swapCylinder (sphere k)).inCollar =
        (TwoBordism.cylinder ((sphere k).sum (sphere k))).inCollar ∧
      (TwoBordism.swapCylinder (sphere k)).outCollar =
        (TwoBordism.cylinder ((sphere k).sum (sphere k))).outCollar ∧
      (∀ t x, (TwoBordism.swapCylinder (sphere k)).targetCollar (t, Sum.inl x) =
        (TwoBordism.cylinder ((sphere k).sum (sphere k))).targetCollar (t, Sum.inr x)) ∧
      ∀ t x, (TwoBordism.swapCylinder (sphere k)).targetCollar (t, Sum.inr x) =
        (TwoBordism.cylinder ((sphere k).sum (sphere k))).targetCollar (t, Sum.inl x) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The disjoint union of two bordisms between bordisms has the collars of its summands. -/
theorem sum_collars {M' N' : ClosedOrientedManifold m} {S' T' : BordismB M' N'}
    (V : TwoBordism S T) (V' : TwoBordism S' T') :
    (∀ t p, (V.sum V').sourceCollar (t, Sum.inl p) = Sum.inl (V.sourceCollar (t, p))) ∧
    (∀ t p, (V.sum V').sourceCollar (t, Sum.inr p) = Sum.inr (V'.sourceCollar (t, p))) ∧
    (∀ t q, (V.sum V').targetCollar (t, Sum.inl q) = Sum.inl (V.targetCollar (t, q))) ∧
    ∀ t q, (V.sum V').targetCollar (t, Sum.inr q) = Sum.inr (V'.targetCollar (t, q)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Pseudo-isotopy -/

/-- Pseudo-isotopic diffeomorphisms give the same class, without ends: if a diffeomorphism `Φ`
of `[0, 1] × S` which preserves the orientation of the cylinder is the identity on `{0} × S` and
is `φ` on `{1} × S`, then the mapping cylinders of `ψ` and of `ψ ∘ φ⁻¹` are equivalent.  Nothing
is asked of `Φ` near the two faces. -/
theorem mappingCylinder_equiv_of_pseudoIsotopy [IsEmpty M.carrier] [IsEmpty N.carrier]
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hψ' : S.orientation.Preserves T.orientation (φ.symm.trans ψ))
    (Φ : (Icc (0 : ℝ) 1 × S.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (Icc (0 : ℝ) 1 × S.carrier))
    (hΦ : (TwoBordism.cylinder S).orientation.Preserves (TwoBordism.cylinder S).orientation Φ)
    (h₀ : ∀ p, Φ (⊥, p) = (⊥, p)) (h₁ : ∀ p, Φ (⊤, p) = (⊤, φ p)) :
    (TwoBordism.mappingCylinder ψ hψ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩).Equiv
      (TwoBordism.mappingCylinder (φ.symm.trans ψ) hψ' ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
        ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩) := by
  refine TwoBordism.equiv_of_boundary Φ hΦ (fun p => ?_) (fun q => ?_)
  · exact (congrArg Φ (cylinder_sourceCollar_zero S p)).trans
      ((h₀ p).trans (cylinder_sourceCollar_zero S p).symm)
  · exact (congrArg Φ (cylinder_targetCollar_zero S (ψ.symm q))).trans
      ((h₁ _).trans (cylinder_targetCollar_zero S (φ (ψ.symm q))).symm)

/-! ### The identifications of the sides

A bordism with ends has two sides, identified with the cylinders over the two ends.  Replacing
these identifications by pseudo-isotopic ones does not change the class: a pseudo-isotopy is
undone inside the collar of the side, by a diffeomorphism which moves nothing near the source
and the target and preserves orientation. -/

/-- The map `φ` of the cylinder over `A` is pseudo-isotopic to the identity, relative to the
ends of the cylinder: there is a diffeomorphism `F` of `[0, ∞) × ([0, 1] × A)` which, for some
`ε > 0` and some `R`, is `(t, c) ↦ (t, φ c)` where `t < ε`, is the identity where `R ≤ t`, and
fixes the points `(t, c)` with `c` in the collar of either end of the cylinder, at a half-line
coordinate below `ε`. -/
def IsPseudoIsotopicToIdRelEnds (A : ClosedOrientedManifold m)
    (φ : (cylinder A).carrier → (cylinder A).carrier) : Prop :=
  ∃ (F : (EuclideanHalfSpace 1 × (cylinder A).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (cylinder A).carrier)) (ε R : ℝ),
    0 < ε ∧
    (∀ q : EuclideanHalfSpace 1 × (cylinder A).carrier, q.1.1 0 < ε → F q = (q.1, φ q.2)) ∧
    (∀ q : EuclideanHalfSpace 1 × (cylinder A).carrier, R ≤ q.1.1 0 → F q = q) ∧
    (∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × A.carrier), p.1.1 0 < ε →
      F (t, (cylinder A).inCollar p) = (t, (cylinder A).inCollar p)) ∧
    ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × A.carrier), p.1.1 0 < ε →
      F (t, (cylinder A).outCollar p) = (t, (cylinder A).outCollar p)

/-- The map `ψ : W → W'` respects the collars of the source and of the target near the boundary,
and carries the collars of the two sides of `W` to the collars of the sides of `W'` run through
the maps `φ` and `χ` of the cylinders over the two ends: `W'` is `W` with the identifications of
its sides changed by `φ` and `χ`. -/
def SidesChangedBy (W W' : TwoBordism S T) (ψ : W.carrier → W'.carrier)
    (φ : (cylinder M).carrier → (cylinder M).carrier)
    (χ : (cylinder N).carrier → (cylinder N).carrier) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
    (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ (W.targetCollar p) = W'.targetCollar p) ∧
    (∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar (p.1, φ p.2)) ∧
    ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar (p.1, χ p.2)

/-- The map `ℓ` of the segment `[0, 1]` is a reparametrisation of the segment relative to its
ends: it is given by a smooth function with positive derivative which is the identity near both
ends. -/
def IsSegmentReparametrisation (ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) : Prop :=
  ∃ (L : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ L ∧ (∀ u, 0 < deriv L u) ∧
    (∀ u, u ≤ δ → L u = u) ∧ (∀ u, 1 - δ ≤ u → L u = u) ∧ ∀ u, (ℓ u : ℝ) = L u

/-- Two bordisms are equivalent exactly when some orientation-preserving diffeomorphism between
them respects the collars of the source and of the target and leaves the identifications of the
two sides unchanged. -/
theorem equiv_iff_exists_sidesChangedBy_id :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ SidesChangedBy W W' ψ id id :=
  Iff.rfl

/-- Pseudo-isotopic identifications of the sides give the same class (Lemma 3.11 of the source,
with ends): if an orientation-preserving diffeomorphism `ψ : W → W'` respects the collars of
the source and of the target and changes the identifications of the two sides by maps `φ` and
`χ` which are pseudo-isotopic to the identity relative to the ends of the cylinders, then `W`
and `W'` are equivalent. -/
theorem equiv_of_pseudoIsotopy_sides
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    {φ : (cylinder M).carrier → (cylinder M).carrier}
    {χ : (cylinder N).carrier → (cylinder N).carrier} (hφ : IsPseudoIsotopicToIdRelEnds M φ)
    (hχ : IsPseudoIsotopicToIdRelEnds N χ) (h : SidesChangedBy W W' ψ φ χ) : W.Equiv W' := by
  obtain ⟨F, ε₁, R₁, hε₁, hF₀, hFR, hFin, hFout⟩ := hφ
  obtain ⟨G, ε₂, R₂, hε₂, hG₀, hGR, hGin, hGout⟩ := hχ
  obtain ⟨ε, hε, hs, ht, hi, ho⟩ := h
  have h₁ : min ε (min ε₁ ε₂) ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : min ε (min ε₁ ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  exact TwoBordism.equiv_of_pseudoIsotopy ψ hψ F G φ χ (R := max R₁ R₂)
    (lt_min hε (lt_min hε₁ hε₂))
    (fun q hq => hF₀ q (lt_of_lt_of_le hq h₁)) (fun q hq => hFR q ((le_max_left _ _).trans hq))
    (fun t p hp => hFin t p (lt_of_lt_of_le hp h₁))
    (fun t p hp => hFout t p (lt_of_lt_of_le hp h₁))
    (fun q hq => hG₀ q (lt_of_lt_of_le hq h₂)) (fun q hq => hGR q ((le_max_right _ _).trans hq))
    (fun t p hp => hGin t p (lt_of_lt_of_le hp h₂))
    (fun t p hp => hGout t p (lt_of_lt_of_le hp h₂))
    (fun p hp => hs p (lt_of_lt_of_le hp (min_le_left _ _)))
    (fun p hp => ht p (lt_of_lt_of_le hp (min_le_left _ _)))
    (fun p hp => hi p (lt_of_lt_of_le hp (min_le_left _ _)))
    (fun p hp => ho p (lt_of_lt_of_le hp (min_le_left _ _)))

/-- A reparametrisation of the segment of a cylinder is pseudo-isotopic to the identity relative
to the ends: for a reparametrisation `ℓ` of the segment, the map `(u, x) ↦ (ℓ u, x)` of the
cylinder over `A` is, by the straight path from `ℓ` to the identity. -/
theorem isPseudoIsotopicToIdRelEnds_cylinderMap (A : ClosedOrientedManifold m)
    {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : IsSegmentReparametrisation ℓ) :
    IsPseudoIsotopicToIdRelEnds A fun c =>
      (cylinderDiffeomorph A).symm
        (ℓ (cylinderDiffeomorph A c).1, (cylinderDiffeomorph A c).2) := by
  obtain ⟨L, δ, hδ, hL, hL', h0, h1, hℓ⟩ := hℓ
  obtain ⟨F, ε, hε, h⟩ :=
    Unoriented.BordismB.exists_pseudoIsotopy_cylinderMap A.forget hL hL' hδ h0 h1 hℓ
  exact ⟨F, ε, 2, hε, h⟩

/-- There are reparametrisations of the segment other than the identity. -/
theorem exists_isSegmentReparametrisation_ne_id :
    ∃ ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, IsSegmentReparametrisation ℓ ∧ ℓ ≠ id := by
  obtain ⟨L, ℓ, hL, hL', h0, h1, hℓ, hne⟩ := Real.exists_segment_reparam_ne_id
  exact ⟨ℓ, ⟨L, 1 / 4, by norm_num, hL, hL', h0, h1, hℓ⟩, hne⟩

/-- The class of a bordism does not depend on the parametrisation of the segments of its sides:
if an orientation-preserving diffeomorphism `ψ : W → W'` respects the collars of the source and
of the target and carries the collar of each side of `W` at `(u, x)` to the collar of the side
of `W'` at `(ℓ u, x)`, respectively `(κ u, x)`, for reparametrisations `ℓ` and `κ` of the
segment, then `W` and `W'` are equivalent. -/
theorem equiv_of_segment_reparametrisation
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : IsSegmentReparametrisation ℓ)
    (hκ : IsSegmentReparametrisation κ)
    (h : SidesChangedBy W W' ψ
      (fun c =>
        (cylinderDiffeomorph M).symm (ℓ (cylinderDiffeomorph M c).1, (cylinderDiffeomorph M c).2))
      fun c =>
        (cylinderDiffeomorph N).symm (κ (cylinderDiffeomorph N c).1, (cylinderDiffeomorph N c).2)) :
    W.Equiv W' :=
  equiv_of_pseudoIsotopy_sides ψ hψ (isPseudoIsotopicToIdRelEnds_cylinderMap M hℓ)
    (isPseudoIsotopicToIdRelEnds_cylinderMap N hκ) h

/-- The bordism `W` with the segments of its sides run through reparametrisations `ℓ` and `κ` has
the orientation and the collars of the source and of the target of `W`, and the collars of its
sides at `(u, x)` and `(u, y)` are those of `W` at `(ℓ u, x)` and at `(κ u, y)`. -/
theorem reparamSides_collars {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : IsSegmentReparametrisation ℓ) (hκ : IsSegmentReparametrisation κ) :
    (W.reparamSides hℓ hκ).orientation = W.orientation ∧
      (W.reparamSides hℓ hκ).sourceCollar = W.sourceCollar ∧
      (W.reparamSides hℓ hκ).targetCollar = W.targetCollar ∧
      (∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier),
        (W.reparamSides hℓ hκ).inCollar (t, (cylinderDiffeomorph M).symm (u, x)) =
          W.inCollar (t, (cylinderDiffeomorph M).symm (ℓ u, x))) ∧
      ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (y : N.carrier),
        (W.reparamSides hℓ hκ).outCollar (t, (cylinderDiffeomorph N).symm (u, y)) =
          W.outCollar (t, (cylinderDiffeomorph N).symm (κ u, y)) := by
  refine ⟨rfl, rfl, rfl, fun t u x => ?_, fun t u y => ?_⟩
  · exact congrArg (fun c => W.inCollar (t, (cylinderDiffeomorph M).symm (ℓ c.1, c.2)))
      ((cylinderDiffeomorph M).apply_symm_apply (u, x))
  · exact congrArg (fun c => W.outCollar (t, (cylinderDiffeomorph N).symm (κ c.1, c.2)))
      ((cylinderDiffeomorph N).apply_symm_apply (u, y))

/-- The bordism with reparametrised sides is on the same oriented manifold as `W`, but the
identifications of its sides are others: the two collars of the side over `M` differ at every
point `(u, x)` of the cylinder whose segment coordinate is moved by `ℓ`. -/
theorem reparamSides_inCollar_ne {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : IsSegmentReparametrisation ℓ) (hκ : IsSegmentReparametrisation κ)
    (t : EuclideanHalfSpace 1) {u : Icc (0 : ℝ) 1} (hu : ℓ u ≠ u) (x : M.carrier) :
    (W.reparamSides hℓ hκ).inCollar (t, (cylinderDiffeomorph M).symm (u, x)) ≠
      W.inCollar (t, (cylinderDiffeomorph M).symm (u, x)) := by
  intro h
  have h' := ((reparamSides_collars hℓ hκ).2.2.2.1 t u x).symm.trans h
  exact hu (Prod.mk.inj ((cylinderDiffeomorph M).symm.injective
    (Prod.mk.inj (W.injective_inCollar h')).2)).1

/-- A pair of equivalent oriented bordisms with ends which differ: `W` and `W` with the segments
of its sides run through any two reparametrisations.  The identity does not respect the collars
of the sides, and the diffeomorphism of the equivalence undoes the reparametrisations inside
these collars. -/
theorem reparamSides_equiv {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : IsSegmentReparametrisation ℓ) (hκ : IsSegmentReparametrisation κ) :
    (W.reparamSides hℓ hκ).Equiv W :=
  equiv_of_segment_reparametrisation (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) hℓ hκ
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every oriented bordism whose end `M` has a point is equivalent to a bordism on the same
oriented manifold with another collar of the side over `M`: for some reparametrisation `ℓ` of
the segment, other than the identity, the bordism with the segments of its sides run through `ℓ`
is equivalent to `W`, and the two collars of the side over `M` differ at some point. -/
theorem exists_reparamSides_equiv_inCollar_ne [Nonempty M.carrier] :
    ∃ (ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (hℓ : IsSegmentReparametrisation ℓ),
      (W.reparamSides hℓ hℓ).Equiv W ∧
        ∃ p, (W.reparamSides hℓ hℓ).inCollar p ≠ W.inCollar p := by
  obtain ⟨ℓ, hℓ, hne⟩ := exists_isSegmentReparametrisation_ne_id
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ u := by
    by_contra h
    exact hne (funext fun u => not_not.1 (not_exists.1 h u))
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  exact ⟨ℓ, hℓ, reparamSides_equiv hℓ hℓ, _,
    reparamSides_inCollar_ne hℓ hℓ (Manifold.halfLineMk 0) hu x⟩

/-- Equivalence sees the orientation: there are two bordisms from the surface without points to
itself, the Heisenberg nilmanifold with its two orientations, which are diffeomorphic and not
equivalent, although there are no collars to respect. -/
theorem exists_diffeomorph_not_equiv :
    ∃ W W' : TwoBordism
        (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
        (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)),
      Nonempty (W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier) ∧
        ¬ W.Equiv W' :=
  TwoBordism.exists_diffeomorph_not_equiv

/-- A bordism with no inverse, between two bordisms which are not equivalent: the solid torus
`S¹ × D²` is a connected bordism from the surface without points to the torus, and these two
surfaces are not equivalent.  Whatever bordism `V` from the torus back to the surface without
points is glued to the solid torus along the torus, the result is not equivalent to the cylinder
over the surface without points; glued to it along the surface without points, the result is not
equivalent to the cylinder over the torus. -/
theorem solidTorus_not_invertible :
    ConnectedSpace SolidTorus.solidTorus.carrier ∧
      ¬ (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)).Equiv
        SolidTorus.torus ∧
      ∀ V : TwoBordism SolidTorus.torus
          (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)),
        (∀ (X : TwoBordism
              (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
              (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)))
          (j₁ : SolidTorus.solidTorus.carrier → X.carrier) (j₂ : V.carrier → X.carrier),
          TwoBordism.IsVerticalGluing SolidTorus.solidTorus V X j₁ j₂ →
            ¬ X.Equiv (TwoBordism.cylinder
              (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)))) ∧
        ∀ (X : TwoBordism SolidTorus.torus SolidTorus.torus)
          (j₁ : V.carrier → X.carrier) (j₂ : SolidTorus.solidTorus.carrier → X.carrier),
          TwoBordism.IsVerticalGluing V SolidTorus.solidTorus X j₁ j₂ →
            ¬ X.Equiv (TwoBordism.cylinder SolidTorus.torus) := by
  have hT : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  refine ⟨inferInstance, _root_.BordismB.not_equiv_of_isEmpty_of_nonempty _ _,
    fun V => ⟨fun X j₁ j₂ _ h => ?_, fun X j₁ j₂ hg h => ?_⟩⟩
  · obtain ⟨ψ, -⟩ := h
    obtain ⟨x⟩ := (inferInstance : Nonempty SolidTorus.solidTorus.carrier)
    exact (isEmptyElim (ψ (j₁ x)).2 : False)
  · obtain ⟨ψ, -⟩ := h
    obtain ⟨⟨hc₁, hc₂⟩, -, ⟨hcov, hseam⟩, -⟩ := hg.1
    obtain ⟨x⟩ := (inferInstance : Nonempty SolidTorus.solidTorus.carrier)
    obtain ⟨y⟩ := hT.toNonempty
    have hX : ConnectedSpace X.carrier := by
      have : ConnectedSpace (TwoBordism.cylinder SolidTorus.torus).carrier :=
        inferInstanceAs (ConnectedSpace (Icc (0 : ℝ) 1 × SolidTorus.torus.carrier))
      exact ψ.symm.toHomeomorph.surjective.connectedSpace ψ.symm.continuous
    have hd : Disjoint (range j₁) (range j₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      obtain ⟨z, -⟩ := (hseam a b).1 hb.symm
      exact isEmptyElim z
    have h1 : IsClosed (range j₁) := (isCompact_range hc₁).isClosed
    have h2 : IsClosed (range j₂) := (isCompact_range hc₂).isClosed
    have hpre := isPreconnected_univ (α := X.carrier)
    rw [isPreconnected_closed_iff] at hpre
    obtain ⟨w, -, hw1, hw2⟩ := hpre _ _ h1 h2 hcov.ge
      ⟨_, mem_univ _, V.sourceCollar (Manifold.halfLineMk 0, y), rfl⟩
      ⟨_, mem_univ _, x, rfl⟩
    exact Set.disjoint_left.1 hd hw1 hw2

end BordismB.TwoBordismSanity

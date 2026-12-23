/-
Tests for collared bordisms between unoriented bordisms and their equivalence.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.TwoSum
import Canon.Bordism.Unoriented.Witnesses.Circle
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.NonOrientable
import Canon.Bordism.Unoriented.Witnesses.SideSegments
import Canon.Bordism.Unoriented.Witnesses.SourceSpeed
import Canon.Bordism.Unoriented.Witnesses.SwapCylinder
import Canon.Lemmas.Analysis.SegmentReparam
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.Bordism.SignatureBall
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoCollarUnique
import Canon.Lemmas.Bordism.Unoriented.TwoCornerCollarUnique
import Canon.Lemmas.Bordism.Unoriented.TwoEquiv
import Canon.Lemmas.Bordism.Unoriented.TwoGluingUnique
import Canon.Lemmas.Bordism.Unoriented.TwoHGlue
import Canon.Lemmas.Bordism.Unoriented.TwoVGlue
import Canon.Lemmas.Bordism.Unoriented.TwistSides
import Canon.Lemmas.Bordism.Unoriented.TwoPseudoIsotopy
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Topology.DoubledPoint
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Tests for `Canon.Bordism.Unoriented.TwoBordism`

Bordisms between bordisms: the changes of charts are smooth, and the manifold has a smooth embedding
in a Euclidean space; the four collars are open embeddings; the collars of the source and of the
target do not meet, nor do the collars of the two sides; the four faces lie in the boundary and are
closed, the source and the target together a copy of their disjoint union, and likewise the two
sides; there is no boundary exactly when the source and the target have no points; at each of the
four corners the face and the side have the same corner points, the ends `{0}` of the sides at the
source and the ends `{1}` at the target; the collars of the source and of the target are not onto,
and a bordism with a nonempty source is infinite; a space with a doubled point is not a bordism
between bordisms.

Equivalence: it is an equivalence relation; an equivalence gives a homeomorphism that commutes
with the inclusions of the four faces; a bordism without points is not equivalent to one with a
point.

The choice of collars: with any ends, so also at corners, two bordisms are equivalent exactly
when some diffeomorphism commutes with the identifications of the four faces, as in the source:
the collars are unique up to such a diffeomorphism.  So another collar on the same identified
source face gives an equivalent bordism; without ends this includes running the collar through
any reparametrisation of the half line, at double speed one with a different collar of the
source, and the mapping cylinders of pseudo-isotopic diffeomorphisms are equivalent, with no
condition on the pseudo-isotopy near the faces.

Composition: a bordism from `S` to `T` and one from `T` to `U` have a vertical gluing along `T`, a
bordism from `S` to `U`; two bordisms with a common side have a horizontal gluing along it, a
bordism from a gluing of their sources to a gluing of their targets.  Equivalence is a congruence
for both.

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
identity, equivalent to the cylinder; over two circles, the mapping cylinder of the exchange of
the two circles, which is the cylinder except for the collar of its target and is not equivalent
to it; the cylinder over the Klein bottle, a bordism between bordisms that are not orientable;
the disjoint union of two bordisms, with the collars of its summands.

Changes of topology: the ball is a bordism from the bordism without points to the 2-sphere, two
bordisms which are not equivalent, so it is no mapping cylinder.  A manifold with too much
boundary is refused: for a connected nonempty bordism `S` without ends, the manifold of the
cylinder over `S` underlies no bordism from `S` to a bordism without points, although the collar
of one of its ends would do as collar of the source; for instance this is so for the circle.

Orientations: an oriented bordism between oriented bordisms (`BordismB.TwoBordism`) lies over a
bordism between the bordisms under them, with the same manifold and collars, and equivalent
oriented ones lie over equivalent ones.
-/

namespace Unoriented.BordismB.TwoBordismSanity

open scoped Manifold ContDiff Topology
open Set _root_.BordismB

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N} (W : TwoBordism S T)

/-! ### The manifold -/

/-- The change between two charts of a bordism is smooth, together with its inverse, and not only
continuously differentiable. -/
theorem contDiffGroupoid_chart_change
    {e e' : OpenPartialHomeomorph W.carrier
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1)))}
    (he : e ∈ atlas (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W.carrier)
    (he' : e' ∈ atlas (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W.carrier) :
    e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ ((𝓡∂ 1).prod (𝓡∂ (m + 1))) :=
  HasGroupoid.compatible he he'

/-- The manifold of a bordism has a smooth embedding in a Euclidean space, as compact smooth
manifolds with corners have. -/
theorem exists_embedding_euclidean :
    ∃ (n : ℕ) (e : W.carrier → EuclideanSpace ℝ (Fin n)),
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡 n) ∞ e ∧ Topology.IsClosedEmbedding e ∧
        ∀ x, Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡 n) e x) :=
  exists_embedding_euclidean_of_compact

/-! ### The four collars -/

/-- The four collars are smooth, and not only continuously differentiable. -/
theorem contMDiff_collars :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.sourceCollar ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.targetCollar ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.inCollar ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W.outCollar :=
  ⟨W.isLocalDiffeomorph_sourceCollar.contMDiff, W.isLocalDiffeomorph_targetCollar.contMDiff,
    W.isLocalDiffeomorph_inCollar.contMDiff, W.isLocalDiffeomorph_outCollar.contMDiff⟩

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

/-! ### Compactness -/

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
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ.toHomeomorph, fun p => hs _ (halfLineMk_zero_lt hε),
    fun q => ht _ (halfLineMk_zero_lt hε), fun a => hi _ (halfLineMk_zero_lt hε),
    fun b => ho _ (halfLineMk_zero_lt hε)⟩

/-- The relation is the one of the source, diffeomorphism relative to the boundary, for all ends
and so also at corners: two bordisms are equivalent exactly when some diffeomorphism between them
commutes with the identifications of the four faces, whatever it does to the collars. -/
theorem equiv_iff_exists_faces :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
      (∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
        W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
      (∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
        W'.targetCollar (Manifold.halfLineMk 0, q)) ∧
      (∀ a, ψ (W.inCollar (Manifold.halfLineMk 0, a)) =
        W'.inCollar (Manifold.halfLineMk 0, a)) ∧
      ∀ b, ψ (W.outCollar (Manifold.halfLineMk 0, b)) =
        W'.outCollar (Manifold.halfLineMk 0, b) :=
  TwoBordism.equiv_iff_exists_faces

/-- A bordism without points is not equivalent to a bordism with a point. -/
theorem not_equiv_of_isEmpty_of_nonempty [IsEmpty W.carrier] [Nonempty W'.carrier] :
    ¬ W.Equiv W' := by
  rintro ⟨ψ, -⟩
  obtain ⟨x⟩ := ‹Nonempty W'.carrier›
  exact isEmptyElim (ψ.symm x)

/-! ### Examples -/

/-- Every bordism has a bordism to itself, the cylinder over it. -/
theorem nonempty_twoBordism_self (S : BordismB M N) : Nonempty (TwoBordism S S) :=
  ⟨TwoBordism.cylinder S⟩

/-- Equivalent bordisms are joined by a bordism: the mapping cylinder of a diffeomorphism of the
equivalence. -/
theorem nonempty_twoBordism_of_equiv (h : S.Equiv T) : Nonempty (TwoBordism S T) := by
  obtain ⟨ψ, hin, hout⟩ := h
  exact ⟨TwoBordism.mappingCylinder ψ hin hout⟩

/-- The interval and the interval with a squeezed collar, two bordisms between the same points,
are joined by a bordism. -/
theorem nonempty_twoBordism_interval_squeezedInterval :
    Nonempty (TwoBordism interval squeezedInterval) :=
  nonempty_twoBordism_of_equiv interval_equiv_squeezedInterval

/-- No orientation is asked for: the Klein bottle, a closed surface that is not orientable, is a
bordism between empty manifolds, and the cylinder over it is a bordism from it to itself. -/
theorem nonempty_twoBordism_kleinBottle :
    ¬ Manifold.IsOrientableB (𝓡∂ 2) kleinBottle.carrier ∧
      Nonempty (TwoBordism kleinBottle kleinBottle) :=
  ⟨not_isOrientable_kleinBottle, ⟨TwoBordism.cylinder kleinBottle⟩⟩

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
        ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩) :=
  ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Equivalence asks for more than a diffeomorphism which respects the collars of the source:
over two copies of a closed manifold with a point, the cylinder and the mapping cylinder of the
exchange of the two copies are the same manifold with the same collar of the source, and they
are not equivalent. -/
theorem not_equiv_cylinder_swapCylinder (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    ¬ (TwoBordism.cylinder (S.sum S)).Equiv (TwoBordism.swapCylinder S) :=
  TwoBordism.not_equiv_cylinder_swapCylinder S

/-- So over two circles the cylinder is not equivalent to the mapping cylinder of the exchange
of the two circles. -/
theorem not_equiv_cylinder_swapCylinder_circleBordism :
    ¬ (TwoBordism.cylinder (circleBordism.sum circleBordism)).Equiv
      (TwoBordism.swapCylinder circleBordism) :=
  haveI := nonempty_circleBordism
  TwoBordism.not_equiv_cylinder_swapCylinder circleBordism

/-- Non-example with non-empty ends: on the cylinder over the annulus `[0, 1] × S¹` a Dehn twist of
the target gives two bordisms which a diffeomorphism carries into one another respecting the
collars of source and target, and which are not equivalent. -/
theorem exists_not_equiv_of_sides :
    ∃ (M : ClosedManifold 1) (_ : Nonempty M.carrier) (S : BordismB M M)
      (W W' : TwoBordism S S),
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
      ¬ W.Equiv W' :=
  exists_endsDiffeomorph_not_equiv

/-- The mapping cylinder of the exchange of two circles has the collar of the source and the
collars of the sides of the cylinder, and the collar of its target is that of the cylinder with
the two circles exchanged. -/
theorem swapCylinder_collars :
    (TwoBordism.swapCylinder circleBordism).sourceCollar =
        (TwoBordism.cylinder (circleBordism.sum circleBordism)).sourceCollar ∧
      (TwoBordism.swapCylinder circleBordism).inCollar =
        (TwoBordism.cylinder (circleBordism.sum circleBordism)).inCollar ∧
      (TwoBordism.swapCylinder circleBordism).outCollar =
        (TwoBordism.cylinder (circleBordism.sum circleBordism)).outCollar ∧
      (∀ t x, (TwoBordism.swapCylinder circleBordism).targetCollar (t, Sum.inl x) =
        (TwoBordism.cylinder (circleBordism.sum circleBordism)).targetCollar (t, Sum.inr x)) ∧
      ∀ t x, (TwoBordism.swapCylinder circleBordism).targetCollar (t, Sum.inr x) =
        (TwoBordism.cylinder (circleBordism.sum circleBordism)).targetCollar (t, Sum.inl x) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The disjoint union of two bordisms between bordisms has the collars of its summands. -/
theorem sum_collars {M' N' : ClosedManifold m} {S' T' : BordismB M' N'}
    (V : TwoBordism S T) (V' : TwoBordism S' T') :
    (∀ t p, (V.sum V').sourceCollar (t, Sum.inl p) = Sum.inl (V.sourceCollar (t, p))) ∧
    (∀ t p, (V.sum V').sourceCollar (t, Sum.inr p) = Sum.inr (V'.sourceCollar (t, p))) ∧
    (∀ t q, (V.sum V').targetCollar (t, Sum.inl q) = Sum.inl (V.targetCollar (t, q))) ∧
    ∀ t q, (V.sum V').targetCollar (t, Sum.inr q) = Sum.inr (V'.targetCollar (t, q)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### The choice of collars

The relation of the source asks a diffeomorphism to commute with the identifications of the
faces; `TwoBordism.Equiv` asks it to respect the chosen collars near the faces.  By the uniqueness
of collars, at corners too, the two relations are the same (`equiv_iff_exists_faces`), so another
choice of collars on the same identified faces gives the same class. -/

section Collars

variable (W)

/-- Another collar of the same face gives an equivalent bordism, also when the face has ends:
running the collar of the source through any smooth increasing function `φ` with `φ 0 = 0`,
whenever the result still fits the collars of the sides at the corners, does not change the
class. -/
theorem equiv_of_sourceCollar_comp (V : TwoBordism S T)
    (ψ : V.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier)
    (φ : ℝ → ℝ) (h0 : φ 0 = 0)
    (hs : ∀ s p, ψ (V.sourceCollar (s, p)) = W.sourceCollar (Manifold.halfLineMap φ s, p))
    (ht : ∀ p, ψ (V.targetCollar p) = W.targetCollar p)
    (hi : ∀ p, ψ (V.inCollar p) = W.inCollar p)
    (ho : ∀ p, ψ (V.outCollar p) = W.outCollar p) : V.Equiv W :=
  TwoBordism.equiv_of_faces ψ
    (fun p => (hs _ p).trans (congrArg (fun s => W.sourceCollar (s, p))
      ((Manifold.halfLineMap_mk φ le_rfl).trans (congrArg Manifold.halfLineMk h0))))
    (fun _ => ht _) (fun _ => hi _) fun _ => ho _

variable [IsEmpty M.carrier] [IsEmpty N.carrier]

/-- Without ends every such change of collar is possible: running the collar of the source
through any smooth increasing function `φ` with `φ 0 = 0` gives an equivalent bordism. -/
theorem reparamSource_equiv (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (h0 : φ 0 = 0) : (W.reparamSource φ hφ hd h0).Equiv W :=
  equiv_of_sourceCollar_comp W _ (Diffeomorph.refl _ _ _) φ h0 (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ => rfl

/-- The bordism whose source collar runs at double speed is on the same manifold as `W` and has
the faces of `W`, but another collar of the source: the two collars of the source differ at every
point off the face. -/
theorem doubleSource_sourceCollar_ne {t : EuclideanHalfSpace 1}
    (ht : t ≠ Manifold.halfLineMk 0) (p : S.carrier) :
    W.doubleSource.sourceCollar (t, p) ≠ W.sourceCollar (t, p) := by
  intro h
  have h1 : Manifold.halfLineMap (fun t => 2 * t) t = t :=
    (Prod.mk.inj (W.injective_sourceCollar h)).1
  have h2 := congrArg Manifold.halfLineCoord h1
  rw [Manifold.halfLineCoord_map
    (mul_nonneg zero_le_two (Manifold.halfLineCoord_nonneg t))] at h2
  refine ht ?_
  rw [← Manifold.halfLineMk_coord t]
  exact congrArg Manifold.halfLineMk (by linarith)

/-- A pair of equivalent bordisms which differ: `W` and `W` with the collar of its source run
at double speed.  The identity does not respect the collars, and the diffeomorphism of the
equivalence comes from the uniqueness of collars. -/
theorem doubleSource_equiv : W.doubleSource.Equiv W :=
  reparamSource_equiv W _ _ _ _

omit W in
/-- Pseudo-isotopic diffeomorphisms give the same class, without ends: if a diffeomorphism `Φ`
of `[0, 1] × S` is the identity on `{0} × S` and is `φ` on `{1} × S`, then the mapping cylinders
of `ψ` and of `ψ ∘ φ⁻¹` are equivalent.  Nothing is asked of `Φ` near the two faces. -/
theorem mappingCylinder_equiv_of_pseudoIsotopy
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (Φ : (Icc (0 : ℝ) 1 × S.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (Icc (0 : ℝ) 1 × S.carrier))
    (h₀ : ∀ p, Φ (⊥, p) = (⊥, p)) (h₁ : ∀ p, Φ (⊤, p) = (⊤, φ p)) :
    (TwoBordism.mappingCylinder ψ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩).Equiv
      (TwoBordism.mappingCylinder (φ.symm.trans ψ) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
        ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩) := by
  refine TwoBordism.equiv_of_boundary Φ (fun p => ?_) (fun q => ?_)
  · exact (congrArg Φ (cylinder_sourceCollar_zero S p)).trans
      ((h₀ p).trans (cylinder_sourceCollar_zero S p).symm)
  · exact (congrArg Φ (cylinder_targetCollar_zero S (ψ.symm q))).trans
      ((h₁ _).trans (cylinder_targetCollar_zero S (φ (ψ.symm q))).symm)

end Collars

/-! ### Gluing and classes -/

section Gluing

/-- Bordisms between bordisms are composed vertically: a bordism from `S` to `T` and a bordism from
`T` to `U` have a gluing along `T`, a bordism from `S` to `U`, for some identification of two
stacked segments with one. -/
theorem exists_isVGluing {U : BordismB M N} (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) :
    ∃ (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier)
      (j₂ : W₂.carrier → X.carrier), TwoBordism.IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂ := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, TwoBordism.exists_isVGluing (isGluing_cylinder_stack M hσ hβ)
    (isGluing_cylinder_stack N hσ hβ) W₁ W₂⟩

/-- Bordisms between bordisms are composed horizontally: a bordism from `S` to `T` and a bordism
from `S'` to `T'` with a common side have a gluing along this side, a bordism from a gluing of `S`
and `S'` to a gluing of `T` and `T'`. -/
theorem exists_isHGluing {P : ClosedManifold m} {S' T' : BordismB N P} (W₁ : TwoBordism S T)
    (W₂ : TwoBordism S' T') :
    ∃ (A B : BordismB M P) (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier)
      (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier) (X : TwoBordism A B)
      (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      TwoBordism.IsHGluing W₁ W₂ X a₁ a₂ b₁ b₂ j₁ j₂ := by
  obtain ⟨A, a₁, a₂, hA⟩ := exists_isGluing S S'
  obtain ⟨B, b₁, b₂, hB⟩ := exists_isGluing T T'
  exact ⟨A, B, a₁, a₂, b₁, b₂, TwoBordism.exists_isHGluing hA hB W₁ W₂⟩

/-- Equivalence is a congruence for gluing along a common face: vertical gluings of equivalent
pairs are equivalent. -/
theorem equiv_of_isVGluing {U : BordismB M N} {W₁ V₁ : TwoBordism S T} {W₂ V₂ : TwoBordism T U}
    {X Y : TwoBordism S U} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {i₁ : V₁.carrier → Y.carrier} {i₂ : V₂.carrier → Y.carrier}
    (h : TwoBordism.IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂) (h' : TwoBordism.IsVGluing k₁ k₂ V₁ V₂ Y i₁ i₂)
    (e₁ : W₁.Equiv V₁) (e₂ : W₂.Equiv V₂) : X.Equiv Y :=
  h.equiv_of_equiv h' e₁ e₂

/-- Equivalence is a congruence for gluing along a common side: horizontal gluings of equivalent
pairs, into composites presented by the same maps, are equivalent. -/
theorem equiv_of_isHGluing {P : ClosedManifold m} {S' T' : BordismB N P} {S'' T'' : BordismB M P}
    {W₁ V₁ : TwoBordism S T} {W₂ V₂ : TwoBordism S' T'} {X Y : TwoBordism S'' T''}
    {a₁ : S.carrier → S''.carrier} {a₂ : S'.carrier → S''.carrier}
    {b₁ : T.carrier → T''.carrier} {b₂ : T'.carrier → T''.carrier}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {i₁ : V₁.carrier → Y.carrier} {i₂ : V₂.carrier → Y.carrier}
    (h : TwoBordism.IsHGluing W₁ W₂ X a₁ a₂ b₁ b₂ j₁ j₂)
    (h' : TwoBordism.IsHGluing V₁ V₂ Y a₁ a₂ b₁ b₂ i₁ i₂)
    (e₁ : W₁.Equiv V₁) (e₂ : W₂.Equiv V₂) : X.Equiv Y :=
  h.equiv_of_equiv h' e₁ e₂

end Gluing

/-! ### The identifications of the sides

A bordism with ends has two sides, identified with the cylinders over the two ends.  Replacing
these identifications by pseudo-isotopic ones does not change the class: a pseudo-isotopy is
undone inside the collar of the side, by a diffeomorphism which moves nothing near the source
and the target. -/

/-- The map `φ` of the cylinder over `A` is pseudo-isotopic to the identity, relative to the
ends of the cylinder: there is a diffeomorphism `F` of `[0, ∞) × ([0, 1] × A)` which, for some
`ε > 0` and some `R`, is `(t, c) ↦ (t, φ c)` where `t < ε`, is the identity where `R ≤ t`, and
fixes the points `(t, c)` with `c` in the collar of either end of the cylinder, at a half-line
coordinate below `ε`. -/
def IsPseudoIsotopicToIdRelEnds (A : ClosedManifold m)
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

/-- Two bordisms are equivalent exactly when some diffeomorphism between them respects the
collars of the source and of the target and leaves the identifications of the two sides
unchanged. -/
theorem equiv_iff_exists_sidesChangedBy_id :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier, SidesChangedBy W W' ψ id id :=
  Iff.rfl

/-- Pseudo-isotopic identifications of the sides give the same class (Lemma 3.11 of the source,
with ends): if a diffeomorphism `ψ : W → W'` respects the collars of the source and of the
target and changes the identifications of the two sides by maps `φ` and `χ` which are
pseudo-isotopic to the identity relative to the ends of the cylinders, then `W` and `W'` are
equivalent. -/
theorem equiv_of_pseudoIsotopy_sides
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {φ : (cylinder M).carrier → (cylinder M).carrier}
    {χ : (cylinder N).carrier → (cylinder N).carrier} (hφ : IsPseudoIsotopicToIdRelEnds M φ)
    (hχ : IsPseudoIsotopicToIdRelEnds N χ) (h : SidesChangedBy W W' ψ φ χ) : W.Equiv W' := by
  obtain ⟨F, ε₁, R₁, hε₁, hF₀, hFR, hFin, hFout⟩ := hφ
  obtain ⟨G, ε₂, R₂, hε₂, hG₀, hGR, hGin, hGout⟩ := hχ
  obtain ⟨ε, hε, hs, ht, hi, ho⟩ := h
  have h₁ : min ε (min ε₁ ε₂) ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : min ε (min ε₁ ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  exact TwoBordism.equiv_of_pseudoIsotopy ψ F G φ χ (R := max R₁ R₂)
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
theorem isPseudoIsotopicToIdRelEnds_cylinderMap (A : ClosedManifold m)
    {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : IsSegmentReparametrisation ℓ) :
    IsPseudoIsotopicToIdRelEnds A fun c =>
      (cylinderDiffeomorph A).symm
        (ℓ (cylinderDiffeomorph A c).1, (cylinderDiffeomorph A c).2) := by
  obtain ⟨L, δ, hδ, hL, hL', h0, h1, hℓ⟩ := hℓ
  obtain ⟨F, ε, hε, h⟩ := exists_pseudoIsotopy_cylinderMap A hL hL' hδ h0 h1 hℓ
  exact ⟨F, ε, 2, hε, h⟩

/-- There are reparametrisations of the segment other than the identity. -/
theorem exists_isSegmentReparametrisation_ne_id :
    ∃ ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, IsSegmentReparametrisation ℓ ∧ ℓ ≠ id := by
  obtain ⟨L, ℓ, hL, hL', h0, h1, hℓ, hne⟩ := Real.exists_segment_reparam_ne_id
  exact ⟨ℓ, ⟨L, 1 / 4, by norm_num, hL, hL', h0, h1, hℓ⟩, hne⟩

/-- The class of a bordism does not depend on the parametrisation of the segments of its sides:
if a diffeomorphism `ψ : W → W'` respects the collars of the source and of the target and
carries the collar of each side of `W` at `(u, x)` to the collar of the side of `W'` at
`(ℓ u, x)`, respectively `(κ u, x)`, for reparametrisations `ℓ` and `κ` of the segment, then
`W` and `W'` are equivalent. -/
theorem equiv_of_segment_reparametrisation
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : IsSegmentReparametrisation ℓ)
    (hκ : IsSegmentReparametrisation κ)
    (h : SidesChangedBy W W' ψ
      (fun c =>
        (cylinderDiffeomorph M).symm (ℓ (cylinderDiffeomorph M c).1, (cylinderDiffeomorph M c).2))
      fun c =>
        (cylinderDiffeomorph N).symm (κ (cylinderDiffeomorph N c).1, (cylinderDiffeomorph N c).2)) :
    W.Equiv W' :=
  equiv_of_pseudoIsotopy_sides ψ (isPseudoIsotopicToIdRelEnds_cylinderMap M hℓ)
    (isPseudoIsotopicToIdRelEnds_cylinderMap N hκ) h

/-- The bordism `W` with the segments of its sides run through reparametrisations `ℓ` and `κ` has
the collars of the source and of the target of `W`, and the collars of its sides at `(u, x)` and
`(u, y)` are those of `W` at `(ℓ u, x)` and at `(κ u, y)`. -/
theorem reparamSides_collars {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : IsSegmentReparametrisation ℓ) (hκ : IsSegmentReparametrisation κ) :
    (W.reparamSides hℓ hκ).sourceCollar = W.sourceCollar ∧
      (W.reparamSides hℓ hκ).targetCollar = W.targetCollar ∧
      (∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier),
        (W.reparamSides hℓ hκ).inCollar (t, (cylinderDiffeomorph M).symm (u, x)) =
          W.inCollar (t, (cylinderDiffeomorph M).symm (ℓ u, x))) ∧
      ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (y : N.carrier),
        (W.reparamSides hℓ hκ).outCollar (t, (cylinderDiffeomorph N).symm (u, y)) =
          W.outCollar (t, (cylinderDiffeomorph N).symm (κ u, y)) := by
  refine ⟨rfl, rfl, fun t u x => ?_, fun t u y => ?_⟩
  · exact congrArg (fun c => W.inCollar (t, (cylinderDiffeomorph M).symm (ℓ c.1, c.2)))
      ((cylinderDiffeomorph M).apply_symm_apply (u, x))
  · exact congrArg (fun c => W.outCollar (t, (cylinderDiffeomorph N).symm (κ c.1, c.2)))
      ((cylinderDiffeomorph N).apply_symm_apply (u, y))

/-- The bordism with reparametrised sides is on the same manifold as `W`, but the identifications
of its sides are others: the two collars of the side over `M` differ at every point `(u, x)` of
the cylinder whose segment coordinate is moved by `ℓ`. -/
theorem reparamSides_inCollar_ne {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : IsSegmentReparametrisation ℓ) (hκ : IsSegmentReparametrisation κ)
    (t : EuclideanHalfSpace 1) {u : Icc (0 : ℝ) 1} (hu : ℓ u ≠ u) (x : M.carrier) :
    (W.reparamSides hℓ hκ).inCollar (t, (cylinderDiffeomorph M).symm (u, x)) ≠
      W.inCollar (t, (cylinderDiffeomorph M).symm (u, x)) := by
  intro h
  have h' := ((reparamSides_collars hℓ hκ).2.2.1 t u x).symm.trans h
  exact hu (Prod.mk.inj ((cylinderDiffeomorph M).symm.injective
    (Prod.mk.inj (W.injective_inCollar h')).2)).1

/-- A pair of equivalent bordisms with ends which differ: `W` and `W` with the segments of its
sides run through any two reparametrisations.  The identity does not respect the collars of the
sides, and the diffeomorphism of the equivalence undoes the reparametrisations inside these
collars. -/
theorem reparamSides_equiv {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : IsSegmentReparametrisation ℓ) (hκ : IsSegmentReparametrisation κ) :
    (W.reparamSides hℓ hκ).Equiv W :=
  equiv_of_segment_reparametrisation (Diffeomorph.refl _ _ _) hℓ hκ
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every bordism whose end `M` has a point is equivalent to a bordism on the same manifold with
another collar of the side over `M`: for some reparametrisation `ℓ` of the segment, other than
the identity, the bordism with the segments of its sides run through `ℓ` is equivalent to `W`,
and the two collars of the side over `M` differ at some point. -/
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

/-! ### Changes of topology -/

/-- The ball is a bordism from the bordism without points to the sphere: the source and the
target are not equivalent, and the manifold is connected, so it is no cylinder and no mapping
cylinder. -/
theorem exists_twoBordism_empty_sphere :
    ∃ V : TwoBordism
        (_root_.BordismB.emptyBordism (ClosedOrientedManifold.empty 1)
          (ClosedOrientedManifold.empty 1)).forget
        (_root_.BordismB.sphere 1).forget,
      Nonempty (V.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ConnectedSpace V.carrier ∧
        ¬ (_root_.BordismB.emptyBordism (ClosedOrientedManifold.empty 1)
          (ClosedOrientedManifold.empty 1)).forget.Equiv (_root_.BordismB.sphere 1).forget := by
  obtain ⟨V, ⟨e⟩⟩ := _root_.BordismB.SignatureBall.exists_twoBordism_sphere
  refine ⟨V.forget, ⟨e⟩, ?_, ?_⟩
  · have : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_iff_connectedSpace.1
        ((convex_closedBall 0 1).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    exact e.symm.surjective.connectedSpace e.symm.continuous
  · rintro ⟨ψ, -⟩
    obtain ⟨x⟩ := _root_.BordismB.nonempty_sphere_carrier 1
    exact (_root_.BordismB.isEmpty_emptyBordism_carrier
      (M := ClosedOrientedManifold.empty 1) (N := ClosedOrientedManifold.empty 1)).elim
        (ψ.symm x)

/-- All of the boundary has to be collared.  When `S` is a connected nonempty bordism without
ends and `T` has no points, no bordism from `S` to `T` is on the manifold of the cylinder over
`S`: its boundary would be the source face, which is connected, and the boundary of the cylinder
is not. -/
theorem not_diffeomorph_cylinder [IsEmpty M.carrier] [IsEmpty N.carrier] [Nonempty S.carrier]
    [PreconnectedSpace S.carrier] [IsEmpty T.carrier] :
    IsEmpty (W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
      (TwoBordism.cylinder S).carrier) := by
  refine ⟨fun ψ => ?_⟩
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  have hM : IsEmpty (cylinder M).carrier :=
    ⟨fun q => isEmptyElim (cylinderDiffeomorph M q).2⟩
  have hN : IsEmpty (cylinder N).carrier :=
    ⟨fun q => isEmptyElim (cylinderDiffeomorph N q).2⟩
  -- the boundary of `W` is the source face
  have hW : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier =
      range fun q : S.carrier => W.sourceCollar (Manifold.halfLineMk 0, q) := by
    refine Set.Subset.antisymm ?_
      (range_subset_iff.2 fun q => sourceCollar_zero_mem_boundary W q)
    rw [W.boundary_eq]
    rintro _ ((⟨⟨t, q⟩, hq, rfl⟩ | ⟨q, -⟩) | (⟨q, -⟩ | ⟨q, -⟩))
    · refine ⟨q, ?_⟩
      have ht : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 hq
      rw [ht]
    · exact isEmptyElim q.2
    · exact (hM.false q.2).elim
    · exact (hN.false q.2).elim
  have hconn : IsPreconnected (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier) := by
    rw [hW]
    exact isPreconnected_range
      (W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp (Continuous.prodMk_right _))
  have hC : IsPreconnected (((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary
      (TwoBordism.cylinder S).carrier) := by
    rw [← ψ.image_boundary (by simp)]
    exact hconn.image _ ψ.continuous.continuousOn
  -- its segment coordinate takes the values `0` and `1` and no other
  have h := hC.image (fun q : (TwoBordism.cylinder S).carrier =>
    ((show Set.Icc (0 : ℝ) 1 × S.carrier from q).1 : ℝ))
    ((continuous_subtype_val.comp continuous_fst).continuousOn)
  have h0 := sourceCollar_zero_mem_boundary (TwoBordism.cylinder S) p
  have h1 := targetCollar_zero_mem_boundary (TwoBordism.cylinder S) p
  obtain ⟨q, hq, hq'⟩ := h.Icc_subset (a := 0) (b := 1)
    ⟨_, h0, congrArg (fun q : Set.Icc (0 : ℝ) 1 × S.carrier => (q.1 : ℝ))
      (cylinder_sourceCollar_zero S p)⟩
    ⟨_, h1, congrArg (fun q : Set.Icc (0 : ℝ) 1 × S.carrier => (q.1 : ℝ))
      (cylinder_targetCollar_zero S p)⟩
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  rw [(TwoBordism.cylinder S).boundary_eq] at hq
  rcases hq with (⟨⟨t, q⟩, ht, rfl⟩ | ⟨⟨t, q⟩, ht, rfl⟩) | (⟨q, -⟩ | ⟨q, -⟩)
  · obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    have := congrArg (fun q : Set.Icc (0 : ℝ) 1 × S.carrier => (q.1 : ℝ))
      (cylinder_sourceCollar_zero S q)
    norm_num [this] at hq'
  · obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    have := congrArg (fun q : Set.Icc (0 : ℝ) 1 × S.carrier => (q.1 : ℝ))
      (cylinder_targetCollar_zero S q)
    norm_num [this] at hq'
  · exact (hM.false q.2).elim
  · exact (hN.false q.2).elim

/-- So the annulus is not a bordism from the circle to the bordism without points. -/
theorem not_diffeomorph_cylinder_circleBordism
    {T : BordismB (ClosedManifold.empty 0) (ClosedManifold.empty 0)} [IsEmpty T.carrier]
    (W : TwoBordism circleBordism T) :
    IsEmpty (W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (TwoBordism.cylinder circleBordism).carrier) :=
  have := connectedSpace_circleBordism
  not_diffeomorph_cylinder (W := W)

/-! ### Oriented bordisms between bordisms -/

/-- An oriented bordism between oriented bordisms lies over a bordism between the bordisms
under them, on the same manifold and with the same four collars. -/
theorem forget_collars {M N : ClosedOrientedManifold m} {S T : _root_.BordismB M N}
    (V : _root_.BordismB.TwoBordism S T) :
    V.forget.sourceCollar = V.sourceCollar ∧ V.forget.targetCollar = V.targetCollar ∧
      V.forget.inCollar = V.inCollar ∧ V.forget.outCollar = V.outCollar :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Equivalent oriented bordisms between bordisms lie over equivalent bordisms between
bordisms: the diffeomorphism is the same one. -/
theorem equiv_forget {M N : ClosedOrientedManifold m} {S T : _root_.BordismB M N}
    {V V' : _root_.BordismB.TwoBordism S T} (h : V.Equiv V') : V.forget.Equiv V'.forget :=
  h.forget

end Unoriented.BordismB.TwoBordismSanity

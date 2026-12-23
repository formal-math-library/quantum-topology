/-
Tests for closed oriented manifolds, collared bordisms and their equivalence.
-/
import Canon.Bordism.Basic
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Bordism.Reverse
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SignedCount
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Bordism.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Topology.DoubledPoint
import Canon.Models.FurtherNotions.ChiralBordism
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Bordism

/-!
# Tests for `Canon.Bordism.Basic`

Closed oriented manifolds: in dimension zero they are finite discrete spaces; they have no
boundary; a Euclidean space of positive dimension is not one, nor is a space with a doubled
point that is not isolated; a connected one has exactly two
orientations, which differ; the disjoint union is unital, associative and symmetric up to
orientation-preserving diffeomorphism; the signed count of a finite set of oriented points is
`1` on the positive point, `-1` on the negative point, additive on disjoint unions and negated by
reversing the orientation; every integer is a signed count, and two finite sets of oriented
points are bordant exactly when they have the same signed count, so that the positive point does
not bound, is not bordant to the negative point, and two positive points are not bordant to one;
forgetting the orientation gives a singular manifold on the one-point space, in the sense of
Mathlib's bordism theory.

Bordisms: the charts are smoothly compatible, as are those of closed manifolds; the collars are
smooth open embeddings with disjoint images, neither of them onto; a
collar point lies on the boundary exactly at half-line coordinate `0`; the boundary is the disjoint
union of the two ends, empty exactly when both ends are; the inclusions of the ends are smooth;
the orientation conventions of the two collars cannot be exchanged; every bordism can be read
backwards, with the opposite orientation and its collars exchanged; the disjoint union of two
bordisms has the collars of its summands; a bordism is also a bordism from the empty manifold
to its whole boundary.

Equivalence of bordisms: it is an equivalence relation, and an equivalence gives a homeomorphism
that commutes with the inclusions of the ends; conversely an orientation-preserving
diffeomorphism that commutes with the inclusions of the ends gives an equivalence, so that the
collars only matter through their values on the boundary; gluing a cylinder to a bordism gives an
equivalent bordism; any two gluings of the same bordisms are equivalent; the cylinders of a
diffeomorphism and of its inverse glue to a bordism equivalent to the cylinder.

Examples: the two oriented points, the two orientations of the one-point manifold; the unit
spheres, closed oriented manifolds of every dimension; the interval, a bordism from the positive
point to itself whose collars start at the end points `0` and `1`, also a bordism from the empty
manifold to two points of opposite signs, equivalent to the interval run backwards and to the
interval with a squeezed collar, although no continuous map matches the whole collars of the
latter; two intervals glued end to end, equivalent to the interval although no bijection matches
the whole collars; the cylinder of a diffeomorphism `f : M ≃ N`, with `M` at `{0} × M` and `N` at
`{1} × M` through `f`; the sphere, a closed manifold, as a bordism from the empty manifold to
itself, not equivalent to the empty bordism; the straight pair of intervals, the disjoint union
of two intervals, and the crossed pair, which are the same oriented manifold with the same
incoming collar and are not equivalent; the lens space `L(4, 1)` with its two orientations, two
diffeomorphic bordisms from the empty surface to itself that are not equivalent.

Manifolds, bordisms and collars are smooth and need not be analytic: the sphere with all its smooth
charts, as a closed manifold and as a bordism, and the squeezed collar of the interval.
-/

namespace BordismB.BasicSanity

open scoped Manifold ContDiff Topology
open Module Set

variable {m : ℕ}

/-! ### Closed oriented manifolds -/

/-- A closed oriented manifold of dimension zero is a discrete space. -/
theorem discreteTopology_of_dim_zero (M : ClosedOrientedManifold 0) :
    DiscreteTopology M.carrier := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have h : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source _ x, fun y hy => ?_⟩
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
      (Subsingleton.elim _ _)
  rw [← h]
  exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source

/-- A closed oriented manifold of dimension zero is a finite set of points. -/
theorem finite_of_dim_zero (M : ClosedOrientedManifold 0) : Finite M.carrier :=
  have := discreteTopology_of_dim_zero M
  finite_of_compact_of_discrete

/-- A closed manifold has no boundary. -/
theorem boundary_eq_empty (M : ClosedOrientedManifold m) : (𝓡 m).boundary M.carrier = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- Every chart of the atlas of a closed oriented manifold is a smooth map, not only of class
`C¹`: the charts are smoothly compatible. -/
theorem contMDiffOn_atlas_closed (M : ClosedOrientedManifold m)
    {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin m))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin m)) M.carrier) :
    ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)

/-- Euclidean space of positive dimension is not (homeomorphic to) a closed manifold: it is not
compact. -/
theorem not_homeomorph_euclideanSpace (M : ClosedOrientedManifold m) (k : ℕ) :
    ¬ Nonempty (M.carrier ≃ₜ EuclideanSpace ℝ (Fin (k + 1))) := by
  rintro ⟨e⟩
  have : CompactSpace (EuclideanSpace ℝ (Fin (k + 1))) := e.compactSpace
  exact noncompact_univ (EuclideanSpace ℝ (Fin (k + 1))) isCompact_univ

/-- A space with a doubled point that is not isolated, such as a circle with two origins, is not
(homeomorphic to) a closed manifold, compact and locally Euclidean as it may be: the two copies of
the point cannot be separated. -/
theorem not_homeomorph_doubledPoint (M : ClosedOrientedManifold m) {T : Type}
    [TopologicalSpace T] [T1Space T] {N : T} (hN : ¬ IsOpen ({N} : Set T)) :
    ¬ Nonempty (M.carrier ≃ₜ DoubledPoint T N) := fun ⟨e⟩ =>
  DoubledPoint.not_t2Space hN e.t2Space

/-- A space with a doubled point that is not isolated is not (homeomorphic to) a bordism: the
circle with two origins is not a bordism from the empty manifold to itself. -/
theorem bordism_not_homeomorph_doubledPoint {M N : ClosedOrientedManifold m} (W : BordismB M N)
    {T : Type} [TopologicalSpace T] [T1Space T] {P : T} (hP : ¬ IsOpen ({P} : Set T)) :
    ¬ Nonempty (W.carrier ≃ₜ DoubledPoint T P) := fun ⟨e⟩ =>
  DoubledPoint.not_t2Space hP e.t2Space

/-- The orientation of a nonempty closed oriented manifold differs from its reverse. -/
theorem orientation_ne_neg (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    M.orientation ≠ -M.orientation := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  have hx : M.orientation.toFun x = -M.orientation.toFun x := by
    conv_lhs => rw [h]
    rfl
  exact Module.Ray.ne_neg_self _ hx

/-- A connected closed oriented manifold has exactly two orientations: the given one and its
reverse. -/
theorem eq_or_eq_neg_orientation (M : ClosedOrientedManifold m) [PreconnectedSpace M.carrier]
    (o : Manifold.Orientation (𝓡 m) M.carrier) : o = M.orientation ∨ o = -M.orientation :=
  Manifold.Orientation.eq_or_eq_neg o M.orientation

/-- The empty manifold is a unit for the disjoint union on the right: `M ⊔ ∅` and `M` are
diffeomorphic by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_sum_empty (M : ClosedOrientedManifold m) :
    ∃ f : (M.sum (ClosedOrientedManifold.empty m)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier,
      (M.sum (ClosedOrientedManifold.empty m)).orientation.Preserves M.orientation f ∧
        ∀ x, f (Sum.inl x) = x :=
  ⟨ClosedOrientedManifold.sumEmpty M, ClosedOrientedManifold.preserves_sumEmpty M, fun _ => rfl⟩

/-- The empty manifold is a unit for the disjoint union on the left. -/
theorem exists_diffeomorph_empty_sum (M : ClosedOrientedManifold m) :
    ∃ f : ((ClosedOrientedManifold.empty m).sum M).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier,
      ((ClosedOrientedManifold.empty m).sum M).orientation.Preserves M.orientation f ∧
        ∀ x, f (Sum.inr x) = x :=
  ⟨ClosedOrientedManifold.emptySum M, ClosedOrientedManifold.preserves_emptySum M, fun _ => rfl⟩

/-- The disjoint union is symmetric: exchanging the two summands is an orientation-preserving
diffeomorphism from `M ⊔ N` to `N ⊔ M`. -/
theorem exists_diffeomorph_sum_comm (M N : ClosedOrientedManifold m) :
    ∃ f : (M.sum N).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (N.sum M).carrier,
      (M.sum N).orientation.Preserves (N.sum M).orientation f ∧
        (∀ x, f (Sum.inl x) = Sum.inr x) ∧ ∀ y, f (Sum.inr y) = Sum.inl y :=
  ⟨ClosedOrientedManifold.sumComm M N, ClosedOrientedManifold.preserves_sumComm M N,
    fun _ => rfl, fun _ => rfl⟩

/-- The disjoint union is associative: rebracketing is an orientation-preserving diffeomorphism
from `(M ⊔ N) ⊔ P` to `M ⊔ (N ⊔ P)`. -/
theorem exists_diffeomorph_sum_assoc (M N P : ClosedOrientedManifold m) :
    ∃ f : ((M.sum N).sum P).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.sum (N.sum P)).carrier,
      ((M.sum N).sum P).orientation.Preserves (M.sum (N.sum P)).orientation f ∧
        (∀ x, f (Sum.inl (Sum.inl x)) = Sum.inl x) ∧
        (∀ y, f (Sum.inl (Sum.inr y)) = Sum.inr (Sum.inl y)) ∧
        ∀ z, f (Sum.inr z) = Sum.inr (Sum.inr z) :=
  ⟨ClosedOrientedManifold.sumAssoc M N P, ClosedOrientedManifold.preserves_sumAssoc M N P,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### Bordisms -/

variable {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The in-collar is an open embedding of `[0, ∞) × M`. -/
theorem isOpenEmbedding_inCollar : Topology.IsOpenEmbedding W.inCollar :=
  W.isOpenEmbedding_inCollar

/-- The out-collar is an open embedding of `[0, ∞) × N`. -/
theorem isOpenEmbedding_outCollar : Topology.IsOpenEmbedding W.outCollar :=
  W.isOpenEmbedding_outCollar

/-- The two collars do not meet. -/
theorem inCollar_ne_outCollar (p : EuclideanHalfSpace 1 × M.carrier)
    (q : EuclideanHalfSpace 1 × N.carrier) : W.inCollar p ≠ W.outCollar q :=
  W.inCollar_ne_outCollar p q

/-- A point of the in-collar lies on the boundary exactly when its half-line coordinate is `0`. -/
theorem inCollar_mem_boundary_iff (p : EuclideanHalfSpace 1 × M.carrier) :
    W.inCollar p ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ p.1.1 0 = 0 := by
  rw [W.boundary_eq]
  constructor
  · rintro (⟨q, hq, h⟩ | ⟨q, -, h⟩)
    · rw [← W.injective_inCollar h]; exact hq
    · exact absurd h.symm (W.inCollar_ne_outCollar p q)
  · exact fun hp => Or.inl ⟨p, hp, rfl⟩

/-- A point of the out-collar lies on the boundary exactly when its half-line coordinate is
`0`. -/
theorem outCollar_mem_boundary_iff (q : EuclideanHalfSpace 1 × N.carrier) :
    W.outCollar q ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ q.1.1 0 = 0 := by
  rw [W.boundary_eq]
  constructor
  · rintro (⟨p, -, h⟩ | ⟨p, hp, h⟩)
    · exact absurd h (W.inCollar_ne_outCollar p q)
    · rw [← W.injective_outCollar h]; exact hp
  · exact fun hq => Or.inr ⟨q, hq, rfl⟩

/-- The boundary of a bordism from `M` to `N` is homeomorphic to the disjoint union of `M` and
`N`, by the two collars at half-line coordinate `0`. -/
theorem exists_homeomorph_boundary :
    ∃ e : M.carrier ⊕ N.carrier ≃ₜ (𝓡∂ (m + 1)).boundary W.carrier,
      (∀ x, (e (Sum.inl x) : W.carrier) = W.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, (e (Sum.inr y) : W.carrier) = W.outCollar (Manifold.halfLineMk 0, y) :=
  ⟨W.boundaryHomeomorph, fun _ => rfl, fun _ => rfl⟩

/-- A bordism has no boundary exactly when both of its ends are empty. -/
theorem boundary_eq_empty_iff :
    (𝓡∂ (m + 1)).boundary W.carrier = ∅ ↔ IsEmpty M.carrier ∧ IsEmpty N.carrier := by
  rw [← Set.isEmpty_coe_sort, ← W.boundaryHomeomorph.toEquiv.isEmpty_congr, isEmpty_sum]

/-- The inclusion of the incoming end is a smooth map. -/
theorem contMDiff_inEnd :
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ fun x : M.carrier => W.inCollar (Manifold.halfLineMk 0, x) :=
  W.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The inclusion of the outgoing end is a smooth map. -/
theorem contMDiff_outEnd :
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y) :=
  W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The collars are smooth maps of the product of the half-line and the end, not only of class
`C¹`. -/
theorem contMDiff_collars :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ W.inCollar ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ W.outCollar :=
  ⟨W.isLocalDiffeomorph_inCollar.contMDiff, W.isLocalDiffeomorph_outCollar.contMDiff⟩

/-- Every chart of the atlas of a bordism is a smooth map, not only of class `C¹`: the charts
are smoothly compatible. -/
theorem contMDiffOn_atlas {e : OpenPartialHomeomorph W.carrier (EuclideanHalfSpace (m + 1))}
    (he : e ∈ atlas (EuclideanHalfSpace (m + 1)) W.carrier) :
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ e e.source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)

/-- The in-collar does not reverse orientation: the convention cannot be read the other way. -/
theorem not_reverses_inCollar [Nonempty M.carrier] :
    ¬ (halfLine.prod M.orientation).Reverses W.orientation W.inCollar := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  obtain ⟨A, hA, h1⟩ := W.preserves_inCollar (Manifold.halfLineMk 0, x)
  obtain ⟨B, hB, h2⟩ := h (Manifold.halfLineMk 0, x)
  have hAB : A = B := LinearEquiv.ext fun v => by rw [hA, hB]
  subst hAB
  rw [h1] at h2
  exact Module.Ray.ne_neg_self _ h2

/-- The out-collar does not preserve orientation. -/
theorem not_preserves_outCollar [Nonempty N.carrier] :
    ¬ (halfLine.prod N.orientation).Preserves W.orientation W.outCollar := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty N.carrier›
  obtain ⟨A, hA, h1⟩ := W.reverses_outCollar (Manifold.halfLineMk 0, y)
  obtain ⟨B, hB, h2⟩ := h (Manifold.halfLineMk 0, y)
  have hAB : A = B := LinearEquiv.ext fun v => by rw [hA, hB]
  subst hAB
  rw [h2] at h1
  exact Module.Ray.ne_neg_self _ h1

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

/-- The in-collar is a proper part of the bordism: it is not onto, because a bordism is
compact. -/
theorem not_surjective_inCollar [Nonempty M.carrier] : ¬ Function.Surjective W.inCollar := by
  intro h
  have e : EuclideanHalfSpace 1 × M.carrier ≃ₜ W.carrier :=
    W.isOpenEmbedding_inCollar.isEmbedding.toHomeomorphOfSurjective h
  exact not_compactSpace_halfLine_prod M.carrier e.symm.compactSpace

/-- The out-collar is not onto. -/
theorem not_surjective_outCollar [Nonempty N.carrier] : ¬ Function.Surjective W.outCollar := by
  intro h
  have e : EuclideanHalfSpace 1 × N.carrier ≃ₜ W.carrier :=
    W.isOpenEmbedding_outCollar.isEmbedding.toHomeomorphOfSurjective h
  exact not_compactSpace_halfLine_prod N.carrier e.symm.compactSpace

/-- A bordism with a nonempty end is infinite: it has positive dimension. -/
theorem infinite_carrier [Nonempty M.carrier] : Infinite W.carrier := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  refine Infinite.of_injective (fun n : ℕ => W.inCollar (Manifold.halfLineMk n, x)) ?_
  intro a b h
  have h1 := congrArg (fun p => Manifold.halfLineCoord p.1) (W.injective_inCollar h)
  simp only [Manifold.halfLineCoord_mk_of_nonneg (Nat.cast_nonneg _)] at h1
  exact_mod_cast h1

/-- Every bordism can be read backwards: on the same manifold with the opposite orientation,
the collar of the outgoing end is an incoming collar and the collar of the incoming end is an
outgoing collar, so that there is a bordism from `N` to `M`. -/
theorem exists_reverse :
    ∃ (W' : BordismB N M) (ψ : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier),
      W'.orientation.Reverses W.orientation ψ ∧
        (∀ p, ψ (W'.inCollar p) = W.outCollar p) ∧ ∀ q, ψ (W'.outCollar q) = W.inCollar q :=
  ⟨W.reverse, Diffeomorph.refl _ _ _,
    Manifold.Orientation.neg_reverses_iff.2 (Manifold.Orientation.Preserves.id _),
    fun _ => rfl, fun _ => rfl⟩

/-- The disjoint union of two bordisms is a bordism between the disjoint unions of their ends:
on each summand its collars are the collars of that summand. -/
theorem sum_collars {M' N' : ClosedOrientedManifold m} (W' : BordismB M' N') :
    (∀ t x, (W.sum W').inCollar (t, Sum.inl x) = Sum.inl (W.inCollar (t, x))) ∧
    (∀ t x, (W.sum W').inCollar (t, Sum.inr x) = Sum.inr (W'.inCollar (t, x))) ∧
    (∀ t y, (W.sum W').outCollar (t, Sum.inl y) = Sum.inl (W.outCollar (t, y))) ∧
    ∀ t y, (W.sum W').outCollar (t, Sum.inr y) = Sum.inr (W'.outCollar (t, y)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A manifold with boundary is a bordism from the empty manifold to its boundary: a bordism
from `M` to `N` is, with the same oriented manifold, a bordism from the empty manifold to
`N ⊔ M̄`, and then the outgoing end is the whole boundary. -/
theorem boundary_eq_image_bendIn_outCollar :
    (𝓡∂ (m + 1)).boundary W.bendIn.carrier = W.bendIn.outCollar '' {p | p.1.1 0 = 0} := by
  have h := W.bendIn.boundary_eq
  rwa [Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _), Set.empty_union] at h

/-! ### Equivalence of bordisms -/

variable {W} {W' : BordismB M N}

/-- Equivalent bordisms have homeomorphic underlying spaces, by a homeomorphism that commutes
with the inclusions of the two ends. -/
theorem exists_homeomorph_of_equiv (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₜ W'.carrier,
      (∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) = W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) := by
  obtain ⟨ψ, -, ⟨ε, hε, h1⟩, ⟨δ, hδ, h2⟩⟩ := h
  refine ⟨ψ.toHomeomorph, fun x => h1 _ ?_, fun y => h2 _ ?_⟩
  · simpa [Manifold.halfLineMk] using hε
  · simpa [Manifold.halfLineMk] using hδ

/-- Diagram (2.16) of the source: two bordisms are equivalent exactly when some
orientation-preserving diffeomorphism between them commutes with the inclusions of the two ends.
Beyond their values on the boundary, the collars do not matter. -/
theorem equiv_iff_exists_boundary :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧
      (∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) = W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) :=
  BordismB.equiv_iff_exists_boundary

/-- Equivalence of bordisms is an equivalence relation. -/
theorem equivalence_equiv : Equivalence (BordismB.Equiv : BordismB M N → BordismB M N → Prop) :=
  BordismB.equiv_equivalence M N

/-- Gluing the cylinder over `M` to the incoming end of a bordism out of `M` gives an equivalent
bordism, on another manifold. -/
theorem glue_cylinder_equiv (W : BordismB M N) : (glue (cylinder M) W).Equiv W :=
  (isGluing_glue (cylinder M) W).equiv_of_cylinder_left

/-- The smooth structure of a gluing is unique up to equivalence: every gluing of two bordisms
is equivalent to the glued bordism. -/
theorem equiv_glue_of_isGluing {P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) : X.Equiv (glue W₁ W₂) :=
  h.equiv (isGluing_glue W₁ W₂)

/-- The cylinder of a diffeomorphism is invertible up to equivalence: glued to the cylinder of
the inverse diffeomorphism it gives a bordism equivalent to the cylinder over `M`. -/
theorem glue_ofDiffeo_symm_equiv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f)
    (hf' : N.orientation.Preserves M.orientation f.symm) :
    (glue (ofDiffeo f hf) (ofDiffeo f.symm hf')).Equiv (cylinder M) := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_ofDiffeo_symm f hf hf'
  exact (isGluing_glue _ _).equiv hj

/-! ### Examples -/

/-- The positive and the negative point are the two orientations of the one-point space: no map
from the one to the other preserves orientation. -/
theorem not_preserves_point_negPoint (f : point.carrier → negPoint.carrier) :
    ¬ point.orientation.Preserves negPoint.orientation f := by
  intro h
  rw [Manifold.Orientation.preserves_iff] at h
  obtain ⟨A, -, hA⟩ := h (0 : EuclideanSpace ℝ (Fin 0))
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  have h1 : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))
      (show EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 0) from A)
      (point.orientation.toFun (0 : EuclideanSpace ℝ (Fin 0))) =
        point.orientation.toFun (0 : EuclideanSpace ℝ (Fin 0)) :=
    _root_.Orientation.map_of_isEmpty _ _ _
  have h2 : point.orientation.toFun (0 : EuclideanSpace ℝ (Fin 0)) =
      -point.orientation.toFun (0 : EuclideanSpace ℝ (Fin 0)) := h1.symm.trans hA
  exact Module.Ray.ne_neg_self _ h2

/-- An orientation of the one-point manifold is a choice of sign: it is the orientation of the
positive point or that of the negative point. -/
theorem orientation_eq_point_or_negPoint
    (o : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) :
    o = point.orientation ∨ o = negPoint.orientation :=
  Manifold.Orientation.eq_or_eq_neg o point.orientation

/-- The unit sphere of `ℝⁿ⁺¹` with its standard orientation is a closed oriented manifold of
dimension `n`; it has a point. -/
theorem nonempty_unitSphere (n : ℕ) : Nonempty (unitSphere n).carrier :=
  BordismB.nonempty_unitSphere n

/-- The sphere of dimension zero, two points, is not connected. -/
theorem not_connectedSpace_unitSphere_zero : ¬ ConnectedSpace (unitSphere 0).carrier :=
  BordismB.not_connectedSpace_unitSphere_zero

/-- The spheres of positive dimension are connected. -/
theorem connectedSpace_unitSphere (n : ℕ) : ConnectedSpace (unitSphere (n + 1)).carrier :=
  BordismB.connectedSpace_unitSphere n

/-- The spheres of positive dimension are infinite, unlike a closed manifold of dimension
zero. -/
theorem infinite_unitSphere (n : ℕ) : Infinite (unitSphere (n + 1)).carrier :=
  BordismB.infinite_unitSphere n

/-- The incoming end of the interval is its end point `0`. -/
theorem coe_interval_inCollar_zero (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.inCollar (Manifold.halfLineMk 0, x)) : ℝ) = 0 := by
  rw [coe_interval_inCollar, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  simp

/-- The outgoing end of the interval is its end point `1`. -/
theorem coe_interval_outCollar_zero (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.outCollar (Manifold.halfLineMk 0, x)) : ℝ) = 1 := by
  rw [coe_interval_outCollar, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  simp

/-- The incoming collar of the interval moves away from `0` and never reaches the middle: at
half-line coordinate `t` it is at `t / (1 + 2 t) < 1 / 2`. -/
theorem coe_interval_inCollar_lt (p : EuclideanHalfSpace 1 × point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.inCollar p) : ℝ) < 1 / 2 := by
  rw [coe_interval_inCollar]
  have ht : 0 ≤ Manifold.halfLineCoord p.1 := p.1.2
  rw [div_lt_div_iff₀ (by linarith) two_pos]
  linarith

/-- The outgoing collar of the interval stays in the other half: at half-line coordinate `t` it
is at `1 - t / (1 + 2 t) > 1 / 2`. -/
theorem coe_interval_outCollar_gt (p : EuclideanHalfSpace 1 × point.carrier) :
    1 / 2 < ((show Set.Icc (0 : ℝ) 1 from interval.outCollar p) : ℝ) := by
  rw [coe_interval_outCollar]
  have ht : 0 ≤ Manifold.halfLineCoord p.1 := p.1.2
  have h : Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    linarith
  linarith

/-- Two points of opposite signs bound an interval: the interval is also a bordism from the
empty manifold to the disjoint union of the positive and the negative point. -/
theorem nonempty_bordism_empty_point_sum_negPoint :
    Nonempty (BordismB (ClosedOrientedManifold.empty 0) (point.sum negPoint)) :=
  ⟨interval.bendIn⟩

/-- As a bordism from the empty manifold the interval has the end point `1` as the positive
point of its outgoing end and the end point `0` as the negative point. -/
theorem coe_bendIn_interval_outCollar_zero (x : EuclideanSpace ℝ (Fin 0)) :
    ((show Set.Icc (0 : ℝ) 1 from
        interval.bendIn.outCollar (Manifold.halfLineMk 0, Sum.inl x)) : ℝ) = 1 ∧
      ((show Set.Icc (0 : ℝ) 1 from
        interval.bendIn.outCollar (Manifold.halfLineMk 0, Sum.inr x)) : ℝ) = 0 :=
  ⟨coe_interval_outCollar_zero x, coe_interval_inCollar_zero x⟩

/-- The interval run backwards, with the opposite orientation and its two collars exchanged, is
equivalent to the interval: the flip `s ↦ 1 - s` is an orientation-preserving diffeomorphism
from the one to the other which carries the collars to the collars. -/
theorem flippedInterval_equiv_interval : flippedInterval.Equiv interval :=
  BordismB.flippedInterval_equiv_interval

/-- One manifold with two collars that agree only near the boundary: the interval is equivalent
to the interval whose incoming collar is squeezed away from the boundary, by the identity. -/
theorem interval_equiv_squeezedInterval : interval.Equiv squeezedInterval :=
  BordismB.interval_equiv_squeezedInterval

/-- The equivalence of the interval with its squeezed copy asks less than agreement on the whole
collars: no continuous map between the two carries the whole incoming collar to the whole
incoming collar and the whole outgoing collar to the whole outgoing collar. -/
theorem not_exists_continuous_interval_squeezedInterval :
    ¬ ∃ χ : interval.carrier → squeezedInterval.carrier, Continuous χ ∧
      (∀ p, χ (interval.inCollar p) = squeezedInterval.inCollar p) ∧
      ∀ q, χ (interval.outCollar q) = squeezedInterval.outCollar q :=
  BordismB.not_exists_continuous_interval_squeezedInterval

/-- Two intervals glued end to end are equivalent to the interval. -/
theorem glue_cylinder_interval_equiv : (glue (cylinder point) interval).Equiv interval :=
  glue_cylinder_equiv interval

/-- Equivalence asks less than agreement on the whole collars: two intervals glued end to end
are equivalent to the interval, but no bijection between the two carries the whole collars of
the one to the collars of the other. -/
theorem not_exists_equiv_comm_collars :
    ¬ ∃ ψ : (glue (cylinder point) interval).carrier ≃ interval.carrier,
      (∀ p, ψ ((glue (cylinder point) interval).inCollar p) = interval.inCollar p) ∧
        ∀ q, ψ ((glue (cylinder point) interval).outCollar q) = interval.outCollar q := by
  rintro ⟨ψ, hin, hout⟩
  let a : ℝ → (glue (cylinder point) interval).carrier := fun t =>
    glueInl (cylinder point) interval
      ((cylinder point).outCollar (Manifold.halfLineMk t, (0 : EuclideanSpace ℝ (Fin 0))))
  have key : ∀ t : ℝ, ((show Set.Icc (0 : ℝ) 1 from ψ (a t)) : ℝ) = 1 / 2 := by
    intro t
    have h1 : (show Set.Icc (0 : ℝ) 1 from ψ (a t)) ∉ range intervalInCollar := by
      rintro ⟨p, hp⟩
      have hp' : ψ ((glue (cylinder point) interval).inCollar p) = ψ (a t) := (hin p).trans hp
      exact (cylinder point).inCollar_ne_outCollar p _
        (injective_glueInl _ _ (ψ.injective hp'))
    have h2 : (show Set.Icc (0 : ℝ) 1 from ψ (a t)) ∉ range intervalOutCollar := by
      rintro ⟨q, hq⟩
      have hq' : ψ ((glue (cylinder point) interval).outCollar q) = ψ (a t) := (hout q).trans hq
      obtain ⟨y, -, hy⟩ := (glueInl_eq_glueInr_iff _ _ _ _).1 (ψ.injective hq').symm
      exact interval.inCollar_ne_outCollar _ _ hy.symm
    rw [range_intervalInCollar] at h1
    rw [range_intervalOutCollar] at h2
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  have h12 : a 1 = a 2 := ψ.injective (Subtype.ext ((key 1).trans (key 2).symm))
  have h := congrArg (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
    Manifold.halfLineCoord p.1) ((cylinder point).injective_outCollar (injective_glueInl _ _ h12))
  simp only [Manifold.halfLineCoord_mk_of_nonneg zero_le_one,
    Manifold.halfLineCoord_mk_of_nonneg zero_le_two] at h
  norm_num at h

/-- The cylinder of an orientation-preserving diffeomorphism `f : M ≃ N`, read in the product
`[0, 1] × M`: the incoming end is `{0} × M`, and the outgoing end is `{1} × M`, which `N`
parametrises through `f`. -/
theorem ofDiffeo_ends (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (∀ x : M.carrier,
      ((cylinderDiffeomorph M ((ofDiffeo f hf).inCollar (Manifold.halfLineMk 0, x))).1 : ℝ) = 0 ∧
        (cylinderDiffeomorph M ((ofDiffeo f hf).inCollar (Manifold.halfLineMk 0, x))).2 = x) ∧
    ∀ y : N.carrier,
      ((cylinderDiffeomorph M ((ofDiffeo f hf).outCollar (Manifold.halfLineMk 0, y))).1 : ℝ) = 1 ∧
        (cylinderDiffeomorph M ((ofDiffeo f hf).outCollar (Manifold.halfLineMk 0, y))).2 =
          f.symm y := by
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨fun x => ⟨?_, rfl⟩, fun y => ⟨?_, rfl⟩⟩
  · exact (cylinderInCollar_fst_eq_zero_iff (X := M.carrier) (Manifold.halfLineMk 0, x)).2 h0
  · exact (cylinderOutCollar_fst_eq_one_iff (X := M.carrier)
      (Manifold.halfLineMk 0, f.symm y)).2 h0

/-- A closed manifold is a bordism from the empty manifold to itself: the sphere of dimension
`k + 1` is one, with a point and without boundary. -/
theorem boundary_sphere (k : ℕ) :
    Nonempty (sphere k).carrier ∧ (𝓡∂ (k + 1)).boundary (sphere k).carrier = ∅ :=
  ⟨inferInstance, (boundary_eq_empty_iff (sphere k)).2 ⟨inferInstance, inferInstance⟩⟩

/-- The sphere is not equivalent to the bordism without points between the same empty ends. -/
theorem not_equiv_emptyBordism_sphere (k : ℕ) :
    ¬ (emptyBordism (ClosedOrientedManifold.empty k) (ClosedOrientedManifold.empty k)).Equiv
      (sphere k) :=
  not_emptyBordism_equiv_sphere k

/-- The disjoint union of bordisms is a bordism: two disjoint intervals, from two positive
points to two positive points, are the disjoint union of the interval with itself. -/
theorem twoIntervals_eq_sum : twoIntervals = interval.sum interval :=
  rfl

/-- The straight and the crossed pair of intervals are not equivalent bordisms, although they
are the same oriented manifold with the same incoming collar: the diffeomorphism of an
equivalence has to respect the outgoing ends as well. -/
theorem not_equiv_twoIntervals_crossedIntervals : ¬ twoIntervals.Equiv crossedIntervals :=
  BordismB.not_equiv_twoIntervals_crossedIntervals

/-- Equivalence sees the orientation: the lens space `L(4, 1)` with its two orientations gives two
bordisms from the empty surface to itself that are diffeomorphic and not equivalent. -/
theorem exists_diffeomorph_not_equiv :
    ∃ W W' : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2),
      Nonempty (W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) ∧ ¬ W.Equiv W' :=
  BordismB.exists_diffeomorph_not_equiv

/-- Every point of a closed oriented manifold of dimension zero has a sign, `1` or `-1`. -/
theorem pointSign_eq_one_or (M : ClosedOrientedManifold 0) (x : M.carrier) :
    pointSign M x = 1 ∨ pointSign M x = -1 :=
  BordismB.pointSign_eq_one_or M x

/-- The positive point counts `1`. -/
theorem signedCount_point : signedCount point = 1 :=
  BordismB.signedCount_point

/-- The negative point counts `-1`. -/
theorem signedCount_negPoint : signedCount negPoint = -1 :=
  BordismB.signedCount_negPoint

/-- The empty manifold counts `0`. -/
theorem signedCount_empty : signedCount (ClosedOrientedManifold.empty 0) = 0 :=
  haveI : IsEmpty (ClosedOrientedManifold.empty 0).carrier := inferInstanceAs (IsEmpty Empty)
  BordismB.signedCount_of_isEmpty _

/-- The signed count is additive on disjoint unions. -/
theorem signedCount_sum (M N : ClosedOrientedManifold 0) :
    signedCount (M.sum N) = signedCount M + signedCount N :=
  BordismB.signedCount_sum M N

/-- Reversing the orientation negates the signed count. -/
theorem signedCount_reverse (M : ClosedOrientedManifold 0) :
    signedCount M.reverse = -signedCount M :=
  BordismB.signedCount_neg M

/-- The signed count is invariant under orientation-preserving diffeomorphisms (in dimension
zero, bijections). -/
theorem signedCount_eq_of_preserves {M N : ClosedOrientedManifold 0} (f : M.carrier ≃ N.carrier)
    (h : M.orientation.Preserves N.orientation f) : signedCount M = signedCount N :=
  BordismB.signedCount_eq_of_preserves f h

/-- Two points of opposite signs, the boundary of the interval, count `0`. -/
theorem signedCount_point_sum_negPoint : signedCount (point.sum negPoint) = 0 := by
  rw [signedCount_sum, signedCount_point, signedCount_negPoint]
  norm_num

/-- Two positive points count `2`. -/
theorem signedCount_twoPoints : signedCount twoPoints = 2 := by
  have h : twoPoints = point.sum point := rfl
  rw [h, signedCount_sum, signedCount_point]
  norm_num

/-- The sphere of dimension zero consists of a positive and a negative point and counts `0`. -/
theorem signedCount_unitSphere_zero : signedCount (unitSphere 0) = 0 :=
  BordismB.signedCount_unitSphere_zero

/-- Every integer is a signed count: the map from closed oriented manifolds of dimension zero to
the integers is onto. -/
theorem exists_signedCount_eq (n : ℤ) : ∃ M : ClosedOrientedManifold 0, signedCount M = n :=
  BordismB.exists_signedCount_eq n

/-- Closed oriented manifolds of dimension zero with the same signed count are bordant. -/
theorem nonempty_bordism_of_signedCount_eq {M N : ClosedOrientedManifold 0}
    (h : signedCount M = signedCount N) : Nonempty (BordismB M N) :=
  BordismB.nonempty_bordism_of_signedCount_eq h

/-- A finite set of oriented points with signed count zero bounds: it is the incoming end of a
bordism to the empty manifold. -/
theorem nonempty_bordism_empty_of_signedCount_eq_zero {M : ClosedOrientedManifold 0}
    (h : signedCount M = 0) : Nonempty (BordismB M (ClosedOrientedManifold.empty 0)) :=
  nonempty_bordism_of_signedCount_eq (h.trans signedCount_empty.symm)

/-- The sphere of dimension zero bounds. -/
theorem nonempty_bordism_unitSphere_zero_empty :
    Nonempty (BordismB (unitSphere 0) (ClosedOrientedManifold.empty 0)) :=
  nonempty_bordism_empty_of_signedCount_eq_zero signedCount_unitSphere_zero

/-- The signed count is a bordism invariant: the two ends of a bordism between finite sets of
oriented points have the same signed count.  A compact oriented manifold of dimension one has as
many boundary points where the orientation points inwards as boundary points where it points
outwards. -/
theorem signedCount_eq_of_bordism {M N : ClosedOrientedManifold 0} (W : BordismB M N) :
    signedCount M = signedCount N :=
  BordismB.signedCount_eq_of_bordism W

/-- Two finite sets of oriented points are bordant if and only if they have the same signed
count: with `exists_signedCount_eq`, the oriented bordism classes of dimension zero are the
integers. -/
theorem nonempty_bordism_iff_signedCount_eq {M N : ClosedOrientedManifold 0} :
    Nonempty (BordismB M N) ↔ signedCount M = signedCount N :=
  ⟨fun ⟨W⟩ => signedCount_eq_of_bordism W, nonempty_bordism_of_signedCount_eq⟩

/-- The positive point does not bound: there is no bordism from the empty manifold to it. -/
theorem isEmpty_bordism_empty_point :
    IsEmpty (BordismB (ClosedOrientedManifold.empty 0) point) :=
  ⟨fun W => by
    have h := signedCount_eq_of_bordism W
    rw [signedCount_empty, signedCount_point] at h
    exact absurd h (by norm_num)⟩

/-- The positive point and the negative point are not bordant: no bordism can have the wrong
orientation at one of its ends. -/
theorem isEmpty_bordism_point_negPoint : IsEmpty (BordismB point negPoint) :=
  ⟨fun W => by
    have h := signedCount_eq_of_bordism W
    rw [signedCount_point, signedCount_negPoint] at h
    exact absurd h (by norm_num)⟩

/-- Two positive points are not bordant to one positive point. -/
theorem isEmpty_bordism_twoPoints_point : IsEmpty (BordismB twoPoints point) :=
  ⟨fun W => by
    have h := signedCount_eq_of_bordism W
    rw [signedCount_twoPoints, signedCount_point] at h
    exact absurd h (by norm_num)⟩

/-- Forgetting the orientation, a closed oriented manifold is a closed manifold in the sense of
Mathlib's bordism theory: with the map to the one-point space it is a singular manifold on the
point, with the same underlying manifold. -/
theorem toPUnit_M {m : ℕ} (M : ClosedOrientedManifold m) :
    (SingularManifold.toPUnit (k := ∞) M.carrier (𝓡 m)).M = M.carrier :=
  rfl

/-- The disjoint union of closed oriented manifolds is, after forgetting the orientations, the
disjoint union of singular manifolds of Mathlib. -/
theorem toPUnit_sum_M {m : ℕ} (M N : ClosedOrientedManifold m) :
    ((SingularManifold.toPUnit (k := ∞) M.carrier (𝓡 m)).sum
      (SingularManifold.toPUnit N.carrier (𝓡 m))).M = (M.sum N).carrier :=
  rfl

/-! ### Smooth, not analytic -/

/-- A function that vanishes on the negative half of the line, smooth and not analytic. -/
theorem not_analyticAt_expNegInvGlue : ¬ AnalyticAt ℝ expNegInvGlue 0 := fun h => by
  rcases h.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · obtain ⟨x, hx, hx0⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact (expNegInvGlue.pos_of_pos hx0).ne' hx
  · obtain ⟨x, hx, hx0⟩ := ((h0.filter_mono (nhdsLT_le_nhdsNE 0)).and
      (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
    exact hx (expNegInvGlue.zero_of_nonpos (le_of_lt hx0))

/-- The plane, sheared by a smooth function of the first coordinate that is not analytic. -/
noncomputable def shear : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun v := v + expNegInvGlue (v 0) • EuclideanSpace.single 1 1
  invFun v := v - expNegInvGlue (v 0) • EuclideanSpace.single 1 1
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := by
    have := (expNegInvGlue.contDiff (n := 0)).continuous
    fun_prop
  continuous_invFun := by
    have := (expNegInvGlue.contDiff (n := 0)).continuous
    fun_prop

theorem shear_mem_contDiffGroupoid :
    shear.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 2) := by
  have hp : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => expNegInvGlue (v 0) :=
    expNegInvGlue.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h : ContDiff ℝ ∞ shear := contDiff_id.add (hp.smul contDiff_const)
  have h' : ContDiff ℝ ∞ shear.symm := contDiff_id.sub (hp.smul contDiff_const)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, mfld_simps]
  exact ⟨h.contDiffOn, h'.contDiffOn⟩

/-- The points of a manifold, to carry all its smooth charts. -/
def Recharted (M : ClosedOrientedManifold m) : Type := M.carrier

namespace Recharted

variable (M : ClosedOrientedManifold m)

instance : TopologicalSpace (Recharted M) := M.topologicalSpace

instance : T2Space (Recharted M) := M.t2Space

instance : CompactSpace (Recharted M) := M.compactSpace

/-- All smooth charts of `M`, with the same preferred ones. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin m)) (Recharted M) where
  atlas := IsManifold.maximalAtlas (𝓡 m) ∞ M.carrier
  chartAt := M.chartedSpace.chartAt
  mem_chart_source := M.chartedSpace.mem_chart_source
  chart_mem_atlas := IsManifold.chart_mem_maximalAtlas (M := M.carrier)

instance : IsManifold (𝓡 m) ∞ (Recharted M) where
  compatible he he' := IsManifold.compatible_of_mem_maximalAtlas (M := M.carrier) he he'

end Recharted

/-- The manifold `M` with all its smooth charts. -/
def recharted (M : ClosedOrientedManifold m) : ClosedOrientedManifold m where
  carrier := Recharted M
  orientation :=
    { toFun := fun x => M.orientation.toFun x
      locally_const := M.orientation.locally_const }

theorem shear_notMem_contDiffGroupoid :
    shear.toOpenPartialHomeomorph ∉ contDiffGroupoid ω (𝓡 2) := by
  intro h
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simp only [contDiffPregroupoid, mfld_simps, contDiffOn_univ] at h
  have hline : ContDiff ℝ ω
      fun t : ℝ => (t • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_id.smul contDiff_const
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (h.1.comp hline)
  refine not_analyticAt_expNegInvGlue ?_
  convert hp.contDiffAt.analyticAt (x := 0) using 1
  ext t
  simp [shear]

/-- A smooth chart may be sheared. -/
theorem trans_shear_mem_maximalAtlas {M : ClosedOrientedManifold 2}
    {c : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 2))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M.carrier) :
    c ≫ₕ shear.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M.carrier := by
  intro e he
  have he' := IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) he
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ (𝓡 2)).trans
      ((contDiffGroupoid ∞ (𝓡 2)).symm shear_mem_contDiffGroupoid)
      (IsManifold.compatible_of_mem_maximalAtlas hc he')
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ (𝓡 2)).trans (IsManifold.compatible_of_mem_maximalAtlas he' hc)
      shear_mem_contDiffGroupoid

/-- **The sphere with all its smooth charts** is a closed manifold, and these charts are not
analytically compatible. -/
theorem not_isManifold_recharted_unitSphere :
    ¬ IsManifold (𝓡 2) ω (recharted (unitSphere 2)).carrier := by
  intro h
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (nonempty_unitSphere 2).some
  have hc : c.target = univ :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
    stereographic'_target (E := EuclideanSpace ℝ (Fin (2 + 1))) _
  have hm : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (unitSphere 2).carrier :=
    IsManifold.chart_mem_maximalAtlas _
  have h1 : c.symm ≫ₕ (c ≫ₕ shear.toOpenPartialHomeomorph) ∈ contDiffGroupoid ω (𝓡 2) :=
    h.compatible hm (trans_shear_mem_maximalAtlas hm)
  refine shear_notMem_contDiffGroupoid ((contDiffGroupoid ω (𝓡 2)).mem_of_eqOnSource h1 ?_)
  refine ⟨?_, fun v _ => ?_⟩
  · ext v
    simp [hc]
  · simp [hc]

/-- A space with analytic charts over the half-space has analytic charts over the plane. -/
theorem isManifold_of_overHalfSpace {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (h : IsManifold (𝓡∂ 2) ω (Manifold.OverHalfSpace 2 M)) : IsManifold (𝓡 2) ω M := by
  set ψ := EuclideanHalfSpace.expChart 2
  have hs (v) : v ∈ ψ.source := mem_univ v
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have hF := contMDiffOn_of_mem_contDiffGroupoid (h.compatible (e := e ≫ₕ ψ) (e' := e' ≫ₕ ψ)
    ⟨e, he, rfl⟩ ⟨e', he', rfl⟩)
  have hψ : ContMDiffOn (𝓡 2) (𝓡∂ 2) ω ψ (e.symm ≫ₕ e').source :=
    (Manifold.contMDiffOn_expChart 2 ω).mono fun v _ => hs v
  have hm : MapsTo ψ (e.symm ≫ₕ e').source ((e ≫ₕ ψ).symm ≫ₕ e' ≫ₕ ψ).source := by
    intro v hv
    simp only [mfld_simps] at hv ⊢
    simp [hs, hv]
  have hg := (Manifold.contMDiffOn_expChart_symm 2 ω).comp (hF.comp hψ hm) fun v _ => ?_
  · simp only [mfld_simps]
    rw [← contMDiffOn_iff_contDiffOn]
    refine hg.congr fun v hv => ?_
    show e' (e.symm v) = ψ.symm (ψ (e' (e.symm (ψ.symm (ψ v)))))
    rw [ψ.left_inv (hs _), ψ.left_inv (hs _)]
  · exact ψ.map_source (hs _)

/-- Closed manifolds need not be analytic. -/
theorem exists_not_isManifold_analytic :
    ∃ M : ClosedOrientedManifold 2, ¬ IsManifold (𝓡 2) ω M.carrier :=
  ⟨_, not_isManifold_recharted_unitSphere⟩

/-- Bordisms need not be analytic: the same sphere, as a bordism between empty manifolds. -/
theorem exists_bordism_not_isManifold_analytic :
    ∃ (M N : ClosedOrientedManifold 1) (W : BordismB M N), ¬ IsManifold (𝓡∂ 2) ω W.carrier :=
  ⟨ClosedOrientedManifold.empty 1, ClosedOrientedManifold.empty 1,
    ofClosed (Manifold.OverHalfSpace 2 (recharted (unitSphere 2)).carrier)
      (Manifold.OverHalfSpace.orientation 2 (recharted (unitSphere 2)).orientation),
    fun h => not_isManifold_recharted_unitSphere (isManifold_of_overHalfSpace h)⟩

/-- Collars need not be analytic: the squeezed collar of the interval agrees with the collar
`t ↦ t / (1 + 2 t)` for small `t` and not for all. -/
theorem exists_not_isLocalDiffeomorph_analytic :
    ∃ (M N : ClosedOrientedManifold 0) (W : BordismB M N),
      ¬ IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ (0 + 1)) ω W.inCollar := by
  refine ⟨point, point, squeezedInterval, fun h => ?_⟩
  have hp : ContMDiff 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 0)) ω fun s : ℝ =>
      ((Manifold.halfLineMk (Real.exp s), 0) : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :=
    (Manifold.contMDiff_halfLineMk_comp Real.contDiff_exp.contMDiff
      fun s => (Real.exp_pos s).le).prodMk contMDiff_const
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ω fun s : ℝ =>
      (intervalSqueezedCollar (Manifold.halfLineMk (Real.exp s), 0) : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (h.contMDiff.comp hp)
  have hg : ContDiff ℝ ω fun s : ℝ => Real.exp s / (1 + 2 * Real.exp s) :=
    Real.contDiff_exp.div (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))
      fun s => by positivity
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := -7)
    (fun s _ => (contMDiff_iff_contDiff.1 hc).contDiffAt.analyticAt)
    (fun s _ => hg.contDiffAt.analyticAt) <| by
      filter_upwards [Iio_mem_nhds (show (-7 : ℝ) < -6 by norm_num)] with s hs
      have h6 : Real.exp s ≤ 1 / 6 := by
        rw [← neg_neg s, Real.exp_neg, ← one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        linarith [Real.add_one_le_exp (-s), mem_Iio.1 hs]
      rw [intervalSqueezedCollar_of_le (by
        rwa [Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos s).le]), coe_intervalInCollar,
        Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos s).le]
      rfl
  have h0 := congrFun heq 0
  have := coe_intervalSqueezedCollar_lt (Manifold.halfLineMk (Real.exp 0), 0)
  rw [h0] at this
  norm_num at this

end BordismB.BasicSanity

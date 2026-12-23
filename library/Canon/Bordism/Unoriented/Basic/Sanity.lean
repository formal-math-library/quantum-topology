/-
Tests for closed manifolds, collared bordisms and their equivalence, without orientations.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Bordism.Unoriented.Bend
import Canon.Bordism.Unoriented.Cylinder
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Glue
import Canon.Bordism.Unoriented.Witnesses.Elbow
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.NonOrientable
import Canon.Bordism.Unoriented.Witnesses.TwoIntervals
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.TwoIntervals
import Canon.Manifold.CollaredBordism.Sanity
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.Bordism.Unoriented.CollarUnique
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.Unoriented.Equiv
import Canon.Lemmas.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.Unoriented.GluingAssoc
import Canon.Lemmas.Bordism.Unoriented.GluingCongr
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Bordism.Unoriented.MeetingCollars
import Canon.Lemmas.Bordism.Unoriented.ShrinkCollars
import Canon.Lemmas.Supplements.Bordism.BoundaryCollar
import Canon.Lemmas.Manifold.CollarEmbedding
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Topology.DoubledPoint
import Mathlib.Geometry.Manifold.Bordism

/-!
# Tests for `Canon.Bordism.Unoriented.Basic`

Closed manifolds: in dimension zero they are finite discrete spaces, and two of them are
diffeomorphic exactly when they have the same number of points; they have no boundary, and their
changes of charts are smooth; a Euclidean space of positive dimension is not one, nor is the
interval, nor a space with a doubled point that is not isolated; the torus and the empty set are, in
every dimension, and the disjoint union is unital, associative and symmetric up to diffeomorphism;
every closed oriented manifold is one, with the same points; a closed manifold is a singular
manifold on the one-point space, in the sense of Mathlib's bordism theory.

Bordisms: the collars are smooth open embeddings with disjoint images, neither of them onto;
together they are one collar of the boundary, an open embedding of `[0, ∞) × (M ⊔ N)`, and every
such collar of a compact manifold is that of a bordism; the boundary values of the collars identify
`M ⊔ N` with the boundary, and every identification of the boundary of a compact manifold with `M ⊔
N` comes from a bordism, unique up to equivalence; two collars of the ends which meet away from the
boundary also give a bordism, equal to them near the boundary and unique up to equivalence; in unit
time the collars are a `Manifold.BoundaryCollar`, and every such collar of a compact manifold gives
a bordism; a collar point lies on the boundary exactly at half-line coordinate `0`; the boundary is
the disjoint union of the two ends, empty exactly when both ends are; the inclusions of the ends are
smooth; every bordism can be read backwards, on the same manifold with its collars exchanged; the
disjoint union of two bordisms has the collars of its summands; a bordism is also a bordism from the
empty manifold to its whole boundary; a collar alone, which is not compact, is not a bordism, nor is
a circle with two origins; every oriented bordism is one, with the same manifold and collars; every
bordism is a collared bordism in the sense of `Manifold.IsCollaredBordism`, whose two collars are
chosen end by end, and every such collared bordism gives one, with the same collars near the
boundary, unique up to equivalence.

Bordisms whose collars may meet, `BordismB M N false`: the collars are open embeddings, and only the
ends have to be disjoint; every pair of collars of the ends is that of such a bordism; with the
collars shortened it is a bordism with disjoint collars, to which it is equivalent, so that both
kinds have the same classes; they are exactly the collared bordisms of `Manifold.IsCollaredBordism`,
with the same manifold and the same collars; on the interval there is one whose collars do meet.

Equivalence of bordisms: it is an equivalence relation, and an equivalence gives a homeomorphism
that commutes with the inclusions of the ends; conversely a diffeomorphism that commutes with the
inclusions of the ends gives an equivalence, so that the collars only matter through their values on
the boundary; gluing a cylinder to either end of a bordism gives an equivalent bordism; any two
gluings of the same bordisms are equivalent; gluing equivalent bordisms gives equivalent bordisms,
and gluing is associative up to equivalence; disjoint unions respect equivalence, gluing and
cylinders; the cylinders of a diffeomorphism and of its inverse glue to a bordism equivalent to the
cylinder; equivalent oriented bordisms stay equivalent.

Examples: the point, the closed manifold under both oriented points, and the unit spheres, closed
manifolds of every dimension and regular level sets of the squared norm; the interval, a bordism
from the point to itself whose collars start at the end points `0` and `1`, also a bordism from two
points to the empty manifold, which no oriented bordism from two positive points gives; the interval
run backwards and the interval with a squeezed collar, both equivalent to the interval, although no
continuous map matches the whole collars of the latter; overlapping collars of the two end points,
which again give the interval; two intervals glued end to end, equivalent to the interval although
no bijection matches the whole collars; the cylinder of a diffeomorphism `f : M ≃ N`, with `M` at
`{0} × M` and `N` at `{1} × M` through `f`; the sphere, a closed manifold, as a bordism from the
empty manifold to itself, not equivalent to the empty bordism; the straight and the crossed pair of
intervals, which are the same manifold with the same incoming collar and are not equivalent; the
Klein bottle, a bordism from the empty manifold to itself which is equivalent to no bordism with an
orientation.
-/

namespace Unoriented

namespace BordismB.BasicSanity

open scoped Manifold ContDiff Topology
open Module Set

variable {m : ℕ}

/-! ### Closed manifolds -/

/-- A closed manifold of dimension zero is a discrete space. -/
theorem discreteTopology_of_dim_zero (M : ClosedManifold 0) : DiscreteTopology M.carrier := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have h : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source _ x, fun y hy => ?_⟩
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
      (Subsingleton.elim _ _)
  rw [← h]
  exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source

/-- A closed manifold of dimension zero is a finite set of points. -/
theorem finite_of_dim_zero (M : ClosedManifold 0) : Finite M.carrier :=
  have := discreteTopology_of_dim_zero M
  finite_of_compact_of_discrete

/-- Closed manifolds of dimension zero carry no further structure than their points: two of them
are diffeomorphic exactly when they have the same number of points. -/
theorem nonempty_diffeomorph_iff_card_eq (M N : ClosedManifold 0) :
    Nonempty (M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ N.carrier) ↔ Nat.card M.carrier = Nat.card N.carrier := by
  have := finite_of_dim_zero M
  have := finite_of_dim_zero N
  have := discreteTopology_of_dim_zero M
  have := discreteTopology_of_dim_zero N
  constructor
  · rintro ⟨f⟩
    exact Nat.card_congr f.toEquiv
  · intro h
    obtain ⟨e⟩ := Finite.card_eq.1 h
    exact ⟨{ toEquiv := e
             contMDiff_toFun := contMDiff_of_discreteTopology
             contMDiff_invFun := contMDiff_of_discreteTopology }⟩

/-- The change between two charts of a closed manifold is smooth, together with its inverse. -/
theorem contDiffGroupoid_chart_change (M : ClosedManifold m)
    {e e' : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin m))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin m)) M.carrier)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin m)) M.carrier) :
    e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡 m) :=
  HasGroupoid.compatible he he'

/-- A closed manifold has no boundary. -/
theorem boundary_eq_empty (M : ClosedManifold m) : (𝓡 m).boundary M.carrier = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- Euclidean space of positive dimension is not (homeomorphic to) a closed manifold: it is not
compact. -/
theorem not_homeomorph_euclideanSpace (M : ClosedManifold m) (k : ℕ) :
    ¬ Nonempty (M.carrier ≃ₜ EuclideanSpace ℝ (Fin (k + 1))) := by
  rintro ⟨e⟩
  have : CompactSpace (EuclideanSpace ℝ (Fin (k + 1))) := e.compactSpace
  exact noncompact_univ (EuclideanSpace ℝ (Fin (k + 1))) isCompact_univ

/-- The interval is not (homeomorphic to) a closed manifold: it has end points. -/
theorem not_homeomorph_unitInterval (M : ClosedManifold 1) :
    ¬ Nonempty (M.carrier ≃ₜ unitInterval) := by
  rintro ⟨e⟩
  exact TopManifold.not_isClosedManifold_unitInterval
    ((TopManifold.IsClosedManifold.of_chartedSpace (n := 1) (X := M.carrier)).of_homeomorph e)

/-- The torus of every dimension is a closed manifold. -/
theorem exists_homeomorph_unitAddTorus (m : ℕ) :
    ∃ M : ClosedManifold m, Nonempty (M.carrier ≃ₜ UnitAddTorus (Fin m)) :=
  ⟨{ carrier := Manifold.FlatTorus m }, ⟨Homeomorph.refl _⟩⟩

/-- A space in which a point that is not isolated is doubled, such as the circle with two
origins, is not a closed manifold, compact and locally Euclidean as it may be. -/
theorem not_homeomorph_doubledPoint (M : ClosedManifold m) {T : Type} [TopologicalSpace T]
    [T1Space T] {N : T} (hN : ¬ IsOpen ({N} : Set T)) :
    ¬ Nonempty (M.carrier ≃ₜ DoubledPoint T N) := fun ⟨e⟩ =>
  DoubledPoint.not_t2Space hN e.t2Space

/-- Nor is such a space a bordism, with whatever ends. -/
theorem bordism_not_homeomorph_doubledPoint {M N : ClosedManifold m} (W : BordismB M N)
    {T : Type} [TopologicalSpace T] [T1Space T] {P : T} (hP : ¬ IsOpen ({P} : Set T)) :
    ¬ Nonempty (W.carrier ≃ₜ DoubledPoint T P) := fun ⟨e⟩ =>
  DoubledPoint.not_t2Space hP e.t2Space

/-- The empty set is a closed manifold of every dimension. -/
theorem isEmpty_empty (m : ℕ) : IsEmpty (ClosedManifold.empty m).carrier :=
  inferInstance

/-- The empty manifold is a unit for the disjoint union on the right: `M ⊔ ∅` and `M` are
diffeomorphic. -/
theorem exists_diffeomorph_sum_empty (M : ClosedManifold m) :
    ∃ f : (M.sum (ClosedManifold.empty m)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier,
      ∀ x, f (Sum.inl x) = x :=
  ⟨ClosedManifold.sumEmpty M, fun _ => rfl⟩

/-- The empty manifold is a unit for the disjoint union on the left. -/
theorem exists_diffeomorph_empty_sum (M : ClosedManifold m) :
    ∃ f : ((ClosedManifold.empty m).sum M).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier,
      ∀ x, f (Sum.inr x) = x :=
  ⟨ClosedManifold.emptySum M, fun _ => rfl⟩

/-- The disjoint union is symmetric: exchanging the two summands is a diffeomorphism from
`M ⊔ N` to `N ⊔ M`. -/
theorem exists_diffeomorph_sum_comm (M N : ClosedManifold m) :
    ∃ f : (M.sum N).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (N.sum M).carrier,
      (∀ x, f (Sum.inl x) = Sum.inr x) ∧ ∀ y, f (Sum.inr y) = Sum.inl y :=
  ⟨ClosedManifold.sumComm M N, fun _ => rfl, fun _ => rfl⟩

/-- The disjoint union is associative: rebracketing is a diffeomorphism from `(M ⊔ N) ⊔ P` to
`M ⊔ (N ⊔ P)`. -/
theorem exists_diffeomorph_sum_assoc (M N P : ClosedManifold m) :
    ∃ f : ((M.sum N).sum P).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.sum (N.sum P)).carrier,
      (∀ x, f (Sum.inl (Sum.inl x)) = Sum.inl x) ∧
        (∀ y, f (Sum.inl (Sum.inr y)) = Sum.inr (Sum.inl y)) ∧
        ∀ z, f (Sum.inr z) = Sum.inr (Sum.inr z) :=
  ⟨ClosedManifold.sumAssoc M N P, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Every closed oriented manifold is a closed manifold, with the same points. -/
theorem forget_carrier (M : _root_.BordismB.ClosedOrientedManifold m) :
    M.forget.carrier = M.carrier :=
  rfl

/-- A closed manifold is a closed manifold in the sense of Mathlib's bordism theory: with the
map to the one-point space it is a singular manifold on the point, with the same underlying
manifold. -/
theorem toPUnit_M (M : ClosedManifold m) :
    (SingularManifold.toPUnit (k := ∞) M.carrier (𝓡 m)).M = M.carrier :=
  rfl

/-- The disjoint union of closed manifolds is the disjoint union of singular manifolds of
Mathlib. -/
theorem toPUnit_sum_M (M N : ClosedManifold m) :
    ((SingularManifold.toPUnit (k := ∞) M.carrier (𝓡 m)).sum
      (SingularManifold.toPUnit N.carrier (𝓡 m))).M = (M.sum N).carrier :=
  rfl

/-! ### Bordisms -/

variable {M N : ClosedManifold m} (W : BordismB M N)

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

/-- The two collars are one collar of the boundary: together they embed `[0, ∞) × (M ⊔ N)` as an
open subset, and the points of coordinate `0` fill the boundary. -/
theorem isOpenEmbedding_elimCollar :
    Topology.IsOpenEmbedding (Manifold.elimCollar W.inCollar W.outCollar) ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (Manifold.elimCollar W.inCollar W.outCollar) ∧
      Manifold.elimCollar W.inCollar W.outCollar '' {p | p.1.1 0 = 0} =
        (𝓡∂ (m + 1)).boundary W.carrier := by
  have hl := Manifold.isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_inCollar
    W.isLocalDiffeomorph_outCollar
  refine ⟨.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (Manifold.injective_elimCollar W.injective_inCollar W.injective_outCollar
      (Set.disjoint_left.2 ?_)) hl.isOpenMap, hl, ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact W.inCollar_ne_outCollar p q hq.symm
  · exact (Manifold.image_elimCollar W.inCollar W.outCollar {t | t.1 0 = 0}).trans
      W.boundary_eq.symm

/-- Conversely every collar `C` of the boundary of a compact manifold `X`, the boundary being
identified with `M ⊔ N`, is the collar of a bordism from `M` to `N` on `X`. -/
theorem exists_of_collar_of_boundary (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (C : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → X)
    (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ C) (hCi : Function.Injective C)
    (hb : (𝓡∂ (m + 1)).boundary X = C '' {p | p.1.1 0 = 0}) :
    ∃ W : BordismB M N, ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      (∀ p, ψ (W.inCollar p) = C (p.1, Sum.inl p.2)) ∧
        ∀ p, ψ (W.outCollar p) = C (p.1, Sum.inr p.2) := by
  have hsum := isLocalDiffeomorph_sum_iff.1 fun q =>
    ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
      ∞).symm.isLocalDiffeomorph q).comp (𝓡∂ (m + 1)) X (hC _)
  let W : BordismB M N :=
    { carrier := X
      inCollar := C ∘ Prod.map id Sum.inl
      outCollar := C ∘ Prod.map id Sum.inr
      isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar hsum.1 hsum.2
      injective_collar := Manifold.injective_elimCollar
          (hCi.comp (Function.injective_id.prodMap Sum.inl_injective))
          (hCi.comp (Function.injective_id.prodMap Sum.inr_injective))
          (Set.disjoint_left.2 (by
            rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
            exact Sum.inr_ne_inl (Prod.mk.inj (hCi hq)).2))
      boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
          (by
            rw [hb]
            ext w
            constructor
            · rintro ⟨⟨t, x | y⟩, ht, rfl⟩
              · exact Or.inl ⟨(t, x), ht, rfl⟩
              · exact Or.inr ⟨(t, y), ht, rfl⟩
            · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
              · exact ⟨_, hp, rfl⟩
              · exact ⟨_, hp, rfl⟩) }
  exact ⟨W, Diffeomorph.refl _ X ∞, fun _ => rfl, fun _ => rfl⟩

/-- `c` and `d` are collars of `M` and of `N` in `X`, and the two ends are disjoint and make up the
boundary.  Away from the boundary the collars may meet. -/
structure AreCollars (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    (c : EuclideanHalfSpace 1 × M.carrier → X) (d : EuclideanHalfSpace 1 × N.carrier → X) :
    Prop where
  isLocalDiffeomorph_left : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c
  injective_left : Function.Injective c
  isLocalDiffeomorph_right : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ d
  injective_right : Function.Injective d
  ne : ∀ x y, c (Manifold.halfLineMk 0, x) ≠ d (Manifold.halfLineMk 0, y)
  boundary_eq : (𝓡∂ (m + 1)).boundary X = c '' {p | p.1.1 0 = 0} ∪ d '' {p | p.1.1 0 = 0}

/-- The map `φ` takes the two ends of `W` to `X` as `θ₀` and `θ₁` do. -/
def HasEnds {X : Type} (W : BordismB M N) (φ : W.carrier → X) (θ₀ : M.carrier → X)
    (θ₁ : N.carrier → X) : Prop :=
  (∀ x, φ (W.inCollar (Manifold.halfLineMk 0, x)) = θ₀ x) ∧
    ∀ y, φ (W.outCollar (Manifold.halfLineMk 0, y)) = θ₁ y

/-- Two collars of the ends which run into each other away from the boundary give a bordism with
the same collars near the boundary, and any two bordisms obtained from them so are equivalent:
asking for one collar of the whole boundary loses nothing. -/
theorem exists_eq_collars_near_boundary (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (c : EuclideanHalfSpace 1 × M.carrier → X) (d : EuclideanHalfSpace 1 × N.carrier → X)
    (h : AreCollars X c d) :
    ∃ W₀ : BordismB M N, ∃ ψ : W₀.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      (∃ ε : ℝ, 0 < ε ∧ (∀ p, p.1.1 0 < ε → ψ (W₀.inCollar p) = c p) ∧
        ∀ p, p.1.1 0 < ε → ψ (W₀.outCollar p) = d p) ∧
      ∀ (W₁ : BordismB M N) (φ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X),
        HasEnds W₁ φ (fun x => c (Manifold.halfLineMk 0, x))
          (fun y => d (Manifold.halfLineMk 0, y)) → W₁.Equiv W₀ := by
  obtain ⟨W₀, ψ, ε, hε, h1, h2⟩ := BordismB.exists_eq_collars_near_boundary h.1 h.2 h.3 h.4 h.5 h.6
  refine ⟨W₀, ψ, ⟨ε, hε, h1, h2⟩, fun W₁ φ ⟨hin, hout⟩ => ?_⟩
  have hz : ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0) < ε := by
    simpa [Manifold.halfLineMk] using hε
  exact BordismB.equiv_iff_exists_boundary.2 ⟨φ.trans ψ.symm,
    fun x => ψ.symm_apply_eq.2 ((hin x).trans (h1 (_, x) hz).symm),
    fun y => ψ.symm_apply_eq.2 ((hout y).trans (h2 (_, y) hz).symm)⟩

/-- The collars of a bordism are a smooth collar `∂W × [0, 1) → W` of its boundary in the sense of
`Manifold.BoundaryCollar`, the half line being run through in unit time. -/
theorem exists_boundaryCollar :
    ∃ C : Manifold.BoundaryCollar (𝓡∂ (m + 1)) W.carrier,
      ∀ (x : (𝓡∂ (m + 1)).boundary W.carrier) t,
        (∀ a, (x : W.carrier) = W.inCollar (Manifold.halfLineMk 0, a) →
          C.toFun (x, t) = W.inCollar (Manifold.halfLineMk (t / (1 - t)), a)) ∧
        ∀ b, (x : W.carrier) = W.outCollar (Manifold.halfLineMk 0, b) →
          C.toFun (x, t) = W.outCollar (Manifold.halfLineMk (t / (1 - t)), b) :=
  Supplements.exists_boundaryCollar W

/-- Conversely a compact manifold `X` with a smooth collar `C` of its boundary and an identification
`j` of `M ⊔ N` with the boundary is a bordism from `M` to `N` whose collars are `C`. -/
theorem exists_of_boundaryCollar (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (C : Manifold.BoundaryCollar (𝓡∂ (m + 1)) X) (j : M.carrier ⊕ N.carrier → X)
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hji : Function.Injective j)
    (hjd : ∀ z, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j z))
    (hb : Set.range j = (𝓡∂ (m + 1)).boundary X) :
    ∃ W₀ : BordismB M N, ∃ ψ : W₀.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      ∀ (x : (𝓡∂ (m + 1)).boundary X) (t : Set.Ico (0 : ℝ) 1) (s : EuclideanHalfSpace 1),
        (t : ℝ) = Manifold.halfLineCoord s / (1 + Manifold.halfLineCoord s) →
          (∀ a, (x : X) = j (Sum.inl a) → ψ (W₀.inCollar (s, a)) = C.toFun (x, t)) ∧
          ∀ b, (x : X) = j (Sum.inr b) → ψ (W₀.outCollar (s, b)) = C.toFun (x, t) :=
  Supplements.exists_bordism_of_boundaryCollar C hj hji hjd hb

/-- The bordisms of Carqueville and Runkel without orientation, compact manifolds `X` with an
identification `j` of `M ⊔ N` with the boundary, are the bordisms here up to equivalence: `j` is
the boundary value of the collars of some bordism on `X`, and any two such bordisms are
equivalent.  So which collars are chosen, and whether those of the two ends meet away from the
boundary, makes no difference to the classes. -/
theorem exists_of_boundary_identification (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (j : M.carrier ⊕ N.carrier → X) (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hji : Function.Injective j)
    (hjd : ∀ z, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j z))
    (hb : Set.range j = (𝓡∂ (m + 1)).boundary X) :
    ∃ W₀ : BordismB M N, ∃ ψ : W₀.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      HasEnds W₀ ψ (fun x => j (Sum.inl x)) (fun y => j (Sum.inr y)) ∧
      ∀ (W₁ : BordismB M N) (φ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X),
        HasEnds W₁ φ (fun x => j (Sum.inl x)) (fun y => j (Sum.inr y)) → W₁.Equiv W₀ := by
  obtain ⟨C, hC, hCi, hC0⟩ :=
    Manifold.exists_collar_of_embedding hj hji (fun z => hb.subset (Set.mem_range_self z)) hjd
  have hbC : (𝓡∂ (m + 1)).boundary X = C '' {p | p.1.1 0 = 0} := by
    rw [← hb]
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(Manifold.halfLineMk 0, z), by simp [Manifold.halfLineMk], hC0 z⟩
    · rintro ⟨⟨t, z⟩, ht, rfl⟩
      have ht0 : t = Manifold.halfLineMk 0 := by
        refine Subtype.ext ?_
        ext i
        fin_cases i
        simpa [Manifold.halfLineMk] using ht
      exact ⟨z, by rw [ht0, hC0]⟩
  obtain ⟨W₀, ψ, h1, h2⟩ := exists_of_collar_of_boundary X C hC hCi hbC
  have hin : ∀ x, ψ (W₀.inCollar (Manifold.halfLineMk 0, x)) = j (Sum.inl x) := fun x =>
    (h1 _).trans (hC0 _)
  have hout : ∀ y, ψ (W₀.outCollar (Manifold.halfLineMk 0, y)) = j (Sum.inr y) := fun y =>
    (h2 _).trans (hC0 _)
  refine ⟨W₀, ψ, ⟨hin, hout⟩, fun W₁ φ ⟨hφi, hφo⟩ => ?_⟩
  exact BordismB.equiv_iff_exists_boundary.2 ⟨φ.trans ψ.symm,
    fun x => ψ.symm_apply_eq.2 ((hφi x).trans (hin x).symm),
    fun y => ψ.symm_apply_eq.2 ((hφo y).trans (hout y).symm)⟩

/-- Conversely the boundary values of the collars of every bordism identify `M ⊔ N` with its
boundary: an injective immersion of `M ⊔ N` with image the whole boundary, equal to the incoming
collar on `M` and to the outgoing one on `N`.  So a bordism here has the identified boundary of
the sources, and `exists_of_boundary_identification` and `equiv_iff_exists_boundary` make this a
bijection on classes. -/
theorem exists_boundary_identification :
    ∃ j : M.carrier ⊕ N.carrier → W.carrier,
      ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j ∧ Function.Injective j ∧
        (∀ z, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j z)) ∧
        Set.range j = (𝓡∂ (m + 1)).boundary W.carrier ∧
        (∀ x, j (Sum.inl x) = W.inCollar (Manifold.halfLineMk 0, x)) ∧
        ∀ y, j (Sum.inr y) = W.outCollar (Manifold.halfLineMk 0, y) := by
  refine ⟨fun z => Manifold.elimCollar W.inCollar W.outCollar (Manifold.halfLineMk 0, z),
    W.isLocalDiffeomorph_collar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
    fun a b h => (Prod.mk.inj (W.injective_collar h)).2,
    fun z => Manifold.BordismMorseSanity.injective_mfderiv_slice W.isLocalDiffeomorph_collar _ z,
    ?_, fun _ => rfl, fun _ => rfl⟩
  rw [W.boundary_eq_image_collar]
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  · rintro ⟨⟨t, z⟩, ht, rfl⟩
    obtain rfl : t = Manifold.halfLineMk 0 := by
      refine Subtype.ext ?_
      ext i
      fin_cases i
      simpa [Manifold.halfLineMk] using ht
    exact ⟨z, rfl⟩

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

/-- Every bordism can be read backwards: the same manifold, with the collar of the outgoing end
as incoming collar and the collar of the incoming end as outgoing collar, is a bordism from `N`
to `M`.  Nothing else has to change, as there is no orientation to reverse. -/
theorem exists_reverse :
    ∃ (W' : BordismB N M) (ψ : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier),
      (∀ p, ψ (W'.inCollar p) = W.outCollar p) ∧ ∀ q, ψ (W'.outCollar q) = W.inCollar q :=
  ⟨W.mate, Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩

/-- The disjoint union of two bordisms is a bordism between the disjoint unions of their ends:
on each summand its collars are the collars of that summand. -/
theorem sum_collars {M' N' : ClosedManifold m} (W' : BordismB M' N') :
    (∀ t x, (W.sum W').inCollar (t, Sum.inl x) = Sum.inl (W.inCollar (t, x))) ∧
    (∀ t x, (W.sum W').inCollar (t, Sum.inr x) = Sum.inr (W'.inCollar (t, x))) ∧
    (∀ t y, (W.sum W').outCollar (t, Sum.inl y) = Sum.inl (W.outCollar (t, y))) ∧
    ∀ t y, (W.sum W').outCollar (t, Sum.inr y) = Sum.inr (W'.outCollar (t, y)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A manifold with boundary is a bordism from the empty manifold to its boundary: a bordism
from `M` to `N` is, with the same manifold, a bordism from the empty manifold to `N ⊔ M`, and
then the outgoing end is the whole boundary. -/
theorem boundary_eq_image_bendIn_outCollar :
    (𝓡∂ (m + 1)).boundary W.bendIn.carrier = W.bendIn.outCollar '' {p | p.1.1 0 = 0} := by
  have h := W.bendIn.boundary_eq
  rwa [Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _), Set.empty_union] at h

/-- A bordism is compact: the half line times a nonempty space, a collar without the rest, is
not (homeomorphic to) a bordism. -/
theorem not_homeomorph_halfLine_prod (X : Type) [TopologicalSpace X] [Nonempty X] :
    ¬ Nonempty (W.carrier ≃ₜ EuclideanHalfSpace 1 × X) := by
  rintro ⟨e⟩
  exact not_compactSpace_halfLine_prod X e.compactSpace

/-- Every oriented bordism is a bordism between the closed manifolds under its ends, with the
same points and the same two collars. -/
theorem forget_collars {M N : _root_.BordismB.ClosedOrientedManifold m} (W : _root_.BordismB M N) :
    W.forget.carrier = W.carrier ∧ W.forget.inCollar = W.inCollar ∧
      W.forget.outCollar = W.outCollar :=
  ⟨rfl, rfl, rfl⟩

/-! ### Equivalence of bordisms -/

variable {W} {W' : BordismB M N}

/-- Equivalent bordisms have homeomorphic underlying spaces, by a homeomorphism that commutes
with the inclusions of the two ends. -/
theorem exists_homeomorph_of_equiv (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₜ W'.carrier,
      (∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) = W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) := by
  obtain ⟨ψ, ⟨ε, hε, h1⟩, ⟨δ, hδ, h2⟩⟩ := h
  refine ⟨ψ.toHomeomorph, fun x => h1 _ ?_, fun y => h2 _ ?_⟩
  · simpa [Manifold.halfLineMk] using hε
  · simpa [Manifold.halfLineMk] using hδ

/-- Two bordisms are equivalent exactly when some diffeomorphism between them commutes with the
inclusions of the two ends: the diffeomorphism classes of bordisms with a parametrised boundary.
Beyond their values on the boundary, the collars do not matter. -/
theorem equiv_iff_exists_boundary :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      (∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) = W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) :=
  BordismB.equiv_iff_exists_boundary

/-- The collars of the two ends may also run into each other away from the boundary: in all cases two
bordisms are equivalent exactly if some diffeomorphism is compatible with the identifications of
their boundaries with the two ends. -/
theorem equiv_iff_boundary {a b : Bool} {W : BordismB M N a} {W' : BordismB M N b} :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      (∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) = W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) :=
  BordismB.equiv_iff_boundary

/-- Equivalence of bordisms is an equivalence relation. -/
theorem equivalence_equiv : Equivalence (BordismB.Equiv : BordismB M N → BordismB M N → Prop) :=
  BordismB.equiv_equivalence M N

/-- Gluing the cylinder over `M` to the incoming end of a bordism out of `M` gives an equivalent
bordism, on another manifold. -/
theorem glue_cylinder_equiv (W : BordismB M N) : (glue (cylinder M) W).Equiv W :=
  (isGluing_glue (cylinder M) W).equiv_of_cylinder_left

/-- Gluing the cylinder over `N` to the outgoing end of a bordism into `N` gives an equivalent
bordism as well: the cylinders are units for gluing on both sides. -/
theorem glue_equiv_of_cylinder_right (W : BordismB M N) : (glue W (cylinder N)).Equiv W :=
  (isGluing_glue W (cylinder N)).equiv_of_cylinder_right

/-- The smooth structure of a gluing is unique up to equivalence: every gluing of two bordisms
is equivalent to the glued bordism. -/
theorem equiv_glue_of_isGluing {P : ClosedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) : X.Equiv (glue W₁ W₂) :=
  h.equiv (isGluing_glue W₁ W₂)

/-- Equivalence is a congruence for gluing: gluing equivalent bordisms gives equivalent
bordisms, so that the class of the glued bordism depends only on the classes of its pieces. -/
theorem glue_equiv_glue {P : ClosedManifold m} {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P}
    (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') : (glue W₁ W₂).Equiv (glue W₁' W₂') :=
  (isGluing_glue W₁ W₂).equiv_of_equiv (isGluing_glue W₁' W₂') e₁ e₂

/-- Gluing is associative up to equivalence. -/
theorem glue_glue_equiv {P Q : ClosedManifold m} (W₁ : BordismB M N) (W₂ : BordismB N P)
    (W₃ : BordismB P Q) : (glue (glue W₁ W₂) W₃).Equiv (glue W₁ (glue W₂ W₃)) :=
  ((isGluing_glue W₁ W₂).assoc (isGluing_glue W₂ W₃) (isGluing_glue (glue W₁ W₂) W₃)).equiv
    (isGluing_glue W₁ (glue W₂ W₃))

/-- Disjoint unions respect equivalence: the class of `V ⊔ V'` depends only on the classes of
`V` and of `V'`. -/
theorem sum_equiv_sum {M' N' : ClosedManifold m} {V₁ V₂ : BordismB M N} {V₁' V₂' : BordismB M' N'}
    (h : V₁.Equiv V₂) (h' : V₁'.Equiv V₂') : (V₁.sum V₁').Equiv (V₂.sum V₂') :=
  h.sum h'

/-- Disjoint unions interchange with gluing: gluing two pairs of bordisms and taking the disjoint
union gives, up to equivalence, the gluing of the two disjoint unions. -/
theorem glue_sum_glue_equiv {M' N' P P' : ClosedManifold m} (W₁ : BordismB M N)
    (W₂ : BordismB N P) (W₁' : BordismB M' N') (W₂' : BordismB N' P') :
    ((glue W₁ W₂).sum (glue W₁' W₂')).Equiv (glue (W₁.sum W₁') (W₂.sum W₂')) :=
  ((isGluing_glue W₁ W₂).sum (isGluing_glue W₁' W₂')).equiv
    (isGluing_glue (W₁.sum W₁') (W₂.sum W₂'))

/-- The disjoint union of two cylinders is equivalent to the cylinder over the disjoint union. -/
theorem cylinder_sum_cylinder_equiv (M M' : ClosedManifold m) :
    ((cylinder M).sum (cylinder M')).Equiv (cylinder (M.sum M')) :=
  cylinder_sum_equiv M M'

/-- The cylinder of a diffeomorphism is invertible up to equivalence: glued to the cylinder of
the inverse diffeomorphism it gives a bordism equivalent to the cylinder over `M`. -/
theorem glue_ofDiffeo_symm_equiv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    (glue (ofDiffeo f) (ofDiffeo f.symm)).Equiv (cylinder M) := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_ofDiffeo_symm f
  exact (isGluing_glue _ _).equiv hj

/-- Oriented bordisms which are equivalent stay equivalent when the orientations are
forgotten. -/
theorem equiv_forget {M N : _root_.BordismB.ClosedOrientedManifold m} {W W' : _root_.BordismB M N}
    (h : W.Equiv W') : W.forget.Equiv W'.forget :=
  h.forget

/-! ### Examples -/

/-- The point has exactly one point. -/
theorem card_point : Nat.card point.carrier = 1 :=
  Nat.card_unique

/-- The positive and the negative point, the two orientations of the one-point space, have the
same underlying closed manifold, the point: no orientation is remembered. -/
theorem forget_point_eq :
    _root_.BordismB.point.forget = point ∧ _root_.BordismB.negPoint.forget = point :=
  ⟨rfl, rfl⟩

/-- Two points are not diffeomorphic to one point. -/
theorem not_diffeomorph_point_sum_point :
    ¬ Nonempty ((point.sum point).carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ point.carrier) := by
  rw [nonempty_diffeomorph_iff_card_eq, card_point]
  have : Nat.card (point.sum point).carrier = Nat.card (point.carrier ⊕ point.carrier) := rfl
  rw [this, Nat.card_sum, card_point]
  norm_num

/-- The unit sphere of `ℝⁿ⁺¹` is a closed manifold of dimension `n`; it has a point. -/
theorem nonempty_unitSphere (n : ℕ) : Nonempty (unitSphere n).carrier :=
  BordismB.nonempty_unitSphere n

/-- The unit sphere is a regular level set: it consists of the points of `ℝⁿ⁺¹` where the
function `x ↦ ‖x‖ ^ 2` takes the value `1`, and the derivative of this function does not vanish
there. -/
theorem range_val_unitSphere (n : ℕ) :
    Set.range (Subtype.val : (unitSphere n).carrier → EuclideanSpace ℝ (Fin (n + 1))) =
        (fun x => ‖x‖ ^ 2) ⁻¹' {1} ∧
      ∀ x : (unitSphere n).carrier,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖ ^ 2) x.1 ≠ 0 := by
  constructor
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy : ‖(y.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      simp [hy]
    · intro hx
      have hx' : ‖x‖ ^ 2 = 1 := hx
      have h1 : ‖x‖ = 1 := by
        have := norm_nonneg x
        nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
  · intro x h
    have hx : ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖ ^ 2)
        (2 • innerSL ℝ x.1) x.1 := (hasStrictFDerivAt_norm_sq x.1).hasFDerivAt
    rw [hd.fderiv] at h
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ => L x.1) h
    simp [hx] at h2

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

/-- The unit sphere is the closed manifold under the unit sphere with its standard
orientation. -/
theorem forget_unitSphere (n : ℕ) : (_root_.BordismB.unitSphere n).forget = unitSphere n :=
  rfl

/-- The interval is the bordism under the oriented interval, for either orientation. -/
theorem forget_interval_eq :
    _root_.BordismB.interval.forget = interval ∧ _root_.BordismB.negInterval.forget = interval :=
  ⟨rfl, rfl⟩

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

/-- Collars of the two end points of the segment which overlap in the middle, such as collars
reaching past `1/2`, still give the interval: some such collar `c` of `0` meets the collar of `1`,
is the collar of the interval near the boundary, and every bordism on the segment with the same
boundary values as these two collars is equivalent to the interval. -/
theorem exists_overlapping_collar_interval :
    ∃ c : EuclideanHalfSpace 1 × point.carrier → interval.carrier,
      AreCollars interval.carrier c interval.outCollar ∧ (∃ p q, c p = interval.outCollar q) ∧
      (∀ p, p.1.1 0 < 1 / 7 → c p = interval.inCollar p) ∧
      ∀ (W : BordismB point point)
        (φ : W.carrier ≃ₘ^∞⟮𝓡∂ (0 + 1), 𝓡∂ (0 + 1)⟯ interval.carrier),
        HasEnds W φ (fun x => c (Manifold.halfLineMk 0, x))
          (fun y => interval.outCollar (Manifold.halfLineMk 0, y)) → W.Equiv interval := by
  have hnear : ∀ p : EuclideanHalfSpace 1 × point.carrier, p.1.1 0 < 1 / 7 →
      _root_.BordismB.intervalSqueeze.symm (_root_.BordismB.intervalInCollar p) =
        _root_.BordismB.intervalInCollar p := by
    intro p hp
    have hfix : _root_.BordismB.intervalSqueeze (_root_.BordismB.intervalInCollar p) =
        _root_.BordismB.intervalInCollar p :=
      _root_.BordismB.intervalSqueezedCollar_of_le
        (p := p) (le_of_lt (lt_trans (show Manifold.halfLineCoord p.1 < 1 / 7 from hp)
          (by norm_num)))
    conv_lhs => rw [← hfix]
    exact _root_.BordismB.intervalSqueeze.symm_apply_apply _
  have hmeet : ∀ e : EuclideanSpace ℝ (Fin 0),
      _root_.BordismB.intervalSqueeze.symm
          (_root_.BordismB.intervalInCollar (Manifold.halfLineMk 2, e)) =
        _root_.BordismB.intervalOutCollar (Manifold.halfLineMk 2, e) := by
    intro e
    have h2 : Manifold.halfLineCoord (Manifold.halfLineMk 2) = 2 :=
      Manifold.halfLineCoord_mk_of_nonneg (by norm_num)
    have hin := _root_.BordismB.coe_intervalInCollar (Manifold.halfLineMk 2, e)
    have hout := _root_.BordismB.coe_intervalOutCollar (Manifold.halfLineMk 2, e)
    simp only [h2, _root_.BordismB.collarProfile] at hin hout
    have hsq : _root_.BordismB.intervalSqueeze
        (_root_.BordismB.intervalOutCollar (Manifold.halfLineMk 2, e)) =
          _root_.BordismB.intervalInCollar (Manifold.halfLineMk 2, e) := by
      refine Subtype.ext ?_
      rw [_root_.BordismB.coe_intervalSqueeze_of_ge (by rw [hout]; norm_num), hout, hin]
      norm_num
    rw [← hsq]
    exact _root_.BordismB.intervalSqueeze.symm_apply_apply _
  let c : EuclideanHalfSpace 1 × point.carrier → interval.carrier :=
    fun p => _root_.BordismB.intervalSqueeze.symm (_root_.BordismB.intervalInCollar p)
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ (0 + 1)) ∞ c :=
    fun p => IsLocalDiffeomorphAt.comp (𝓡∂ 1) (Set.Icc (0 : ℝ) 1)
      (_root_.BordismB.isLocalDiffeomorph_intervalInCollar p)
      (_root_.BordismB.intervalSqueeze.symm.isLocalDiffeomorph _)
  have h0 : ∀ p : EuclideanHalfSpace 1 × point.carrier, p.1.1 0 = 0 → c p = interval.inCollar p :=
    fun p hp => hnear p (by rw [hp]; norm_num)
  have hz : ∀ x : point.carrier,
      c (Manifold.halfLineMk 0, x) = interval.inCollar (Manifold.halfLineMk 0, x) :=
    fun x => h0 _ (by simp [Manifold.halfLineMk])
  exact ⟨c, ⟨hc, _root_.BordismB.intervalSqueeze.symm.injective.comp
      _root_.BordismB.injective_intervalInCollar, interval.isLocalDiffeomorph_outCollar,
      interval.injective_outCollar,
      fun x y h => interval.inCollar_ne_outCollar _ _ ((hz x).symm.trans h),
      interval.boundary_eq.trans (congrArg (· ∪ _) (Set.image_congr fun p hp => (h0 p hp).symm))⟩,
    ⟨(Manifold.halfLineMk 2, default), (Manifold.halfLineMk 2, default),
      hmeet (default : point.carrier)⟩, hnear,
    fun W φ ⟨hin, hout⟩ =>
      BordismB.equiv_iff_exists_boundary.2 ⟨φ, fun x => (hin x).trans (hz x), hout⟩⟩

/-- Two points bound an interval: the interval is also a bordism from two points to the empty
manifold, the elbow, whose first incoming point is the end point `1` and whose second incoming
point is the end point `0`. -/
theorem coe_elbow_inCollar_zero (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from elbow.inCollar (Manifold.halfLineMk 0, Sum.inl x)) : ℝ) = 1 ∧
      ((show Set.Icc (0 : ℝ) 1 from elbow.inCollar (Manifold.halfLineMk 0, Sum.inr x)) : ℝ) = 0 :=
  ⟨coe_interval_outCollar_zero x, coe_interval_inCollar_zero x⟩

/-- Here the unoriented bordisms part from the oriented ones: the elbow is equivalent to no
bordism under an oriented bordism from two positive points to the empty manifold. -/
theorem not_elbow_equiv_forget
    (W : _root_.BordismB (_root_.BordismB.point.sum _root_.BordismB.point)
      (_root_.BordismB.ClosedOrientedManifold.empty 0)) : ¬ elbow.Equiv W.forget :=
  not_elbow_equiv_forget_point_sum_point W

/-- The interval run backwards is the interval with its two collars exchanged. -/
theorem mate_interval : interval.mate = flippedInterval :=
  rfl

/-- The interval run backwards is equivalent to the interval: the flip `s ↦ 1 - s` is a
diffeomorphism from the one to the other which carries the collars to the collars. -/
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
    have h1 : (show Set.Icc (0 : ℝ) 1 from ψ (a t)) ∉ range _root_.BordismB.intervalInCollar := by
      rintro ⟨p, hp⟩
      have hp' : ψ ((glue (cylinder point) interval).inCollar p) = ψ (a t) := (hin p).trans hp
      exact (cylinder point).inCollar_ne_outCollar p _
        (injective_glueInl _ _ (ψ.injective hp'))
    have h2 : (show Set.Icc (0 : ℝ) 1 from ψ (a t)) ∉ range _root_.BordismB.intervalOutCollar := by
      rintro ⟨q, hq⟩
      have hq' : ψ ((glue (cylinder point) interval).outCollar q) = ψ (a t) := (hout q).trans hq
      obtain ⟨y, -, hy⟩ := (glueInl_eq_glueInr_iff _ _ _ _).1 (ψ.injective hq').symm
      exact interval.inCollar_ne_outCollar _ _ hy.symm
    rw [_root_.BordismB.range_intervalInCollar] at h1
    rw [_root_.BordismB.range_intervalOutCollar] at h2
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  have h12 : a 1 = a 2 := ψ.injective (Subtype.ext ((key 1).trans (key 2).symm))
  have h := congrArg (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
    Manifold.halfLineCoord p.1) ((cylinder point).injective_outCollar (injective_glueInl _ _ h12))
  simp only [Manifold.halfLineCoord_mk_of_nonneg zero_le_one,
    Manifold.halfLineCoord_mk_of_nonneg zero_le_two] at h
  norm_num at h

/-- The cylinder of a diffeomorphism `f : M ≃ N`, read in the product `[0, 1] × M`: the incoming
end is `{0} × M`, and the outgoing end is `{1} × M`, which `N` parametrises through `f`. -/
theorem ofDiffeo_ends (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    (∀ x : M.carrier,
      ((cylinderDiffeomorph M ((ofDiffeo f).inCollar (Manifold.halfLineMk 0, x))).1 : ℝ) = 0 ∧
        (cylinderDiffeomorph M ((ofDiffeo f).inCollar (Manifold.halfLineMk 0, x))).2 = x) ∧
    ∀ y : N.carrier,
      ((cylinderDiffeomorph M ((ofDiffeo f).outCollar (Manifold.halfLineMk 0, y))).1 : ℝ) = 1 ∧
        (cylinderDiffeomorph M ((ofDiffeo f).outCollar (Manifold.halfLineMk 0, y))).2 =
          f.symm y := by
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨fun x => ⟨?_, rfl⟩, fun y => ⟨?_, rfl⟩⟩
  · exact (_root_.BordismB.cylinderInCollar_fst_eq_zero_iff (X := M.carrier)
      (Manifold.halfLineMk 0, x)).2 h0
  · exact (_root_.BordismB.cylinderOutCollar_fst_eq_one_iff (X := M.carrier)
      (Manifold.halfLineMk 0, f.symm y)).2 h0

/-- A closed manifold is a bordism from the empty manifold to itself: the sphere of dimension
`k + 1` is one, with a point and without boundary. -/
theorem boundary_sphere (k : ℕ) :
    Nonempty (_root_.BordismB.sphere k).forget.carrier ∧
      (𝓡∂ (k + 1)).boundary (_root_.BordismB.sphere k).forget.carrier = ∅ :=
  ⟨_root_.BordismB.nonempty_sphere_carrier k,
    (boundary_eq_empty_iff (_root_.BordismB.sphere k).forget).2
      ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩⟩

/-- A bordism with no points is not equivalent to a bordism with a point: the sphere is not
equivalent to the bordism without points between the same empty ends. -/
theorem not_equiv_emptyBordism_sphere (k : ℕ) :
    ¬ (_root_.BordismB.emptyBordism (_root_.BordismB.ClosedOrientedManifold.empty k)
      (_root_.BordismB.ClosedOrientedManifold.empty k)).forget.Equiv
        (_root_.BordismB.sphere k).forget := by
  rintro ⟨ψ, -⟩
  obtain ⟨x⟩ := _root_.BordismB.nonempty_sphere_carrier k
  exact (_root_.BordismB.isEmpty_emptyBordism_carrier
    (M := _root_.BordismB.ClosedOrientedManifold.empty k)
    (N := _root_.BordismB.ClosedOrientedManifold.empty k)).elim (ψ.symm x)

/-- The disjoint union of bordisms is a bordism: two disjoint intervals, from two points to two
points, are the disjoint union of the interval with itself. -/
theorem twoIntervals_eq_sum : twoIntervals = interval.sum interval :=
  rfl

/-- The straight and the crossed pair of intervals are the bordisms under the oriented straight
and crossed pairs. -/
theorem forget_twoIntervals_eq :
    _root_.BordismB.twoIntervals.forget = twoIntervals ∧
      _root_.BordismB.crossedIntervals.forget = crossedIntervals :=
  ⟨rfl, rfl⟩

/-- The straight and the crossed pair of intervals are not equivalent bordisms, although they
are the same manifold with the same incoming collar: the diffeomorphism of an equivalence has to
respect the outgoing ends as well. -/
theorem not_equiv_twoIntervals_crossedIntervals : ¬ twoIntervals.Equiv crossedIntervals :=
  BordismB.not_equiv_twoIntervals_crossedIntervals

/-- The Klein bottle is a bordism of dimension two from the empty manifold to itself whose
manifold has no orientation. -/
theorem not_isOrientable_kleinBottle : ¬ Manifold.IsOrientableB (𝓡∂ 2) kleinBottle.carrier :=
  BordismB.not_isOrientable_kleinBottle

/-- The Klein bottle is equivalent to no bordism under an oriented bordism. -/
theorem not_kleinBottle_equiv_forget
    (W : _root_.BordismB (_root_.BordismB.ClosedOrientedManifold.empty 1)
      (_root_.BordismB.ClosedOrientedManifold.empty 1)) : ¬ kleinBottle.Equiv W.forget :=
  BordismB.not_kleinBottle_equiv_forget W

/-! ### Bordisms with a collar given for each end -/

/-- Link with `Manifold.IsCollaredBordism`, in which the two collars are chosen end by end and
may meet: every bordism is one, read with the parameters `t` and `-t`. -/
theorem isCollaredBordism {M N : ClosedManifold m} (W : BordismB M N) :
    Manifold.IsCollaredBordism m (m + 1)
      (fun x : M.carrier => W.inCollar (Manifold.halfLineMk 0, x))
      (fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y))
      (fun p : M.carrier × ℝ => W.inCollar (Manifold.halfLineMk p.2, p.1))
      (fun p : N.carrier × ℝ => W.outCollar (Manifold.halfLineMk (-p.2), p.1)) := by
  refine ⟨⟨rfl, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨contMDiff_inEnd W, W.isClosedEmbedding_inCollar_zero.injective, fun x =>
      Manifold.BordismMorseSanity.injective_mfderiv_slice W.isLocalDiffeomorph_inCollar _ x⟩,
    ⟨contMDiff_outEnd W, W.isClosedEmbedding_outCollar_zero.injective, fun y =>
      Manifold.BordismMorseSanity.injective_mfderiv_slice W.isLocalDiffeomorph_outCollar _ y⟩,
    ?_, ?_⟩,
    Manifold.CollaredBordismSanity.isCollarEmbedding_of_isLocalDiffeomorph
      W.isLocalDiffeomorph_inCollar W.injective_inCollar,
    fun _ => rfl,
    Manifold.CollaredBordismSanity.isCollarEmbedding_neg
      (Manifold.CollaredBordismSanity.isCollarEmbedding_of_isLocalDiffeomorph
        W.isLocalDiffeomorph_outCollar W.injective_outCollar) fun t => ?_,
    fun y => by simp only [neg_zero]⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact W.inCollar_ne_outCollar _ _ hy.symm
  · rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
  · simp only [mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Conversely, every collared bordism in the sense of `Manifold.IsCollaredBordism`, its collars
meeting or not, gives a bordism with the same manifold and, near the boundary, the same collars,
and up to equivalence only one with the same identification of the boundary.  So asking for
disjoint collars loses no bordism and no class. -/
theorem exists_of_isCollaredBordism {M N : ClosedManifold m} (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {θ₀ : M.carrier → X} {θ₁ : N.carrier → X}
    {c₀ : M.carrier × ℝ → X} {c₁ : N.carrier × ℝ → X}
    (h : Manifold.IsCollaredBordism m (m + 1) θ₀ θ₁ c₀ c₁) :
    ∃ W : BordismB M N, ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      (∃ ε : ℝ, 0 < ε ∧
        (∀ p, p.1.1 0 < ε → ψ (W.inCollar p) = c₀ (p.2, Manifold.halfLineCoord p.1)) ∧
        ∀ p, p.1.1 0 < ε → ψ (W.outCollar p) = c₁ (p.2, -Manifold.halfLineCoord p.1)) ∧
      ∀ (W₁ : BordismB M N) (φ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X),
        (∀ x, φ (W₁.inCollar (Manifold.halfLineMk 0, x)) = θ₀ x) →
        (∀ y, φ (W₁.outCollar (Manifold.halfLineMk 0, y)) = θ₁ y) →
        W₁.Equiv W := by
  obtain ⟨⟨-, ⟨_, _, _⟩, -, -, -, -, hdisj, hb⟩, hc₀, hθ₀, hc₁, hθ₁⟩ := h
  obtain ⟨k₀, hk₀, hk₀i, hk₀e⟩ := hc₀.exists_isLocalDiffeomorph
  obtain ⟨k₁, hk₁, hk₁i, hk₁e⟩ := (Manifold.CollaredBordismSanity.isCollarEmbedding_neg hc₁
    (J' := Ico 0 1) fun t => by simp only [mem_Ico, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;>
      constructor <;> linarith).exists_isLocalDiffeomorph
  have hz : ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0) < 1 / 4 := by
    simp [Manifold.halfLineMk]
  have e₀ : ∀ x, k₀ (Manifold.halfLineMk 0, x) = θ₀ x := fun x => by
    rw [hk₀e _ hz, Manifold.halfLineCoord_mk_of_nonneg le_rfl, hθ₀]
  have e₁ : ∀ y, k₁ (Manifold.halfLineMk 0, y) = θ₁ y := fun y => by
    rw [hk₁e _ hz, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simpa using hθ₁ y
  have him : ∀ {K : Type} (k : EuclideanHalfSpace 1 × K → X) (θ : K → X),
      (∀ x, k (Manifold.halfLineMk 0, x) = θ x) → k '' {p | p.1.1 0 = 0} = range θ := by
    intro K k θ hk
    ext w
    constructor
    · rintro ⟨⟨t, x⟩, ht, rfl⟩
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
      exact ⟨x, (hk x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(Manifold.halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, hk x⟩
  obtain ⟨W, ψ, ⟨ε, hε, hin, hout⟩, huniq⟩ := exists_eq_collars_near_boundary X k₀ k₁
    ⟨hk₀, hk₀i, hk₁, hk₁i, fun x y hxy =>
      Set.disjoint_left.1 hdisj ⟨x, rfl⟩ ⟨y, ((e₀ x).symm.trans (hxy.trans (e₁ y))).symm⟩,
      by rw [him k₀ θ₀ e₀, him k₁ θ₁ e₁]; exact hb⟩
  refine ⟨W, ψ, ⟨min ε (1 / 4), by positivity, fun p hp => ?_, fun p hp => ?_⟩,
    fun W₁ φ h₀ h₁ => huniq W₁ φ ⟨fun x => (h₀ x).trans (e₀ x).symm,
      fun y => (h₁ y).trans (e₁ y).symm⟩⟩
  · rw [hin p (lt_of_lt_of_le hp (min_le_left _ _)), hk₀e p (lt_of_lt_of_le hp (min_le_right _ _))]
  · rw [hout p (lt_of_lt_of_le hp (min_le_left _ _)), hk₁e p (lt_of_lt_of_le hp (min_le_right _ _))]

/-! ### Bordisms whose collars may meet -/

/-- The collars of a bordism whose collars may meet are open embeddings all the same, and its two
ends are disjoint. -/
theorem isOpenEmbedding_meeting (V : BordismB M N false) :
    Topology.IsOpenEmbedding V.inCollar ∧ Topology.IsOpenEmbedding V.outCollar ∧
      ∀ x y, V.inCollar (Manifold.halfLineMk 0, x) ≠ V.outCollar (Manifold.halfLineMk 0, y) := by
  refine ⟨.of_continuous_injective_isOpenMap V.isLocalDiffeomorph_inCollar.contMDiff.continuous
      V.injective_inCollar V.isLocalDiffeomorph_inCollar.isOpenMap,
    .of_continuous_injective_isOpenMap V.isLocalDiffeomorph_outCollar.contMDiff.continuous
      V.injective_outCollar V.isLocalDiffeomorph_outCollar.isOpenMap, fun x y h => ?_⟩
  have h0 : ∀ z : M.carrier ⊕ N.carrier,
      (Manifold.halfLineMk 0, z) ∈ {p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) |
        p.1.1 0 = 0} := fun z => by simp [Manifold.halfLineMk]
  exact Sum.inl_ne_inr (Prod.mk.inj (V.injective_collar.2.2 (h0 (Sum.inl x)) (h0 (Sum.inr y)) h)).2

/-- Every pair of collars of the two ends, chosen end by end, is that of such a bordism: only the
ends have to be disjoint. -/
theorem exists_meeting_of_collars (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (c : EuclideanHalfSpace 1 × M.carrier → X) (d : EuclideanHalfSpace 1 × N.carrier → X)
    (h : AreCollars X c d) :
    ∃ V : BordismB M N false, ∃ ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      (∀ p, ψ (V.inCollar p) = c p) ∧ ∀ p, ψ (V.outCollar p) = d p := by
  obtain ⟨hc, hci, hd, hdi, h, hb⟩ := h
  let V : BordismB M N false :=
    { carrier := X
      inCollar := c
      outCollar := d
      isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar hc hd
      injective_collar := ⟨hci, hdi, by
        rintro ⟨s, x | y⟩ hs ⟨t, x' | y'⟩ ht hst
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hci hst)
          rfl
        · obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
          obtain rfl := (halfLine_coord_eq_zero_iff t).1 ht
          exact absurd hst (h x y')
        · obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
          obtain rfl := (halfLine_coord_eq_zero_iff t).1 ht
          exact absurd hst.symm (h x' y)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hdi hst)
          rfl⟩
      boundary_eq_image_collar := boundary_eq_elimCollar hb }
  exact ⟨V, Diffeomorph.refl _ X ∞, fun _ => rfl, fun _ => rfl⟩

/-- Such bordisms are bordisms with shorter collars: on the same manifold there is a bordism with
disjoint collars which are the given ones, each half line shortened and unchanged near the
boundary. -/
theorem exists_shortened_collars (V : BordismB M N false) :
    ∃ (W : BordismB M N) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier) (ε : ℝ), 0 < ε ∧
      (∀ p, ∃ t, ψ (W.inCollar p) = V.inCollar (t, p.2) ∧ (p.1.1 0 < ε → t = p.1)) ∧
        ∀ p, ∃ t, ψ (W.outCollar p) = V.outCollar (t, p.2) ∧ (p.1.1 0 < ε → t = p.1) := by
  obtain ⟨δ, hδ, W, ψ, hin, hout⟩ :=
    Supplements.exists_bordism_eq_shrunkCollar V.isLocalDiffeomorph_inCollar V.injective_inCollar
      V.isLocalDiffeomorph_outCollar V.injective_outCollar (isOpenEmbedding_meeting V).2.2
      V.boundary_eq
  refine ⟨W, ψ, δ / 4, by positivity, fun p => ⟨_, hin p, fun hp => ?_⟩,
    fun p => ⟨_, hout p, fun hp => ?_⟩⟩ <;>
  exact Manifold.halfLineMap_eq_self (SmoothReparam.shrink_of_le hδ (le_of_lt hp))

/-- Equivalence is symmetric, whether the collars may meet or not. -/
theorem equiv_symm {a b : Bool} {W : BordismB M N a} {W' : BordismB M N b} (h : W.Equiv W') :
    W'.Equiv W := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  exact ⟨ψ.symm, ⟨ε, hε, fun p hp => by rw [← hin p hp, ψ.symm_apply_apply]⟩,
    ⟨δ, hδ, fun p hp => by rw [← hout p hp, ψ.symm_apply_apply]⟩⟩

/-- Equivalence is transitive, whether the collars may meet or not. -/
theorem equiv_trans {a b c : Bool} {W : BordismB M N a} {W' : BordismB M N b} {W'' : BordismB M N c}
    (h : W.Equiv W') (h' : W'.Equiv W'') : W.Equiv W'' := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  obtain ⟨ψ', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩⟩ := h'
  exact ⟨ψ.trans ψ',
    ⟨min ε ε', lt_min hε hε', fun p hp => (congrArg ψ' (hin p (lt_min_iff.1 hp).1)).trans
      (hin' p (lt_min_iff.1 hp).2)⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => (congrArg ψ' (hout p (lt_min_iff.1 hp).1)).trans
      (hout' p (lt_min_iff.1 hp).2)⟩⟩

/-- So collars that may meet give no new class of bordisms. -/
theorem exists_equiv_meeting (V : BordismB M N false) : ∃ W : BordismB M N, V.Equiv W := by
  obtain ⟨W, ψ, ε, hε, hin, hout⟩ := exists_shortened_collars V
  refine ⟨W, equiv_symm ⟨ψ, ⟨ε, hε, fun p hp => ?_⟩, ⟨ε, hε, fun p hp => ?_⟩⟩⟩
  · obtain ⟨t, h, ht⟩ := hin p
    rwa [ht hp] at h
  · obtain ⟨t, h, ht⟩ := hout p
    rwa [ht hp] at h

/-- Conversely every bordism with disjoint collars is one whose collars may meet, with the same
manifold and the same collars. -/
theorem exists_meeting_eq (W : BordismB M N) :
    ∃ (V : BordismB M N false) (ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier),
      (∀ p, ψ (V.inCollar p) = W.inCollar p) ∧ ∀ p, ψ (V.outCollar p) = W.outCollar p :=
  exists_meeting_of_collars W.carrier W.inCollar W.outCollar ⟨W.isLocalDiffeomorph_inCollar,
    W.injective_inCollar, W.isLocalDiffeomorph_outCollar, W.injective_outCollar,
    fun _ _ => W.inCollar_ne_outCollar _ _, W.boundary_eq⟩

/-- Bordisms from `M` to `N` have the same classes whether their collars may meet or not. -/
theorem exists_classes_equiv (M N : ClosedManifold m) :
    ∃ e : Quot (BordismB.Equiv : BordismB M N false → BordismB M N false → Prop) ≃
        Quot (BordismB.Equiv : BordismB M N → BordismB M N → Prop),
      ∀ V W, e (Quot.mk _ V) = Quot.mk _ W ↔ V.Equiv W := by
  choose f hf using exists_equiv_meeting (M := M) (N := N)
  have hq : ∀ W W' : BordismB M N, Quot.mk BordismB.Equiv W = Quot.mk _ W' ↔ W.Equiv W' :=
    fun W W' => (equiv_equivalence M N).quot_mk_eq_iff W W'
  refine ⟨Equiv.ofBijective (Quot.lift (fun V => Quot.mk _ (f V)) fun V V' h =>
    Quot.sound (equiv_trans (equiv_symm (hf V)) (equiv_trans h (hf V')))) ⟨?_, ?_⟩, fun V W => ?_⟩
  · rintro ⟨V⟩ ⟨V'⟩ h
    exact Quot.sound (equiv_trans (hf V) (equiv_trans ((hq _ _).1 h) (equiv_symm (hf V'))))
  · rintro ⟨W⟩
    obtain ⟨V, ψ, hin, hout⟩ := exists_meeting_eq W
    exact ⟨Quot.mk _ V, Quot.sound (equiv_trans (equiv_symm (hf V))
      ⟨ψ, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => hout p⟩⟩)⟩
  · exact (hq _ _).trans ⟨equiv_trans (hf V), equiv_trans (equiv_symm (hf V))⟩

/-- There are collars which meet: on the unit interval the collar of `0` can be chosen so long that
it runs into that of `1`.  The interval with these collars is equivalent to the interval. -/
theorem exists_meeting_interval :
    ∃ V : BordismB point point false,
      (∃ p q, V.inCollar p = V.outCollar q) ∧ V.Equiv interval := by
  obtain ⟨c, hc, ⟨p, q, hpq⟩, hnear, -⟩ := exists_overlapping_collar_interval
  obtain ⟨V, ψ, hin, hout⟩ := exists_meeting_of_collars interval.carrier c interval.outCollar hc
  exact ⟨V, ⟨p, q, ψ.injective ((hin p).trans (hpq.trans (hout q).symm))⟩,
    ψ, ⟨1 / 7, by norm_num, fun p hp => (hin p).trans (hnear p hp)⟩,
    ⟨1, one_pos, fun p _ => hout p⟩⟩

open Manifold in
/-- A smooth open embedding of `Y × [0, 1)`, run through in infinite time, is an injective local
diffeomorphism of `[0, ∞) × Y`. -/
theorem isLocalDiffeomorph_of_isCollarEmbedding {m n : ℕ} [NeZero n] {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] {c : Y × ℝ → X}
    (h : Manifold.IsCollarEmbedding m n c (Ico 0 1)) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ n) ∞ (fun q : EuclideanHalfSpace 1 × Y =>
        c (q.2, halfLineCoord q.1 / (1 + halfLineCoord q.1))) ∧
      Function.Injective fun q : EuclideanHalfSpace 1 × Y =>
        c (q.2, halfLineCoord q.1 / (1 + halfLineCoord q.1)) := by
  obtain ⟨hopen, hsmooth, hinv⟩ := h
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2⟩
  obtain ⟨g, hg, hgc⟩ := hinv hY
  have hpos : ∀ s : EuclideanHalfSpace 1, 0 < 1 + halfLineCoord s := fun s => by
    linarith [halfLineCoord_nonneg s]
  have hmaps : ∀ q : EuclideanHalfSpace 1 × Y,
      (q.2, halfLineCoord q.1 / (1 + halfLineCoord q.1)) ∈ (univ : Set Y) ×ˢ Ico (0 : ℝ) 1 :=
    fun q => ⟨mem_univ _, div_nonneg (halfLineCoord_nonneg _) (hpos _).le,
      (div_lt_one (hpos _)).2 (by linarith)⟩
  have hback : ∀ z ∈ c '' (univ ×ˢ Ico 0 1), g z ∈ (univ : Set Y) ×ˢ Ico (0 : ℝ) 1 ∧
      c (g z) = z := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hgc p hp]
    exact ⟨hp, rfl⟩
  have hcoord : ∀ t ∈ Ico (0 : ℝ) 1, halfLineCoord (halfLineMk (t / (1 - t))) = t / (1 - t) :=
    fun t ht => halfLineCoord_mk_of_nonneg (div_nonneg ht.1 (by linarith [ht.2]))
  have hleft : ∀ q : EuclideanHalfSpace 1 × Y,
      (halfLineMk ((g (c (q.2, halfLineCoord q.1 / (1 + halfLineCoord q.1)))).2 /
        (1 - (g (c (q.2, halfLineCoord q.1 / (1 + halfLineCoord q.1)))).2)),
        (g (c (q.2, halfLineCoord q.1 / (1 + halfLineCoord q.1)))).1) = q := fun q => by
    have h1 := (hpos q.1).ne'
    have h2 : halfLineCoord q.1 / (1 + halfLineCoord q.1) /
        (1 - halfLineCoord q.1 / (1 + halfLineCoord q.1)) = halfLineCoord q.1 := by
      field_simp
      ring
    rw [hgc _ (hmaps q), h2, halfLineMk_coord]
  let Φ : PartialDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ n) (EuclideanHalfSpace 1 × Y) X ∞ :=
    { toFun := fun q => c (q.2, halfLineCoord q.1 / (1 + halfLineCoord q.1))
      invFun := fun z => (halfLineMk ((g z).2 / (1 - (g z).2)), (g z).1)
      source := univ
      target := c '' (univ ×ˢ Ico 0 1)
      map_source' := fun q _ => ⟨_, hmaps q, rfl⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => hleft q
      right_inv' := fun z hz => by
        obtain ⟨⟨-, h0, h1⟩, hz'⟩ := hback z hz
        have h2 : (1 : ℝ) - (g z).2 ≠ 0 := (sub_pos.2 h1).ne'
        change c ((g z).1, halfLineCoord (halfLineMk ((g z).2 / (1 - (g z).2))) /
          (1 + halfLineCoord (halfLineMk ((g z).2 / (1 - (g z).2))))) = z
        rw [hcoord _ ⟨h0, h1⟩]
        have h3 : (g z).2 / (1 - (g z).2) / (1 + (g z).2 / (1 - (g z).2)) = (g z).2 := by
          field_simp
          ring
        rw [h3]
        exact hz'
      open_source := isOpen_univ
      open_target := hopen
      contMDiffOn_toFun := by
        have h : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 + t)) (Ici 0) :=
          contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t ht =>
            (add_pos_of_pos_of_nonneg one_pos ht).ne'
        exact hsmooth.comp (contMDiff_snd.prodMk (h.contMDiffOn.comp_contMDiff
          (contMDiff_halfLineCoord.comp contMDiff_fst)
            fun q => halfLineCoord_nonneg q.1)).contMDiffOn fun q _ => hmaps q
      contMDiffOn_invFun := by
        have h : ContDiffOn ℝ ∞ (fun t : ℝ => t / (1 - t)) (Ico 0 1) :=
          contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun t ht => (sub_pos.2 ht.2).ne'
        exact (contMDiffOn_iff_halfLineCoord_comp.2 ((h.contMDiffOn.comp
          (contMDiff_snd.comp_contMDiffOn hg) fun z hz => (hback z hz).1.2).congr
            fun z hz => hcoord _ (hback z hz).1.2)).prodMk (contMDiff_fst.comp_contMDiffOn hg) }
  exact ⟨fun q => ⟨Φ, mem_univ q, fun _ _ => rfl⟩, fun p q hpq => (hleft p).symm.trans
    ((congrArg (fun z => (halfLineMk ((g z).2 / (1 - (g z).2)), (g z).1)) hpq).trans (hleft q))⟩

/-- Link with `Manifold.IsCollaredBordism`, in which the two collars are chosen end by end and may
meet: every bordism whose collars may meet is one, read with the parameters `t` and `-t`. -/
theorem isCollaredBordism_meeting (V : BordismB M N false) :
    Manifold.IsCollaredBordism m (m + 1)
      (fun x : M.carrier => V.inCollar (Manifold.halfLineMk 0, x))
      (fun y : N.carrier => V.outCollar (Manifold.halfLineMk 0, y))
      (fun p : M.carrier × ℝ => V.inCollar (Manifold.halfLineMk p.2, p.1))
      (fun p : N.carrier × ℝ => V.outCollar (Manifold.halfLineMk (-p.2), p.1)) := by
  have him : ∀ {K : Type} (k : EuclideanHalfSpace 1 × K → V.carrier),
      k '' {p | p.1.1 0 = 0} = range fun x => k (Manifold.halfLineMk 0, x) := by
    intro K k
    ext w
    constructor
    · rintro ⟨⟨t, x⟩, ht, rfl⟩
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(Manifold.halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
  refine ⟨⟨rfl, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨V.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
      fun _ _ h => (Prod.mk.inj (V.injective_inCollar h)).2, fun x =>
      Manifold.BordismMorseSanity.injective_mfderiv_slice V.isLocalDiffeomorph_inCollar _ x⟩,
    ⟨V.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
      fun _ _ h => (Prod.mk.inj (V.injective_outCollar h)).2, fun y =>
      Manifold.BordismMorseSanity.injective_mfderiv_slice V.isLocalDiffeomorph_outCollar _ y⟩,
    ?_, ?_⟩,
    Manifold.CollaredBordismSanity.isCollarEmbedding_of_isLocalDiffeomorph
      V.isLocalDiffeomorph_inCollar V.injective_inCollar,
    fun _ => rfl,
    Manifold.CollaredBordismSanity.isCollarEmbedding_neg
      (Manifold.CollaredBordismSanity.isCollarEmbedding_of_isLocalDiffeomorph
        V.isLocalDiffeomorph_outCollar V.injective_outCollar) fun t => ?_,
    fun y => by simp only [neg_zero]⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact (isOpenEmbedding_meeting V).2.2 x y hy.symm
  · rw [V.boundary_eq, him, him]
  · simp only [mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Conversely every collared bordism in the sense of `Manifold.IsCollaredBordism` is a bordism
whose collars may meet, with the same manifold and the same collars, each run through in infinite
time: the point of coordinate `s` on the half line is the point at `s / (1 + s)`. -/
theorem exists_meeting_of_isCollaredBordism (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {θ₀ : M.carrier → X} {θ₁ : N.carrier → X}
    {c₀ : M.carrier × ℝ → X} {c₁ : N.carrier × ℝ → X}
    (h : Manifold.IsCollaredBordism m (m + 1) θ₀ θ₁ c₀ c₁) :
    ∃ V : BordismB M N false, ∃ ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X,
      (∀ s x, ψ (V.inCollar (s, x)) =
        c₀ (x, Manifold.halfLineCoord s / (1 + Manifold.halfLineCoord s))) ∧
      ∀ s y, ψ (V.outCollar (s, y)) =
        c₁ (y, -(Manifold.halfLineCoord s / (1 + Manifold.halfLineCoord s))) := by
  obtain ⟨⟨-, ⟨_, _, _⟩, -, -, -, -, hdisj, hb⟩, hc₀, hθ₀, hc₁, hθ₁⟩ := h
  obtain ⟨hk₀, hi₀⟩ := isLocalDiffeomorph_of_isCollarEmbedding hc₀
  obtain ⟨hk₁, hi₁⟩ := isLocalDiffeomorph_of_isCollarEmbedding
    (Manifold.CollaredBordismSanity.isCollarEmbedding_neg hc₁ (J' := Ico 0 1) fun t => by
      simp only [mem_Ico, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
  have him : ∀ {K : Type} (k : K × ℝ → X) (θ : K → X), (∀ x, k (x, 0) = θ x) →
      (fun q : EuclideanHalfSpace 1 × K =>
        k (q.2, Manifold.halfLineCoord q.1 / (1 + Manifold.halfLineCoord q.1))) ''
          {p | p.1.1 0 = 0} = range θ := by
    intro K k θ hk
    ext w
    constructor
    · rintro ⟨⟨t, x⟩, ht, rfl⟩
      refine ⟨x, ?_⟩
      have ht : Manifold.halfLineCoord t = 0 := ht
      simp only [ht, zero_div, hk]
    · rintro ⟨x, rfl⟩
      exact ⟨(Manifold.halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, by simp [hk]⟩
  obtain ⟨V, ψ, h0, h1⟩ := exists_meeting_of_collars X _ _ ⟨hk₀, hi₀, hk₁, hi₁,
    fun x y hxy => Set.disjoint_left.1 hdisj ⟨x, rfl⟩ ⟨y, by simpa [hθ₀, hθ₁] using hxy.symm⟩,
    by rw [him c₀ θ₀ hθ₀, him (fun p => c₁ (p.1, -p.2)) θ₁ (by simpa using hθ₁)]; exact hb⟩
  exact ⟨V, ψ, fun s x => h0 (s, x), fun s y => h1 (s, y)⟩

end BordismB.BasicSanity

end Unoriented

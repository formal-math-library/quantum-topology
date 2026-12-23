/-
Tests for the signed adjacency matrices of triangulated bordered surfaces.
-/
import Canon.Cluster.SurfaceMatrix
import Canon.Lemmas.Checks.MaximalArcs
import Canon.Lemmas.Cluster.MutationFinite.BorderedSurface
import Canon.Lemmas.Cluster.SurfaceMatrixArcs
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.IdealRealization.ModelPattern
import Canon.Lemmas.Surface.IdealTriangulationExistence
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.TriangulationRank
import Canon.Surface.IdealTriangulation.SkewAdjacency.Sanity
import Canon.Surface.PuncturedTriangulation.Sanity
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic
import Canon.Lemmas.NormalSurface.Tetrahedron

/-!
# Tests for surface quivers

The arcs of a triangulation are the edges that are sides of two triangles or twice of one.  Drawn
on the surface they are a maximal set of pairwise compatible arcs of Fomin, Shapiro and Thurston,
no two of them isotopic, every such set arises so, and there are `6 g + 3 b + 3 p + c - 6` arcs.
The matrix of a triangulation is skew-symmetric with entries at most two in absolute value and is
that of its restriction to the complement of the marked points, with the values of Example 4.3 of
these authors, also for the annulus of their Figure 11; it counts corners when no triangle is
self-folded. The Markov quiver, that example and the quiver `A₃` of the hexagon are surface quivers;
a quiver with three parallel arrows is not one, nor is the quiver without vertices, the unpunctured
triangle being excluded. Reading all triangles in the opposite sense gives a triangulation of the
same surface with the negative matrix. The matrices are those of the maximal sets of pairwise
compatible arcs.
-/

namespace Cluster

namespace SurfaceMatrixSanity

open scoped Manifold
open Checks.GluedTriangulation (closedEdge)
open Surface Surface.SkewAdjacencySanity

/-! ### Arcs and the matrix of a triangulation -/

section

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S P F E)

/-- The arcs are the edges that are two different sides. -/
theorem exists_arc_iff (e : E) :
    (∃ a : T.Arc, a.val = e) ↔
      ∃ p q : F × Fin 3, p ≠ q ∧ T.side p.1 p.2 = e ∧ T.side q.1 q.2 = e := by
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    obtain ⟨f, k, hfk⟩ := T.side_surjective e
    by_contra h
    refine he ⟨(f, k), hfk, fun q hq => ?_⟩
    by_contra hne
    exact h ⟨q, (f, k), hne, hq, hfk⟩
  · rintro ⟨p, q, hpq, hp, hq⟩
    exact ⟨⟨e, fun ⟨r, _, hu⟩ => hpq ((hu p hp).trans (hu q hq).symm)⟩, rfl⟩

/-- An arc is known by its edge. -/
theorem arc_ext {a b : T.Arc} (h : a.val = b.val) : a = b :=
  Subtype.ext h

variable [Fintype F] [DecidableEq E]

/-- The matrix is that of the triangulation of the complement of the marked points. -/
theorem signedAdjacency_eq_toIdealTriangulation (a b : T.Arc) :
    T.signedAdjacency a b =
      T.toIdealTriangulation.signedAdjacency ⟨a.val, a.property⟩ ⟨b.val, b.property⟩ :=
  rfl

/-- The matrix is skew-symmetric. -/
theorem signedAdjacency_skew (a b : T.Arc) :
    T.signedAdjacency b a = -T.signedAdjacency a b :=
  SkewAdjacencySanity.signedAdjacency_skew T.toIdealTriangulation a b

/-- The entries are at most two in absolute value. -/
theorem abs_signedAdjacency_le_two (a b : T.Arc) : |T.signedAdjacency a b| ≤ 2 :=
  SkewAdjacencySanity.abs_signedAdjacency_le_two T.toIdealTriangulation a b

end

/-! ### The arcs on the surface and their number -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- **The number of arcs is an invariant** of the surface with marked points, its rank. -/
theorem card_arc_eq_card_arc {P : Set S} {F' E' : Type*} (T : PuncturedIdealTriangulation S P F E)
    (T' : PuncturedIdealTriangulation S P F' E') : Nat.card T.Arc = Nat.card T'.Arc :=
  T.card_arc_eq T'

variable [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The rank formula**, Proposition 2.10 of Fomin, Shapiro and Thurston: on a compact surface of
genus `g` with `b` boundary circles, `p` punctures and `c` marked points on the boundary every
triangulation has `n = 6 g + 3 b + 3 p + c - 6` arcs. -/
theorem card_arc_add_six [IsManifold (𝓡∂ 2) 1 S] {P : Set S}
    (T : PuncturedIdealTriangulation S P F E) {g b : ℕ} (hS : IsOfType S g b 0) :
    Nat.card T.Arc + 6 = 6 * g + 3 * b + 3 * (P ∩ (𝓡∂ 2).interior S).ncard +
      (P ∩ (𝓡∂ 2).boundary S).ncard :=
  T.card_arc_add_six hS

variable {M : Finset S}

/-- The edges that are no arcs run in the boundary. -/
theorem closedEdge_subset_boundary_iff (T : PuncturedIdealTriangulation S (M : Set S) F E)
    (e : E) : closedEdge T e ⊆ (𝓡∂ 2).boundary S ↔ ¬ ∃ a : T.Arc, a.val = e :=
  Checks.GluedTriangulation.closedEdge_subset_boundary_iff T e

variable [CompactSpace S] [ConnectedSpace S]

/-- **The arcs of a triangulation are arcs in the sense of Definition 2.2 of Fomin, Shapiro and
Thurston**: drawn on the surface, each is a simple curve that cuts out no unpunctured monogon or
digon, different ones are not isotopic, and together they are a maximal set of pairwise compatible
arcs.  An arc ends at the two corners of its side. -/
theorem exists_isIdealTriangulation (T : PuncturedIdealTriangulation S (M : Set S) F E) :
    ∃ A : T.Arc → MarkedSurface.Arc (𝓡∂ 2) M, Function.Injective A ∧
      MarkedSurface.IsIdealTriangulation (Set.range A) ∧
      ∀ a, (A a).IsRepresentative (closedEdge T a.val) ∧ ∀ f k, T.side f k = a.val →
        (A a).ends = {T.faceMap f (triangleCorner k), T.faceMap f (triangleCorner (k + 1))} := by
  obtain ⟨A, hi, hA, hr⟩ := Checks.GluedTriangulation.exists_isIdealTriangulation T
  refine ⟨A, hi, hA, fun a => ⟨hr a, fun f k hk => ?_⟩⟩
  obtain ⟨hC, h⟩ := hr a
  rw [← h, ← T.closure_edgeSet_inter f k, hk, ← Checks.GluedTriangulation.closedEdge_eq_closure]
  rfl

/-- **The maximal sets of pairwise compatible arcs are the sets of arcs of triangulations**: on an
oriented surface with a triangulation the ideal triangulations of Fomin, Shapiro and Thurston are
those by glued triangles. -/
theorem isIdealTriangulation_iff_exists [IsManifold (𝓡∂ 2) 1 S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (T₀ : PuncturedIdealTriangulation S (M : Set S) F E)
    (𝒜 : Set (MarkedSurface.Arc (𝓡∂ 2) M)) :
    MarkedSurface.IsIdealTriangulation 𝒜 ↔
      ∃ (F E : Type) (T : PuncturedIdealTriangulation S (M : Set S) F E),
        𝒜 = {A | ∃ a : T.Arc, A.IsRepresentative (closedEdge T a.val)} :=
  Checks.GluedTriangulation.isIdealTriangulation_iff_exists o T₀ 𝒜

/-- **Loops are arcs**: a triangulation of the once-punctured torus has three arcs, and they are
three loops at the puncture, no two of them isotopic. -/
theorem card_arc_torus [IsManifold (𝓡∂ 2) 1 S] (hS : IsOfType S 1 0 0) {x : S}
    (T : PuncturedIdealTriangulation S (({x} : Finset S) : Set S) F E) :
    Nat.card T.Arc = 3 ∧ ∃ A : T.Arc → MarkedSurface.Arc (𝓡∂ 2) {x}, Function.Injective A ∧
      ∀ a, (A a).IsRepresentative (closedEdge T a.val) ∧ (A a).ends = {x} := by
  have hb : (𝓡∂ 2).boundary S = ∅ :=
    (boundary_eq_empty_iff _ finrank_euclideanSpace_fin).2 hS.isPlanarAt_of_closed
  refine ⟨?_, ?_⟩
  · have h := T.card_arc_add_six hS
    rw [← ModelWithCorners.compl_boundary, hb, Set.compl_empty, Set.inter_univ, Set.inter_empty,
      Set.ncard_empty] at h
    have hx : (({x} : Finset S) : Set S).ncard = 1 := Set.ncard_coe_finset _
    omega
  · obtain ⟨A, hi, -, hA⟩ := exists_isIdealTriangulation T
    refine ⟨A, hi, fun a => ⟨(hA a).1, ?_⟩⟩
    obtain ⟨f, k, hk⟩ := T.side_surjective a.val
    have hx : ∀ i, T.faceMap f (triangleCorner i) = x := fun i =>
      Finset.mem_singleton.1 (T.range_corner.subset ⟨(f, i), rfl⟩)
    rw [(hA a).2 f k hk, hx, hx, Set.pair_eq_singleton]

end

/-! ### Values -/

/-- In the once-punctured torus all three edges are arcs and give the Markov quiver. -/
theorem signedAdjacency_markov {S : Type*} [TopologicalSpace S] {P : Set S}
    (T : PuncturedIdealTriangulation S P (Fin 2) (Fin 3))
    (hT : T.side = SkewAdjacencySanity.torusSide) (a b : T.Arc) :
    T.signedAdjacency a b =
      (!![0, -2, 2; 2, 0, -2; -2, 2, 0] : Matrix (Fin 3) (Fin 3) ℤ) a.val b.val := by
  have key : (Matrix.of fun i j : Fin 3 => -∑ e ∈ enclosingEdges SkewAdjacencySanity.torusSide i,
      ∑ e' ∈ enclosingEdges SkewAdjacencySanity.torusSide j,
        Surface.skewAdjacency SkewAdjacencySanity.torusSide e e') =
      !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by decide
  rw [← key, Matrix.of_apply, ← hT]
  rfl

/-! ### Reading the triangles in the opposite sense -/

section

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}

/-- The triangle with the order of its corners reversed. -/
def flipCorners (x : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun j => x.1 (1 - j), fun _ => x.2.1 _,
    ((Equiv.subLeft (1 : Fin 3)).sum_comp x.1).trans x.2.2⟩

/-- Reversing the order of the corners twice does nothing. -/
theorem flipCorners_flipCorners (x : stdSimplex ℝ (Fin 3)) : flipCorners (flipCorners x) = x := by
  refine DFunLike.ext _ _ fun j => ?_
  change x.1 (1 - (1 - j)) = x.1 j
  rw [sub_sub_cancel]

/-- Reversing the order of the corners is continuous. -/
theorem continuous_flipCorners : Continuous flipCorners :=
  continuous_induced_rng.2
    (continuous_pi fun j => (continuous_apply (1 - j)).comp continuous_subtype_val)

/-- Glued points stay glued in the triangles with reversed corners. -/
theorem closedSideGlued_flipCorners {side : F → Fin 3 → E}
    {p q : (_ : F) × stdSimplex ℝ (Fin 3)} (h : ClosedSideGlued side p q) :
    ClosedSideGlued (fun f k => side f (-k))
      (⟨p.1, flipCorners p.2⟩ : (_ : F) × stdSimplex ℝ (Fin 3)) ⟨q.1, flipCorners q.2⟩ := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  have hc : ∀ k : Fin 3, 1 - (-k + 2) = k + 2 ∧ 1 - -k = k + 1 ∧ 1 - (-k + 1) = k := by decide
  refine ⟨-k, -l, fun he => hne ?_, by simpa using hs, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext (congrArg Prod.fst he :) (neg_injective (congrArg Prod.snd he :))
  · change p.2.1 (1 - (-k + 2)) = 0
    rw [(hc k).1]; exact hp
  · change q.2.1 (1 - (-l + 2)) = 0
    rw [(hc l).1]; exact hq
  · change q.2.1 (1 - -l) = p.2.1 (1 - (-k + 1))
    rw [(hc l).2.1, (hc k).2.2]; exact h2
  · change q.2.1 (1 - (-l + 1)) = p.2.1 (1 - -k)
    rw [(hc l).2.2, (hc k).2.1]; exact h1

/-- The glued space of the reversed triangles is the same space. -/
def flipHomeomorph (side : F → Fin 3 → E) :
    ClosedRealization (fun f k => side f (-k)) ≃ₜ ClosedRealization side where
  toFun := Quot.lift (fun p => ClosedRealization.mk side p.1 (flipCorners p.2)) fun p q h => by
    refine Quot.sound ?_
    have h' := closedSideGlued_flipCorners h
    simpa only [neg_neg] using h'
  invFun := Quot.lift (fun p => ClosedRealization.mk _ p.1 (flipCorners p.2)) fun _ _ h =>
    Quot.sound (closedSideGlued_flipCorners h)
  left_inv := fun z => by
    induction z using Quot.ind with
    | mk p =>
      exact congrArg (ClosedRealization.mk _ p.1) (flipCorners_flipCorners p.2)
  right_inv := fun z => by
    induction z using Quot.ind with
    | mk p =>
      exact congrArg (ClosedRealization.mk side p.1) (flipCorners_flipCorners p.2)
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun f => ?_)
    exact (ClosedRealization.continuous_mk side f).comp continuous_flipCorners
  continuous_invFun := by
    refine continuous_quot_lift _ (continuous_sigma fun f => ?_)
    exact (ClosedRealization.continuous_mk _ f).comp continuous_flipCorners

/-- The triangulation read in the opposite sense. -/
def opposite (T : PuncturedIdealTriangulation S P F E) :
    PuncturedIdealTriangulation S P F E where
  side := fun f k => T.side f (-k)
  finite_faces := T.finite_faces
  side_surjective := fun e => by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨f, -k, by rw [neg_neg]; exact h⟩
  side_le_two := fun p q r hpq hqr => by
    rcases T.side_le_two (p.1, -p.2) (q.1, -q.2) (r.1, -r.2) hpq hqr with h | h | h <;>
      simp only [Prod.mk.injEq, neg_inj] at h
    exacts [Or.inl (Prod.ext h.1 h.2), Or.inr (Or.inl (Prod.ext h.1 h.2)),
      Or.inr (Or.inr (Prod.ext h.1 h.2))]
  toHomeomorph := (flipHomeomorph T.side).trans T.toHomeomorph
  range_corner := by
    have hc : ∀ i : Fin 3, flipCorners (triangleCorner i) = triangleCorner (1 - i) := fun i => by
      refine DFunLike.ext _ _ fun j => ?_
      change (triangleCorner i : Fin 3 → ℝ) (1 - j) = (triangleCorner (1 - i) : Fin 3 → ℝ) j
      rw [triangleCorner_apply, triangleCorner_apply]
      have : (1 - j = i) ↔ (j = 1 - i) :=
        ⟨fun h => by rw [← h, sub_sub_cancel], fun h => by rw [h, sub_sub_cancel]⟩
      simp only [this]
    refine Eq.trans ?_ T.range_corner
    ext s
    constructor
    · rintro ⟨⟨f, i⟩, rfl⟩
      exact ⟨(f, 1 - i), congrArg (fun x => T.toHomeomorph (ClosedRealization.mk T.side f x))
        (hc i).symm⟩
    · rintro ⟨⟨f, i⟩, rfl⟩
      refine ⟨(f, 1 - i), ?_⟩
      have := hc (1 - i)
      rw [sub_sub_cancel] at this
      exact congrArg (fun x => T.toHomeomorph (ClosedRealization.mk T.side f x)) this

/-- Its boundary edges are the same. -/
theorem isBoundaryEdge_opposite (T : PuncturedIdealTriangulation S P F E) (e : E) :
    (opposite T).toIdealTriangulation.IsBoundaryEdge e ↔
      T.toIdealTriangulation.IsBoundaryEdge e := by
  let σ : F × Fin 3 ≃ F × Fin 3 := (Equiv.refl F).prodCongr (Equiv.neg _)
  exact (σ.existsUnique_congr fun {_} => Iff.rfl)

/-- The same arcs. -/
def oppositeArc (T : PuncturedIdealTriangulation S P F E) : T.Arc ≃ (opposite T).Arc :=
  Equiv.subtypeEquivRight fun e => (isBoundaryEdge_opposite T e).not.symm

variable [Fintype F] [DecidableEq E]

/-- **Reading clockwise for counterclockwise changes the sign of the matrix.** -/
theorem signedAdjacency_opposite (T : PuncturedIdealTriangulation S P F E) (a b : T.Arc) :
    (opposite T).signedAdjacency (oppositeArc T a) (oppositeArc T b) =
      -T.signedAdjacency a b := by
  have henc : ∀ e : E, enclosingEdges (fun f k => T.side f (-k)) e =
      enclosingEdges T.side e := by
    intro e
    have hc : ∀ k : Fin 3, -(-k - 1) = k + 1 ∧ -(-k - 1 + 1) = k ∧ -(-k - 1 + 2) = k + 2 := by
      decide
    have hfold : ∀ p : F × Fin 3, p ∈ foldedCorners T.side e ↔
        (p.1, -p.2 - 1) ∈ foldedCorners (fun f k => T.side f (-k)) e := by
      intro p
      simp only [foldedCorners, Finset.mem_filter, Finset.mem_univ, true_and, (hc p.2).1,
        (hc p.2).2.1, and_comm]
    have hinv : ∀ k : Fin 3, - (-k - 1) - 1 = k := by decide
    have hne : (foldedCorners (fun f k => T.side f (-k)) e).Nonempty ↔
        (foldedCorners T.side e).Nonempty := by
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨(p.1, -p.2 - 1), (hfold _).2 ?_⟩
        simpa only [hinv] using hp
      · rintro ⟨p, hp⟩
        exact ⟨_, (hfold p).1 hp⟩
    unfold enclosingEdges
    simp only [hne]
    split
    · ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(p.1, -p.2 - 1), (hfold _).2 (by simpa only [hinv] using hp), ?_⟩
        have : ∀ k : Fin 3, -k - 1 + 2 = -(k + 2) := by decide
        simp only [this]
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, (hfold p).1 hp, by simp only [(hc p.2).2.2]⟩
    · rfl
  change -∑ e ∈ enclosingEdges (fun f k => T.side f (-k)) a.val,
      ∑ e' ∈ enclosingEdges (fun f k => T.side f (-k)) b.val,
        Surface.skewAdjacency (fun f k => T.side f (-k)) e e' =
    - -∑ e ∈ enclosingEdges T.side a.val, ∑ e' ∈ enclosingEdges T.side b.val,
      Surface.skewAdjacency T.side e e'
  simp only [henc, skewAdjacency_reverse, Matrix.neg_apply, Finset.sum_neg_distrib]

end

/-! ### Surface quivers -/

section

variable {V W : Type*} {B : Matrix V V ℤ}

/-- Relabelling a surface quiver gives a surface quiver. -/
theorem isSurfaceMatrix_reindex (f : V ≃ W) (h : IsSurfaceMatrix B) :
    IsSurfaceMatrix (Matrix.reindex f f B) := by
  obtain ⟨S, i1, i2, i3, i4, i5, i6, o, M, F, A, i7, T, hM, e, he⟩ := h
  refine ⟨S, i1, i2, i3, i4, i5, i6, o, M, F, A, i7, T, hM, f.symm.trans e, ?_⟩
  rw [← he]
  ext a b
  simp

/-- The opposite of a surface quiver is a surface quiver. -/
theorem isSurfaceMatrix_neg (h : IsSurfaceMatrix B) : IsSurfaceMatrix (-B) := by
  obtain ⟨S, i1, i2, i3, i4, i5, i6, o, M, F, A, i7, T, hM, e, he⟩ := h
  refine ⟨S, i1, i2, i3, i4, i5, i6, o, M, F, A, i7, opposite T, hM,
    e.trans (oppositeArc T), ?_⟩
  ext a b
  obtain ⟨a, rfl⟩ := (oppositeArc T).surjective a
  obtain ⟨b, rfl⟩ := (oppositeArc T).surjective b
  classical
  rw [signedAdjacency_opposite T a b, ← he]
  simp

/-- The surface quivers are the quivers of the maximal sets of pairwise compatible arcs of bordered
surfaces, the arcs being taken up to isotopy. -/
theorem isSurfaceMatrix_iff_exists_arcs [DecidableEq V] (B : Matrix V V ℤ) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    IsSurfaceMatrix B ↔
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
        (_ : ConnectedSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
        (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S)
        (A : V → MarkedSurface.Arc (𝓡∂ 2) M),
        MarkedSurface.IsBordered o M ∧ Function.Injective A ∧
          MarkedSurface.IsIdealTriangulation (Set.range A) ∧
            MarkedSurface.IsSignedAdjacencyMatrix o A B :=
  Cluster.isSurfaceMatrix_iff_exists_arcs B

/-- A surface quiver is skew-symmetric. -/
theorem skew_of_isSurfaceMatrix (h : IsSurfaceMatrix B) (i j : V) : B j i = -B i j := by
  obtain ⟨S, _, _, _, _, _, _, o, M, F, A, _, T, -, e, he⟩ := h
  classical
  have := signedAdjacency_skew T (e i) (e j)
  rwa [← he, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    e.symm_apply_apply, e.symm_apply_apply] at this

/-- A surface quiver has at most two arrows between two vertices. -/
theorem abs_le_two_of_isSurfaceMatrix (h : IsSurfaceMatrix B) (i j : V) : |B i j| ≤ 2 := by
  obtain ⟨S, _, _, _, _, _, _, o, M, F, A, _, T, -, e, he⟩ := h
  classical
  have := abs_signedAdjacency_le_two T (e i) (e j)
  rwa [← he, Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply,
    e.symm_apply_apply] at this

/-- Three parallel arrows do not come from a triangulation. -/
theorem not_isSurfaceMatrix_three : ¬ IsSurfaceMatrix !![0, 3; -3, 0] := fun h => by
  have := abs_le_two_of_isSurfaceMatrix h 0 1
  norm_num at this

/-- A matrix that is not skew-symmetric does not come from a triangulation. -/
theorem not_isSurfaceMatrix_symm : ¬ IsSurfaceMatrix !![0, 1; 1, 0] := fun h => by
  have := skew_of_isSurfaceMatrix h 0 1
  norm_num at this

/-- A gluing of triangles with at least two arcs gives a surface quiver. -/
theorem isSurfaceMatrix_of_side {F E : Type} [Fintype F] [Finite E] (side : F → Fin 3 → E)
    (hs : SideLeTwo side) (hsurj : ∀ e, ∃ f k, side f k = e) (f₀ : F)
    (hconn : ∀ f, Relation.ReflTransGen (FaceLinked side) f f₀)
    (h2 : 2 ≤ Nat.card {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e})
    (hsph : Nat.card F = 2 → (∀ f k, ¬ IdealRealization.IsBoundarySide side f k) →
      Nat.card (Quot (Surface.CornerGlued side)) < 3)
    (v : V ≃ {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e})
    (hB : ∀ (_ : DecidableEq E) (a b : V), B a b =
      -∑ e ∈ enclosingEdges side (v a).val, ∑ e' ∈ enclosingEdges side (v b).val,
        Surface.skewAdjacency side e e') :
    IsSurfaceMatrix B := by
  have : ConnectedSpace (IdealRealization side) :=
    IdealRealization.connectedSpace_of_faceLinked f₀ hconn
  obtain ⟨S, i1, i2, i3, i4, i5, i6, o, M, T, hM, rfl⟩ :=
    exists_isBordered_of_side side hs hsurj h2 hsph
  refine ⟨S, i1, i2, i3, i4, i5, i6, o, M, F, E, inferInstance, T, hM, v, ?_⟩
  ext a b
  obtain ⟨a, rfl⟩ := v.surjective a
  obtain ⟨b, rfl⟩ := v.surjective b
  change B (v.symm (v a)) (v.symm (v b)) = _
  rw [v.symm_apply_apply, v.symm_apply_apply]
  classical
  exact hB _ a b

end

/-- Edges `g i` that are all the edges lying on two sides, named by their indices. -/
noncomputable def arcEquiv {F E : Type} {n : ℕ} (side : F → Fin 3 → E) (g : Fin n → E)
    (hg : Function.Injective g) (h : ∀ i, ¬ ∃! p : F × Fin 3, side p.1 p.2 = g i)
    (hall : ∀ e, (∃ i, g i = e) ∨ ∃! p : F × Fin 3, side p.1 p.2 = e) :
    Fin n ≃ {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} :=
  Equiv.ofBijective (fun i => ⟨g i, h i⟩) ⟨fun _ _ hij => hg (congrArg Subtype.val hij),
    fun e => ((hall e.val).resolve_right e.property).imp fun _ hi => Subtype.ext hi⟩

/-- The labelling of the hexagon cut by three diagonals from one of its vertices. -/
def hexagonSide : Fin 4 → Fin 3 → Fin 9 :=
  ![![0, 1, 6], ![6, 2, 7], ![7, 3, 8], ![8, 4, 5]]

/-- The quiver of type `A₃` with a linear orientation is a surface quiver: that of the hexagon. -/
theorem isSurfaceMatrix_A₃ : IsSurfaceMatrix !![0, 1, 0; -1, 0, 1; 0, -1, 0] := by
  refine isSurfaceMatrix_of_side hexagonSide (by unfold SideLeTwo; decide) (by decide) 0 ?_ ?_
    (fun h => by simp at h) (arcEquiv hexagonSide ![6, 7, 8] (by decide)
      (by unfold ExistsUnique; decide) (by unfold ExistsUnique; decide)) ?_
  · intro f
    have hl : ∀ f : Fin 4, FaceLinked hexagonSide f (![0, 0, 1, 2] f) := by
      unfold FaceLinked
      decide
    fin_cases f
    · exact .refl
    · exact .single (hl 1)
    · exact (Relation.ReflTransGen.single (hl 2)).tail (hl 1)
    · exact ((Relation.ReflTransGen.single (hl 3)).tail (hl 2)).tail (hl 1)
  · rw [← Nat.card_congr (arcEquiv hexagonSide ![6, 7, 8] (by decide)
      (by unfold ExistsUnique; decide) (by unfold ExistsUnique; decide)), Nat.card_fin]
    norm_num
  · have key : (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) =
        Matrix.of fun i j => -∑ e ∈ enclosingEdges hexagonSide (![6, 7, 8] i),
          ∑ e' ∈ enclosingEdges hexagonSide (![6, 7, 8] j),
            Surface.skewAdjacency hexagonSide e e' := by decide
    intro d a b
    convert congrFun₂ key a b
    rw [Subsingleton.elim d]
    rfl

/-- The labelling of a once-punctured digon by a triangle folded along the radius `0`, with loop
`1`, and the triangle between this loop and the boundary. -/
def digonSide : Fin 2 → Fin 3 → Fin 4 := ![![1, 0, 0], ![1, 2, 3]]

/-- Two vertices without an arrow are a surface quiver, that of the once-punctured digon: the
folded radius stands for its loop, which is no neighbour of itself. -/
theorem isSurfaceMatrix_zero_two : IsSurfaceMatrix !![0, 0; 0, 0] := by
  refine isSurfaceMatrix_of_side digonSide (by unfold SideLeTwo; decide) (by decide) 0 ?_ ?_
    (fun _ h => absurd ?_ (h 1 1)) (arcEquiv digonSide ![0, 1] (by decide)
      (by unfold ExistsUnique; decide) (by unfold ExistsUnique; decide)) ?_
  · intro f
    have hl : FaceLinked digonSide 1 0 := by
      unfold FaceLinked
      decide
    fin_cases f
    · exact .refl
    · exact .single hl
  · rw [← Nat.card_congr (arcEquiv digonSide ![0, 1] (by decide)
      (by unfold ExistsUnique; decide) (by unfold ExistsUnique; decide)), Nat.card_fin]
  · unfold IdealRealization.IsBoundarySide
    decide
  · have key : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.of fun i j => -∑ e ∈ enclosingEdges digonSide (![0, 1] i),
          ∑ e' ∈ enclosingEdges digonSide (![0, 1] j),
            Surface.skewAdjacency digonSide e e' := by decide
    intro d a b
    convert congrFun₂ key a b
    rw [Subsingleton.elim d]
    rfl

/-- **The Markov quiver is a surface quiver**: that of the once-punctured torus. -/
theorem isSurfaceMatrix_markov : IsSurfaceMatrix !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  refine isSurfaceMatrix_of_side SkewAdjacencySanity.torusSide
    (by unfold SideLeTwo; decide) (by decide) 0 ?_ ?_ ?_
    (arcEquiv SkewAdjacencySanity.torusSide id Function.injective_id
      (by unfold ExistsUnique; decide) (fun e => Or.inl ⟨e, rfl⟩)) ?_
  · intro f
    exact .single ⟨0, 0, rfl⟩
  · rw [← Nat.card_congr (arcEquiv SkewAdjacencySanity.torusSide id Function.injective_id
      (by unfold ExistsUnique; decide) (fun e => Or.inl ⟨e, rfl⟩)), Nat.card_fin]
    norm_num
  · intro _ _
    have hs : Subsingleton (Quot (Surface.CornerGlued SkewAdjacencySanity.torusSide)) := by
      have r : ∀ p : Fin 2 × Fin 3,
          Surface.CornerGlued SkewAdjacencySanity.torusSide p (p.1 + 1, p.2 + 1) := by
        unfold Surface.CornerGlued
        decide
      have h1 := Quot.sound (r (0, 0))
      have h2 := Quot.sound (r (1, 1))
      have h3 := Quot.sound (r (0, 2))
      have h4 := Quot.sound (r (1, 0))
      have h5 := Quot.sound (r (0, 1))
      have all : ∀ z, z = Quot.mk (Surface.CornerGlued SkewAdjacencySanity.torusSide) (0, 0) := by
        rintro ⟨⟨f, k⟩⟩
        fin_cases f <;> fin_cases k
        exacts [rfl, ((h1.trans h2).trans (h3.trans h4)).symm, (h1.trans h2).symm,
          ((h1.trans h2).trans h3).symm, h1.symm,
          (((h1.trans h2).trans (h3.trans h4)).trans h5).symm]
      exact ⟨fun x y => (all x).trans (all y).symm⟩
    have := Finite.card_le_one_iff_subsingleton.2 hs
    omega
  · have key : (!![0, -2, 2; 2, 0, -2; -2, 2, 0] : Matrix (Fin 3) (Fin 3) ℤ) =
        Matrix.of fun i j => -∑ e ∈ enclosingEdges SkewAdjacencySanity.torusSide i,
          ∑ e' ∈ enclosingEdges SkewAdjacencySanity.torusSide j,
            Surface.skewAdjacency SkewAdjacencySanity.torusSide e e' := by decide
    intro d a b
    convert congrFun₂ key a b
    rw [Subsingleton.elim d]
    rfl

/-- The triangle is a disc. -/
private theorem nonempty_homeomorph_triangle_closedBall :
    Nonempty (stdSimplex ℝ (Fin 3) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ)) :=
    ⟨EuclideanSpace.equiv (Fin 2) ℝ⟩
  let g : stdSimplex ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x => L.symm (fun i : Fin 2 => x.1 i.castSucc)
  have hg₀ : Continuous fun (x : stdSimplex ℝ (Fin 3)) (i : Fin 2) => x.1 i.castSucc :=
    continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val
  have hg : Continuous g := L.symm.continuous.comp hg₀
  have hgi : Function.Injective g := fun x y h => by
    have h' := congrFun (L.symm.injective h)
    have h0 : x.1 0 = y.1 0 := h' 0
    have h1 : x.1 1 = y.1 1 := h' 1
    have hx : ∑ i, x.1 i = 1 := x.2.2
    have hy : ∑ i, y.1 i = 1 := y.2.2
    rw [Fin.sum_univ_three] at hx hy
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · change x.1 2 = y.1 2
      linarith
  have hr : ∀ v, v ∈ Set.range g ↔ 0 ≤ L v 0 ∧ 0 ≤ L v 1 ∧ L v 0 + L v 1 ≤ 1 := fun v => by
    constructor
    · rintro ⟨x, rfl⟩
      have hx : ∑ i, x.1 i = 1 := x.2.2
      rw [Fin.sum_univ_three] at hx
      have h2 : 0 ≤ x.1 2 := x.2.1 2
      have hL : L (g x) = fun i : Fin 2 => x.1 i.castSucc := L.apply_symm_apply _
      rw [hL]
      change 0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ x.1 0 + x.1 1 ≤ 1
      exact ⟨x.2.1 0, x.2.1 1, by linarith⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨![L v 0, L v 1, 1 - L v 0 - L v 1], fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i
        · exact h0
        · exact h1
        · change 0 ≤ 1 - L v 0 - L v 1
          linarith
      · refine (Fin.sum_univ_three _).trans ?_
        change L v 0 + L v 1 + (1 - L v 0 - L v 1) = 1
        ring
      · refine L.injective ((L.apply_symm_apply _).trans (funext fun i => ?_))
        fin_cases i <;> rfl
  have hc : Convex ℝ (Set.range g) := by
    intro v hv w hw a b ha hb hab
    obtain ⟨v0, v1, v2⟩ := (hr v).1 hv
    obtain ⟨w0, w1, w2⟩ := (hr w).1 hw
    have hL : ∀ i, L (a • v + b • w) i = a * L v i + b * L w i := fun i => by
      rw [map_add, map_smul, map_smul]
      rfl
    rw [hr, hL, hL]
    refine ⟨add_nonneg (mul_nonneg ha v0) (mul_nonneg hb w0),
      add_nonneg (mul_nonneg ha v1) (mul_nonneg hb w1), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left v2 ha, mul_le_mul_of_nonneg_left w2 hb]
  have hi : (interior (Set.range g)).Nonempty := by
    have hL : ∀ i, Continuous fun v => L v i := fun i => (continuous_apply i).comp L.continuous
    refine ⟨L.symm (fun _ => 1 / 4), mem_interior.2
      ⟨{v | 0 < L v 0 ∧ 0 < L v 1 ∧ L v 0 + L v 1 < 1},
        fun v hv => (hr v).2 ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩, ?_, ?_⟩⟩
    · exact (isOpen_lt continuous_const (hL 0)).inter
        ((isOpen_lt continuous_const (hL 1)).inter
          (isOpen_lt ((hL 0).add (hL 1)) continuous_const))
    · rw [Set.mem_setOf_eq, L.apply_symm_apply]
      norm_num
  obtain ⟨h, -, hh, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi
    (isCompact_range hg).isBounded
  rw [(isCompact_range hg).isClosed.closure_eq] at hh
  let f : stdSimplex ℝ (Fin 3) → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x => ⟨h (g x), hh.subset ⟨g x, ⟨x, rfl⟩, rfl⟩⟩
  have hf : Continuous f := (h.continuous.comp hg).subtype_mk _
  have hfi : Function.Injective f := fun x y hxy =>
    hgi (h.injective (congrArg Subtype.val hxy))
  have hfs : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hh.symm.subset hv
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hf⟩

/-- The quiver without vertices is not a surface quiver: a triangulation without arcs would be
the unpunctured triangle, which is excluded. -/
theorem not_isSurfaceMatrix_empty : ¬ IsSurfaceMatrix !![] := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  rintro ⟨S, _, _, _, _, _, _, o, M, F, A, _, T, hM, e, -⟩
  have hside : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2 := by
    intro p q hpq
    by_contra hne
    obtain ⟨a, -⟩ := (exists_arc_iff T _).2 ⟨p, q, hne, hpq, rfl⟩
    exact (e.symm a).elim0
  have hinj : ∀ {f f' : F} {x y : stdSimplex ℝ (Fin 3)},
      T.toHomeomorph (ClosedRealization.mk T.side f x) =
        T.toHomeomorph (ClosedRealization.mk T.side f' y) → f = f' ∧ x = y := fun h =>
    PuncturedTriangulationSanity.mk_injective_of_injective T.side hside
      (T.toHomeomorph.injective h)
  let φ : F → stdSimplex ℝ (Fin 3) → S := fun f x =>
    T.toHomeomorph (ClosedRealization.mk T.side f x)
  have hφ : ∀ f, Continuous (φ f) := fun f =>
    T.toHomeomorph.continuous.comp (ClosedRealization.continuous_mk _ f)
  have : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have hcl : ∀ f, IsClosed (Set.range (φ f)) := fun f => (isCompact_range (hφ f)).isClosed
  obtain ⟨f₀, -⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm
    (Classical.arbitrary S))
  have huniv : Set.range (φ f₀) = Set.univ := by
    refine IsClopen.eq_univ ⟨hcl f₀, ?_⟩ (Set.range_nonempty _)
    have : Set.range (φ f₀) = (⋃ f ∈ ({f₀}ᶜ : Set F), Set.range (φ f))ᶜ := by
      ext s
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range, not_exists]
      constructor
      · rintro ⟨x, rfl⟩ f hf y hy
        exact hf (hinj hy).1
      · intro h
        obtain ⟨f, x, hx⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm s)
        have hs : φ f x = s := by simp [φ, hx]
        by_cases hf : f = f₀
        · exact ⟨x, hf ▸ hs⟩
        · exact absurd hs (h f hf x)
    rw [this]
    exact (Set.Finite.isClosed_biUnion (Set.toFinite _) fun f _ => hcl f).isOpen_compl
  let Φ : stdSimplex ℝ (Fin 3) ≃ₜ S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (φ f₀) ⟨fun x y h => (hinj h).2, Set.range_eq_univ.1 huniv⟩)
    (hφ f₀)
  obtain ⟨c⟩ := nonempty_homeomorph_triangle_closedBall
  have hd : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      Complex.orthonormalBasisOneI.repr.symm x ∈ Metric.closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  have d : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    Homeomorph.subtype Complex.orthonormalBasisOneI.repr.symm.toHomeomorph hd
  have hbd : (M : Set S) ∩ (𝓡∂ 2).boundary S = M := by
    refine Set.inter_eq_left.2 fun p hp => ?_
    obtain ⟨⟨f, k⟩, rfl⟩ := (Set.ext_iff.1 T.range_corner p).2 hp
    have hm := (T.closure_edgeSet_inter f k).symm.subset (Set.mem_insert _ _)
    rw [← Checks.GluedTriangulation.closedEdge_eq_closure] at hm
    exact (closedEdge_subset_boundary_iff T (T.side f k)).2
      (fun ⟨a, _⟩ => (e.symm a).elim0) hm.1
  have hint : (M : Set S) ∩ (𝓡∂ 2).interior S = ∅ := by
    rw [← hbd, Set.inter_assoc, ← ModelWithCorners.compl_interior, Set.compl_inter_self,
      Set.inter_empty]
  have hM3 : (M : Set S).ncard = 3 := by
    have : (M : Set S) = Set.range fun k => Φ (triangleCorner k) := by
      rw [← T.range_corner]
      ext p
      constructor
      · rintro ⟨⟨f, k⟩, rfl⟩
        obtain ⟨x, hx⟩ := Set.range_eq_univ.1 huniv (φ f (triangleCorner k))
        exact ⟨k, (congrArg Φ (hinj hx).2.symm).trans hx⟩
      · rintro ⟨k, rfl⟩
        exact ⟨(f₀, k), rfl⟩
    rw [this]
    exact (Set.ncard_range_of_injective
      (Φ.injective.comp PuncturedTriangulationSanity.triangleCorner_injective)).trans
        (Nat.card_fin 3)
  have := hM.ncard_ne_zero_of_triangle ⟨Φ.symm.trans (c.trans d)⟩ (by rw [hbd]; exact hM3)
  rw [hint, Set.ncard_empty] at this
  exact this rfl

end SurfaceMatrixSanity

end Cluster

namespace Supplements.SurfaceMatrixTests

open Cluster Surface Cluster.SurfaceMatrixSanity

/-- **Without self-folded triangles** every arc stands for itself: the entry at the arcs `a` and `b`
counts the corners of triangles at which `b` comes right after `a` going clockwise, minus those at
which it does so going counterclockwise. -/
theorem signedAdjacency_eq_sum_of_injective {S : Type*} [TopologicalSpace S] {P : Set S}
    {F E : Type*} [Fintype F] [DecidableEq E] (T : PuncturedIdealTriangulation S P F E)
    (h : ∀ f, Function.Injective (T.side f)) (a b : T.Arc) :
    T.signedAdjacency a b = ∑ f, ∑ k : Fin 3,
      ((if T.side f (k + 1) = a.val ∧ T.side f k = b.val then 1 else 0) -
        (if T.side f k = a.val ∧ T.side f (k + 1) = b.val then 1 else 0)) :=
  SkewAdjacencySanity.signedAdjacency_eq_sum_of_injective T.toIdealTriangulation h a b

/-- The labelling of a once-punctured square: a triangle folded along the radius `0`, with loop `1`,
and three more triangles, cut out by the loop and the arcs `2` and `3`. -/
def squareSide : Fin 4 → Fin 3 → Fin 8 :=
  ![![1, 0, 0], ![2, 1, 4], ![3, 7, 2], ![5, 6, 3]]

/-- **Self-folded triangles are needed**: the quiver of type `D₄` whose arrows all enter the middle
vertex is that of the once-punctured square, with a self-folded triangle. -/
theorem isSurfaceMatrix_D₄ :
    IsSurfaceMatrix !![0, 0, 1, 0; 0, 0, 1, 0; -1, -1, 0, -1; 0, 0, 1, 0] := by
  refine isSurfaceMatrix_of_side squareSide (by unfold SideLeTwo; decide) (by decide) 0 ?_ ?_
    (fun h => by simp at h) (arcEquiv squareSide (Fin.castAdd 4) (Fin.castAdd_injective 4 4)
      (by unfold ExistsUnique; decide) (by unfold ExistsUnique; decide)) ?_
  · intro f
    have hl : ∀ f : Fin 4, FaceLinked squareSide f (![0, 0, 1, 2] f) := by
      unfold FaceLinked
      decide
    fin_cases f
    · exact .refl
    · exact .single (hl 1)
    · exact (Relation.ReflTransGen.single (hl 2)).tail (hl 1)
    · exact ((Relation.ReflTransGen.single (hl 3)).tail (hl 2)).tail (hl 1)
  · rw [← Nat.card_congr (arcEquiv squareSide (Fin.castAdd 4) (Fin.castAdd_injective 4 4)
      (by unfold ExistsUnique; decide) (by unfold ExistsUnique; decide)), Nat.card_fin]
    norm_num
  · have key : (!![0, 0, 1, 0; 0, 0, 1, 0; -1, -1, 0, -1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ) =
        Matrix.of fun i j : Fin 4 => -∑ e ∈ enclosingEdges squareSide (i.castAdd 4),
          ∑ e' ∈ enclosingEdges squareSide (j.castAdd 4),
            Surface.skewAdjacency squareSide e e' := by decide
    intro d a b
    convert congrFun₂ key a b
    rw [Subsingleton.elim d]
    rfl

end Supplements.SurfaceMatrixTests

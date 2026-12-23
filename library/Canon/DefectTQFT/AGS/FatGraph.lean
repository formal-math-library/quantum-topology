import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.DefectTQFT.AGS.CurveMonodromy
import Canon.Manifold.Orientation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Fat graphs on surfaces

The surface of a gluing pattern is a thickening of a fat graph with one vertex: the vertex is a
point of the disc, the loop of a handle runs once along its band, and the cilium is the segment
from the vertex to the marked interval.  A fat graph on a surface with marked points, seen as
punctures, is an embedding of this thickening that leaves out plaquettes, closed discs with at most
one marked point each.

## Main definitions

* `DefectTQFT.AGS.basePoint P`: the vertex of the fat graph in the surface of `P`.
* `DefectTQFT.AGS.graphClassHom P`: the homomorphism from the free group on the loops to the
  fundamental group at the vertex.
* `DefectTQFT.AGS.IsPlaquette X`: `X` is a closed disc with at most one puncture inside.
* `DefectTQFT.AGS.IsFatGraphEmbedding o e`: `e` is a fat graph on the punctured surface oriented
  by `o`.
* `DefectTQFT.AGS.FatGraph P o`: the fat graphs with the pattern `P`.
* `DefectTQFT.AGS.IsSimpleLoopWord P w`: `w` is the class of a simple loop at the vertex.
* `DefectTQFT.AGS.IsCurveWordAlong e c w`: `w` represents the curve `c` along the map `e`.
* `DefectTQFT.AGS.IsCurveWord e c w`: `w` represents the curve `c` on the fat graph `e`.
-/

open scoped Manifold ContDiff
open Set FactorizationHomology

noncomputable section

namespace DefectTQFT.AGS

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The part of the plane over which the disc and the band `i` lie. -/
def sheetSet (i : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 < q 1 ∧ q 1 < 1} ∪ GluingPattern.markedInterval.band P i

theorem sheet_mem (i : Fin n) (q : sheetSet P i) :
    (q.1, ((i : ℕ) + 1 : ℝ) * min (q.1 1) 0) ∈ GluingPattern.points P := by
  rcases q.2 with h | h
  · exact Or.inl ⟨h.1, h.2, by simp [min_eq_right h.1.le]⟩
  · exact Or.inr ⟨i, h, rfl⟩

/-- The sheet made of the disc and the band `i`, as a map to the surface of `P`. -/
def sheet (i : Fin n) : C(sheetSet P i, GluingPattern.Carrier.{0} P) :=
  ⟨fun q => ULift.up ⟨(q.1, ((i : ℕ) + 1 : ℝ) * min (q.1 1) 0), sheet_mem P i q⟩,
    continuous_uliftUp.comp <| Continuous.subtype_mk
      (continuous_subtype_val.prodMk <| continuous_const.mul <|
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).min continuous_const) _⟩

/-- The vertex, in the plane. -/
def baseVec : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, 1 / 2]

/-- The vertex of the fat graph of `P`: the point `(0, 1/2)` of the disc. -/
def basePoint : GluingPattern.Carrier.{0} P :=
  ULift.up ⟨(baseVec, 0), Or.inl ⟨by norm_num [baseVec], by norm_num [baseVec], rfl⟩⟩

/-- The middle of the `k`-th interval of the lower edge of the disc, moved to the height `y`. -/
def footVec (k : Fin (2 * n)) (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(k : ℕ) + 1 / 2, y]

/-- The loop of the `i`-th handle in the plane: down the leg under the interval `P(i)`, along
the bar and up the leg under `P(i')`. -/
def planeLoop (i : Fin n) : Path baseVec baseVec :=
  ((((Path.segment baseVec (footVec (P.toEquiv (.inl i)) (1 / 2))).trans
    (Path.segment (footVec (P.toEquiv (.inl i)) (1 / 2))
      (footVec (P.toEquiv (.inl i)) (-3 / 2)))).trans
    (Path.segment (footVec (P.toEquiv (.inl i)) (-3 / 2))
      (footVec (P.toEquiv (.inr i)) (-3 / 2)))).trans
    (Path.segment (footVec (P.toEquiv (.inr i)) (-3 / 2))
      (footVec (P.toEquiv (.inr i)) (1 / 2)))).trans
    (Path.segment (footVec (P.toEquiv (.inr i)) (1 / 2)) baseVec)

theorem planeLoop_mem (i : Fin n) (t : unitInterval) : planeLoop P i t ∈ sheetSet P i := by
  have h : range (planeLoop P i) ⊆ sheetSet P i := by
    have hcoord : ∀ j : Fin 2, IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 2) => q j := fun j =>
      IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)
    have hstrip : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | 0 < q 1 ∧ q 1 < 1} :=
      (convex_halfSpace_gt (hcoord 1) 0).inter (convex_halfSpace_lt (hcoord 1) 1)
    have hs : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, (0 < a 1 ∧ a 1 < 1) → (0 < b 1 ∧ b 1 < 1) →
        range (Path.segment a b) ⊆ sheetSet P i := fun ha hb => by
      rw [Path.range_segment]
      exact (hstrip.segment_subset ha hb).trans subset_union_left
    have hleg : ∀ (e : Fin n ⊕ Fin n), (e = .inl i ∨ e = .inr i) →
        segment ℝ (footVec (P.toEquiv e) (1 / 2)) (footVec (P.toEquiv e) (-3 / 2)) ⊆
          sheetSet P i := by
      intro e he q hq
      have hc : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) |
          q 0 = ((P.toEquiv e : ℕ) : ℝ) + 1 / 2 ∧ q 1 ∈ Icc (-3 / 2 : ℝ) (1 / 2)} :=
        (convex_hyperplane (hcoord 0) _).inter ((convex_halfSpace_ge (hcoord 1) _).inter
          (convex_halfSpace_le (hcoord 1) _))
      obtain ⟨h0, h1, h1'⟩ := hc.segment_subset (by norm_num [footVec]) (by norm_num [footVec]) hq
      refine Or.inr ⟨by linarith, Or.inl ⟨by linarith, ?_⟩⟩
      rcases he with rfl | rfl
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    simp only [planeLoop, Path.trans_range, union_subset_iff]
    refine ⟨⟨⟨⟨hs (by norm_num [baseVec]) (by norm_num [footVec]), ?_⟩, ?_⟩, ?_⟩,
      hs (by norm_num [footVec]) (by norm_num [baseVec])⟩
    · rw [Path.range_segment]
      exact hleg _ (Or.inl rfl)
    · rw [Path.range_segment]
      intro q hq
      have hlt : ((P.toEquiv (.inl i) : ℕ) : ℝ) ≤ (P.toEquiv (.inr i) : ℕ) :=
        Nat.cast_le.2 (Fin.le_def.1 (P.lt' i).le)
      have hc : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 1 = -3 / 2 ∧
          q 0 ∈ Icc (((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2)
            (((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2)} :=
        (convex_hyperplane (hcoord 1) _).inter ((convex_halfSpace_ge (hcoord 0) _).inter
          (convex_halfSpace_le (hcoord 0) _))
      obtain ⟨h1, h0, h0'⟩ := hc.segment_subset ⟨by norm_num [footVec], by simp [footVec],
        by simp [footVec]; exact (P.lt' i).le⟩
        ⟨by norm_num [footVec], by simp [footVec]; exact (P.lt' i).le, by simp [footVec]⟩ hq
      exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, lt_of_lt_of_le (by linarith) h0,
        lt_of_le_of_lt h0' (by linarith)⟩⟩
    · rw [Path.range_segment, segment_symm]
      exact hleg _ (Or.inr rfl)
  exact h ⟨t, rfl⟩

/-- The loop of the `i`-th handle of the fat graph of `P`. -/
def handleLoop (i : Fin n) : Path (basePoint P) (basePoint P) where
  toFun t := sheet P i ⟨planeLoop P i t, planeLoop_mem P i t⟩
  continuous_toFun := (sheet P i).continuous.comp ((planeLoop P i).continuous.subtype_mk _)
  source' := by
    refine ULift.ext _ _ (Subtype.ext (Prod.ext (planeLoop P i).source ?_))
    show _ * min (planeLoop P i _ 1) 0 = (0 : ℝ)
    rw [(planeLoop P i).source]
    norm_num [baseVec]
  target' := by
    refine ULift.ext _ _ (Subtype.ext (Prod.ext (planeLoop P i).target ?_))
    show _ * min (planeLoop P i _ 1) 0 = (0 : ℝ)
    rw [(planeLoop P i).target]
    norm_num [baseVec]

/-- The homomorphism from the free group on the loops of the fat graph to the fundamental group
of the surface of `P` at the vertex; a product runs through its left factor first. -/
def graphClassHom :
    FreeGroup (Fin n) →* FundamentalGroup.Concat (GluingPattern.Carrier.{0} P) (basePoint P) :=
  FreeGroup.lift fun i => FundamentalGroup.Concat.mk (handleLoop P i)

/-- The cilium: the segment from the vertex to the marked interval, at the upper edge. -/
def cilium : Set (GluingPattern.Carrier.{0} P) :=
  {m | 1 / 2 ≤ m.down.1.1 1 ∧ m.down.1.1 0 = 0}

variable {P} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S]

/-- A plaquette: a closed disc, or a closed disc without an interior point, the marked point. -/
def IsPlaquette (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
    Nonempty (X ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}))

/-- `e` is a fat graph with one vertex on the surface `S` with punctures oriented by `o`: a smooth
open embedding of the thickened graph of `P`, with compact closure, under which the half-edges, in
their linear order, are met clockwise from the cilium for `o`, and which divides `S` into
plaquettes, each component of the complement being a closed disc with at most one puncture inside.
In the plane of the pattern the half-edges are met counterclockwise, so this says that `e` reverses
orientation, the plane having its standard one.  The compact closure says that no puncture is an
end of the thickened graph. -/
def IsFatGraphEmbedding (o : Manifold.Orientation (𝓡 2) S)
    (e : C(GluingPattern.Carrier.{0} P, S)) : Prop :=
  Topology.IsOpenEmbedding e ∧ IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ e ∧
    (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) (GluingPattern.atlas_eq_proj.{0} P)
      ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses o e ∧
    IsCompact (closure (range e)) ∧
    ∀ x ∈ (range e)ᶜ, IsPlaquette ↥(connectedComponentIn (range e)ᶜ x)

/-- A ciliated fat graph with one vertex and the pattern `P` on the surface `S` with marked points
taken out, oriented by `o`: the thickened graph embedded in `S`, dividing it into plaquettes with
at most one marked point each, the cyclic order of the half-edges at the vertex being that of the
orientation and their linear order the clockwise one from the cilium.

See more: alekseev-schomerus-representation-theory-chern p.38
See more: alekseev-grosse-schomerus-i p.21
See more: alekseev-grosse-schomerus-i p.8
Convention: one vertex, as for AS's generators; given by a ribbon neighbourhood; marked points are punctures of `S`, ≤ 1 inside each plaquette, a disc; cyclic order cut at the cilium: `i ≤ j` if (cilium, i, j) clockwise for `o`, counterclockwise in `P`'s plane, so `e` reverses; loops: first foot to second. -/
structure FatGraph [T2Space S] (P : Surface.GluingPattern n)
    (o : Manifold.Orientation (𝓡 2) S) where
  /-- The map from the thickened graph. -/
  toMap : C(GluingPattern.Carrier.{0} P, S)
  /-- It is the embedding of a fat graph. -/
  isFatGraphEmbedding : IsFatGraphEmbedding o toMap

variable (P) in
/-- The element `w` of the free group on the loops of `P` is simple: the class of a simple loop at
the vertex which meets the cilium only there, the vertex standing for a base point on the
boundary.

See more: standard textbooks
Convention: a simple element of the fundamental group based on the boundary, reached from the vertex along the cilium; either direction of the loop, and the trivial element, that of a small circle, included. -/
def IsSimpleLoopWord (w : FreeGroup (Fin n)) : Prop :=
  ∃ γ : Path (basePoint P) (basePoint P),
    FundamentalGroup.Concat.mk γ = graphClassHom P w ∧
      InjOn γ (Ico 0 1) ∧ ∀ t, γ t ∈ cilium P → t = 0 ∨ t = 1

/-- The element `w` of the free group on the loops of `P` represents the closed curve `c` along
the map `e`: the image of a loop of its class is freely homotopic to a simple parametrisation
of `c`. -/
def IsCurveWordAlong (e : C(GluingPattern.Carrier.{0} P, S)) (c : Set S) (w : FreeGroup (Fin n)) :
    Prop :=
  ∃ (γ : Path (basePoint P) (basePoint P)) (x : S) (δ : Path x x)
    (β : Path (e (basePoint P)) x),
    FundamentalGroup.Concat.mk γ = graphClassHom P w ∧
    InjOn δ (Ico 0 1) ∧ range δ = c ∧
    (γ.map e.continuous).Homotopic ((β.trans δ).trans β.symm)

/-- The element `w` of the free group on the loops of the fat graph `e` represents the circle `c`
of the punctured surface: its image in the fundamental group lies in the conjugacy class that `c`
defines.

See more: alekseev-schomerus-representation-theory-chern p.16
See more: alekseev-schomerus-representation-theory-chern p.17
Convention: for any one-vertex pattern, the standard one having the generators `l_ν`, `a_i`, `b_i`; `S` is the punctured surface; any word of any element of the conjugacy class (p.16), the circle taken with either orientation. -/
def IsCurveWord [T2Space S] {o : Manifold.Orientation (𝓡 2) S} (e : FatGraph P o) (c : Set S)
    (w : FreeGroup (Fin n)) : Prop :=
  IsCurveWordAlong e.toMap c w

end DefectTQFT.AGS

/-
Patterns of triangles on a surface, and their barycentric flags.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation

/-!
# Patterns of triangles on a surface

A pattern is a finite family of triangles with ordered vertices that covers a closed surface and
is glued along edges in pairs, keeping the orders.  Two triangles may share any number of
vertices and edges, so the double of a part of a page of an open book is a pattern.

## Main definitions

* `FieldTheoryResults.Orbifold.SurfacePattern S`: patterns of triangles on `S`.
* `FieldTheoryResults.Orbifold.SurfacePattern.IsSmooth`: smooth germs at the centres with their signs.
* `FieldTheoryResults.Orbifold.spanMap V`: the affine map of simplices with the vertices `V`.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.step_transfer`: a point of an edge read on the other side.
-/

open Set Function
open scoped Manifold ContDiff Topology
open Relation (EqvGen)
open Manifold.WhitneyPlane (planeOrientation)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The points with weights `y` at the points `V` of a simplex. -/
def spanMap {n m : ℕ} (V : Fin n → stdSimplex ℝ (Fin m)) :
    C(stdSimplex ℝ (Fin n), stdSimplex ℝ (Fin m)) where
  toFun y := ⟨fun r => ∑ l, y l * V l r,
    fun r => Finset.sum_nonneg fun l _ => mul_nonneg (y.2.1 l) ((V l).2.1 r), by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun r => continuous_finsetSum _ fun l _ =>
      (((continuous_apply l).comp continuous_subtype_val).mul continuous_const)) _

/-- The coordinates of the point with given weights. -/
theorem spanMap_apply {n m : ℕ} (V : Fin n → stdSimplex ℝ (Fin m)) (y : stdSimplex ℝ (Fin n))
    (r : Fin m) : spanMap V y r = ∑ l, y l * V l r :=
  rfl

/-- Weights pushed along a map span the same point. -/
theorem spanMap_map {n n' m : ℕ} (V : Fin n' → stdSimplex ℝ (Fin m)) (f : Fin n → Fin n')
    (y : stdSimplex ℝ (Fin n)) (r : Fin m) :
    spanMap V (stdSimplex.map f y) r = ∑ a, y a * V (f a) r := by
  rw [spanMap_apply, ← Finset.sum_fiberwise Finset.univ f fun a => y a * V (f a) r]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- The permutation of three vertices that takes `p` to `q` and keeps the order of the others. -/
def edgeTransfer (p q : Fin 3) : Equiv.Perm (Fin 3) :=
  (finSuccEquiv' p).trans (finSuccEquiv' q).symm

/-- The transfer takes `p` to `q`. -/
theorem edgeTransfer_self (p q : Fin 3) : edgeTransfer p q p = q := by
  simp [edgeTransfer]

/-- The transfer keeps the order of the other two vertices. -/
theorem edgeTransfer_succAbove (p q : Fin 3) (l : Fin 2) :
    edgeTransfer p q (p.succAbove l) = q.succAbove l := by
  simp [edgeTransfer]

/-- Transfers back and forth cancel. -/
theorem edgeTransfer_trans (p q : Fin 3) (r : Fin 3) :
    edgeTransfer q p (edgeTransfer p q r) = r := by
  simp [edgeTransfer]

/-- A finite family of ordered triangles that covers a closed surface, glued in pairs along
edges, with signs that the orders of glued edges respect. -/
structure SurfacePattern (S : BordismB.ClosedOrientedManifold 2) where
  /-- The number of triangles. -/
  card : ℕ
  /-- The triangles. -/
  tri : Fin card → C(stdSimplex ℝ (Fin 3), S.carrier)
  /-- Whether the order of the vertices agrees with the orientation. -/
  positive : Fin card → Bool
  /-- The edge glued to an edge, an edge being known by the opposite vertex. -/
  mate : Fin card × Fin 3 → Fin card × Fin 3
  /-- The gluing is mutual. -/
  mate_mate : ∀ a, mate (mate a) = a
  /-- No edge is glued to itself. -/
  mate_ne : ∀ a, mate a ≠ a
  /-- Glued edges agree, vertex by vertex in increasing order. -/
  tri_edge : ∀ a (q : stdSimplex ℝ (Fin 2)),
    tri a.1 (stdSimplex.map a.2.succAbove q) =
      tri (mate a).1 (stdSimplex.map (mate a).2.succAbove q)
  /-- Glued edges are run through in opposite senses. -/
  direction : ∀ a, (positive a.1 == (a.2 == 1)) = !(positive (mate a).1 == ((mate a).2 == 1))
  /-- Equal points are identified by the gluing. -/
  glued : ∀ x x' : Fin card × stdSimplex ℝ (Fin 3), tri x.1 x.2 = tri x'.1 x'.2 →
    EqvGen (fun z z' => ∃ k q, z.2 = stdSimplex.map (Fin.succAbove k) q ∧
      z' = ((mate (z.1, k)).1, stdSimplex.map (mate (z.1, k)).2.succAbove q)) x x'
  /-- The triangles cover the surface. -/
  surjective : ∀ p, ∃ i x, tri i x = p
  /-- The vertices of each triangle are distinct. -/
  vertex_injective : ∀ i, Injective fun l => tri i (stdSimplex.vertex l)

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)

/-- A point of an edge and the same point on the glued edge. -/
def Step (x x' : Fin P.card × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ k q, x.2 = stdSimplex.map (Fin.succAbove k) q ∧
    x' = ((P.mate (x.1, k)).1, stdSimplex.map (P.mate (x.1, k)).2.succAbove q)

/-- Equal points are joined by steps. -/
theorem eqvGen_step {x x' : Fin P.card × stdSimplex ℝ (Fin 3)}
    (h : P.tri x.1 x.2 = P.tri x'.1 x'.2) : EqvGen P.Step x x' :=
  P.glued x x' h

/-- A step does not move the point of the surface. -/
theorem tri_eq_of_step {x x' : Fin P.card × stdSimplex ℝ (Fin 3)} (h : P.Step x x') :
    P.tri x.1 x.2 = P.tri x'.1 x'.2 := by
  obtain ⟨k, q, hx, rfl⟩ := h
  rw [hx]
  exact P.tri_edge (x.1, k) q

/-- Steps back are steps. -/
theorem step_symm {x x' : Fin P.card × stdSimplex ℝ (Fin 3)} (h : P.Step x x') :
    P.Step x' x := by
  obtain ⟨k, q, hx, rfl⟩ := h
  refine ⟨(P.mate (x.1, k)).2, q, rfl, ?_⟩
  rw [Prod.mk.eta, P.mate_mate]
  exact Prod.ext rfl hx

/-- The vertex opposite the glued edge. -/
def opposite (a : Fin P.card × Fin 3) : Equiv.Perm (Fin 3) :=
  edgeTransfer a.2 (P.mate a).2

/-- A point of an edge, read in the neighbouring triangle. -/
theorem step_transfer {i : Fin P.card} {x : stdSimplex ℝ (Fin 3)} {k : Fin 3} (hk : x k = 0) :
    P.Step (i, x) ((P.mate (i, k)).1, stdSimplex.map (P.opposite (i, k)) x) := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq k x hk
  refine ⟨k, q, rfl, Prod.ext rfl ?_⟩
  show stdSimplex.map _ (stdSimplex.map _ q) = _
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f q) (funext fun l => edgeTransfer_succAbove _ _ l)

/-- The germ of a triangle at its centre. -/
def centreGerm (i : Fin P.card) (z : ℝ × ℝ) : S.carrier :=
  open scoped Classical in
  if h : (![1 / 3 + z.1, 1 / 3 + z.2, 1 / 3 - z.1 - z.2] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) then
    P.tri i ⟨_, h⟩
  else P.tri i (stdSimplex.vertex 0)

/-- The triangles are smooth at their centres, with their signs. -/
structure IsSmooth : Prop where
  /-- The germs are local diffeomorphisms. -/
  isLocalDiffeomorphAt : ∀ i,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (P.centreGerm i) 0
  /-- They keep or reverse the orientation as their signs say. -/
  preservesAt : ∀ i, (if P.positive i then
      Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation
    else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      S.orientation (P.centreGerm i) 0

end SurfacePattern

end FieldTheoryResults.Orbifold

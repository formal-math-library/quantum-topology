/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.CWComplex.Classical.SurfaceSkeleton

/-!
# Graphs made of arcs

Finitely many arcs in a Hausdorff space that meet at most at their ends form a graph.

## Main definitions

* `ComplementaryLemmas.ArcGraph`: points of a space and arcs between them.
* `ComplementaryLemmas.ArcGraph.cwComplex`: the graph that they form.

## Main results

* `ComplementaryLemmas.ArcGraph.src_eq`: where an oriented edge starts.
* `ComplementaryLemmas.ArcGraph.valency_eq`: the valency of a vertex.
-/

open Set Metric Topology Topology.CWComplex

universe u

noncomputable section

namespace ComplementaryLemmas

/-- Points of a space, indexed by `V`, and arcs between them, indexed by `E`.  The label of a point
tells which vertex it is, or on which arc it lies. -/
structure ArcGraph (X V E : Type u) [TopologicalSpace X] where
  /-- The vertices. -/
  vertex : V → X
  /-- The arcs, parametrised by the interval from `-1` to `1`. -/
  arc : E → ℝ → X
  /-- The vertex where an arc starts, and the vertex where the reversed arc starts. -/
  start : E × Bool → V
  /-- The vertex or the arc to which a point belongs. -/
  label : X → V ⊕ E
  /-- The parameter of a point of an arc. -/
  param : E → X → ℝ
  continuous_arc (e : E) : Continuous (arc e)
  continuousOn_param (e : E) : ContinuousOn (param e) (arc e '' Ioo (-1) 1)
  arc_neg_one (e : E) : arc e (-1) = vertex (start (e, true))
  arc_one (e : E) : arc e 1 = vertex (start (e, false))
  label_vertex (v : V) : label (vertex v) = .inl v
  label_arc (e : E) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : label (arc e s) = .inr e
  param_arc (e : E) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : param e (arc e s) = s

namespace ArcGraph

/-- The open unit ball of dimension one is the open interval. -/
theorem mem_ball_iff {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ x 0 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_one, Real.norm_eq_abs, abs_lt,
    mem_Ioo]

/-- The closed unit ball of dimension one is the closed interval. -/
theorem mem_closedBall_iff {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ x 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs, abs_le, mem_Icc]

/-- The unit sphere of dimension zero has two points. -/
theorem eq_or_eq_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    x 0 = -1 ∨ x 0 = 1 := by
  have h₁ := mem_closedBall_iff.1 (sphere_subset_closedBall hx)
  have h₂ : x 0 ∉ Ioo (-1 : ℝ) 1 := fun h =>
    (mem_ball.1 (mem_ball_iff.2 h)).ne (mem_sphere.1 hx)
  by_contra! h
  exact h₂ ⟨lt_of_le_of_ne h₁.1 h.1.symm, lt_of_le_of_ne h₁.2 h.2⟩

variable {X V E : Type u} [TopologicalSpace X] (A : ArcGraph X V E)

/-- The union of the arcs and vertices. -/
def carrier : Set X := range A.vertex ∪ ⋃ e, A.arc e '' Ioo (-1) 1

/-- The index types of the cells. -/
def Cell (V E : Type u) : ℕ → Type u
  | 0 => V
  | 1 => E
  | _ + 2 => PEmpty

/-- The characteristic map of an arc. -/
def edgeMap (e : E) : PartialEquiv (Fin 1 → ℝ) X where
  toFun x := A.arc e (x 0)
  invFun p _ := A.param e p
  source := ball 0 1
  target := A.arc e '' Ioo (-1) 1
  map_source' x hx := ⟨x 0, mem_ball_iff.1 hx, rfl⟩
  map_target' := by
    rintro _ ⟨s, hs, rfl⟩
    rw [A.param_arc e hs]
    exact mem_ball_iff.2 hs
  left_inv' x hx := by
    funext i
    rw [Subsingleton.elim i 0]
    exact A.param_arc e (mem_ball_iff.1 hx)
  right_inv' := by
    rintro _ ⟨s, hs, rfl⟩
    exact congrArg (A.arc e) (A.param_arc e hs)

/-- The characteristic maps of the cells. -/
def cellMap : (n : ℕ) → Cell V E n → PartialEquiv (Fin n → ℝ) X
  | 0, v => PartialEquiv.single ![] (A.vertex v)
  | 1, e => A.edgeMap e
  | _ + 2, i => i.elim

/-- The image of an open arc. -/
theorem image_edgeMap_ball (e : E) : A.edgeMap e '' ball 0 1 = A.arc e '' Ioo (-1) 1 :=
  (A.edgeMap e).image_source_eq_target

/-- An arc ends at vertices. -/
theorem exists_edgeMap_eq (e : E) {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    ∃ v, A.vertex v = A.edgeMap e x := by
  rcases eq_or_eq_of_mem_sphere hx with h | h
  · exact ⟨_, (A.arc_neg_one e).symm.trans (congrArg (A.arc e) h.symm)⟩
  · exact ⟨_, (A.arc_one e).symm.trans (congrArg (A.arc e) h.symm)⟩

/-- The cells of the graph are told apart by the labels of their points. -/
theorem pairwiseDisjoint : (univ : Set (Σ n, Cell V E n)).PairwiseDisjoint fun c =>
    A.cellMap c.1 c.2 '' ball 0 1 := by
  have h₀ (v : V) : A.label '' (PartialEquiv.single (![] : Fin 0 → ℝ) (A.vertex v) '' ball 0 1) ⊆
      {.inl v} := by
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact A.label_vertex v
  have h₁ (e : E) : A.label '' (A.edgeMap e '' ball 0 1) ⊆ {.inr e} := by
    rw [image_edgeMap_ball]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact A.label_arc e hs
  have h {s t : Set X} {a b : V ⊕ E} (hs : A.label '' s ⊆ {a}) (ht : A.label '' t ⊆ {b})
      (hab : a ≠ b) : Disjoint s t :=
    disjoint_left.2 fun p hp hp' => hab ((hs ⟨p, hp, rfl⟩).symm.trans (ht ⟨p, hp', rfl⟩))
  rintro ⟨_ | _ | n, i⟩ - ⟨_ | _ | m, j⟩ - hij
  · exact h (h₀ i) (h₀ j) fun he => hij (by cases he; rfl)
  · exact h (h₀ i) (h₁ j) Sum.inl_ne_inr
  · exact j.elim
  · exact h (h₁ i) (h₀ j) Sum.inr_ne_inl
  · exact h (h₁ i) (h₁ j) fun he => hij (by cases he; rfl)
  · exact j.elim
  all_goals exact i.elim

/-- The graph that the arcs form. -/
@[reducible] def cwComplex [Finite V] [Finite E] : CWComplex A.carrier :=
  CWComplex.mkFinite A.carrier (Cell V E) A.cellMap
    (Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm]
      exact (inferInstance : IsEmpty PEmpty)⟩)
    (fun | 0 => ‹Finite V› | 1 => ‹Finite E› | _ + 2 => (inferInstance : Finite PEmpty.{u + 1}))
    (fun
      | 0, _ => by
        ext x
        simp [cellMap, Subsingleton.elim x 0]
      | 1, _ => rfl
      | _ + 2, i => i.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, e => ((A.continuous_arc e).comp (continuous_apply 0)).continuousOn
      | _ + 2, i => i.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, e => continuousOn_pi.2 fun _ => A.continuousOn_param e
      | _ + 2, i => i.elim)
    A.pairwiseDisjoint
    (fun
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton]
      | 1, e => fun x hx =>
        have ⟨v, hv⟩ := A.exists_edgeMap_eq e hx
        mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨v, 0, by simp, hv⟩⟩
      | _ + 2, i => i.elim)
    (by
      ext p
      constructor
      · intro hp
        obtain ⟨n, hp⟩ := mem_iUnion.1 hp
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
        match n, i with
        | 0, v => exact .inl ⟨v, rfl⟩
        | 1, e =>
          by_cases h : x ∈ ball 0 1
          · exact .inr (mem_iUnion.2 ⟨e, x 0, mem_ball_iff.1 h, rfl⟩)
          · exact .inl (A.exists_edgeMap_eq e (mem_sphere.2 (le_antisymm hx (not_lt.1 h))))
        | _ + 2, i => exact i.elim
      · rintro (⟨v, rfl⟩ | hp)
        · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨v, 0, by simp, rfl⟩⟩
        · obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.1 hp
          exact mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨e, fun _ => s,
            mem_closedBall_iff.2 (Ioo_subset_Icc_self hs), rfl⟩⟩)

/-- Different vertices are different points. -/
theorem vertex_injective : Function.Injective A.vertex := fun v w h =>
  Sum.inl_injective ((A.label_vertex v).symm.trans ((congrArg A.label h).trans (A.label_vertex w)))

section Graph

variable [Finite V] [Finite E]

attribute [local instance] cwComplex

/-- The arcs form a finite graph. -/
theorem finite : RelCWComplex.Finite A.carrier :=
  CWComplex.finite_mkFinite A.carrier (Cell V E) A.cellMap _ _ _ _ _ _ _ _

/-- The arcs form a graph. -/
theorem isGraph [T2Space X] : IsGraph A.carrier where
  isEmpty_cell n hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (inferInstance : IsEmpty PEmpty)

/-- The vertex `v` as a cell of the graph. -/
def toVertex (v : V) : cell A.carrier 0 := v

/-- The arc `e`, with a direction, as an oriented edge of the graph. -/
def toEdge (e : E) (b : Bool) : OrientedEdge A.carrier := (e, b)

/-- The point of a vertex. -/
theorem map_toVertex (v : V) (x : Fin 0 → ℝ) : map 0 (A.toVertex v) x = A.vertex v := rfl

/-- The starting point of an arc. -/
theorem src_toEdge (e : E) (b : Bool) : ((A.toEdge e b).src : X) = A.vertex (A.start (e, b)) := by
  cases b
  · exact A.arc_one e
  · exact A.arc_neg_one e

/-- A directed arc ends where the reversed arc starts. -/
theorem tgt_eq_iff (ε : OrientedEdge A.carrier) (v : V) :
    (ε.tgt : X) = map 0 (A.toVertex v) ![] ↔ A.start (ε.1, !ε.2) = v :=
  (A.src_toEdge ε.1 !ε.2).congr_left.trans A.vertex_injective.eq_iff

/-- The vertices of the graph. -/
theorem vertices_eq : vertices A.carrier = range A.vertex := by
  ext p
  refine mem_iUnion.trans (exists_congr fun v => ⟨?_, fun h => ⟨0, by simp, h⟩⟩)
  rintro ⟨x, -, h⟩
  exact h

/-- The open edges of the graph are the open arcs. -/
theorem openCell_eq (e : cell A.carrier 1) : openCell 1 e = A.arc e '' Ioo (-1) 1 :=
  A.image_edgeMap_ball e

/-- The valency of a vertex is the number of directed arcs that start there. -/
theorem valency_toVertex (v : V) :
    valency (A.toVertex v) = ENat.card {ε : E × Bool // A.start ε = v} :=
  ENat.card_congr (Equiv.subtypeEquivRight fun ε => by
    rw [map_toVertex]
    exact (A.src_toEdge ε.1 ε.2).congr_left.trans A.vertex_injective.eq_iff)

end Graph

end ArcGraph

end ComplementaryLemmas

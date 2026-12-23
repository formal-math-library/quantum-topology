/-
The space of a graph with discs attached along closed walks.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Topology.AttachedBalls
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# The space of a graph with two-cells

The space of a graph has a point for each vertex and an interval for each edge.  A walk is a path in
this space.  Discs attached along closed walks make it the space of a two-dimensional complex.

## Main definitions

* `SimpleGraph.Realization`: the space of a graph.
* `SimpleGraph.walkPath`: the path of a walk.
* `SimpleGraph.RealizationWith`: the space of a graph with discs attached along closed walks.
-/

open Metric Set Topology unitInterval

universe u

namespace AttachedBalls

/-- The diameter of the closed unit ball that begins at a boundary point. -/
noncomputable def diameter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : sphere (0 : E) 1) : Path (sphereToBall z) (sphereToBall (-z)) where
  toFun t := ⟨(1 - 2 * t : ℝ) • (z : E), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one,
      Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by norm_num)

/-- Two boundary points of an interval are equal or opposite. -/
theorem eq_or_eq_neg (z w : sphere (0 : ℝ) 1) : w = z ∨ w = -z := by
  have h : |(w : ℝ)| = |(z : ℝ)| :=
    (mem_sphere_zero_iff_norm.1 w.2).trans (mem_sphere_zero_iff_norm.1 z.2).symm
  exact (abs_eq_abs.1 h).imp Subtype.ext Subtype.ext

/-- The boundary of an interval is finite. -/
theorem finite_sphere : Finite (sphere (0 : ℝ) 1) := by
  rw [Real.sphere_eq_pair 0 zero_le_one]
  infer_instance

/-- A loop as a map of the boundary of the disc: it takes `exp (2πit)` to the value of the loop at
`t`. -/
noncomputable def loopMap {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) :
    C(sphere (0 : ℂ) 1, X) :=
  (FundamentalGroup.exists_circleMap γ).choose

/-- The values of the map of a loop. -/
theorem loopMap_exp {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) (t : I) :
    loopMap γ (Circle.exp (2 * Real.pi * t)) = γ t :=
  (FundamentalGroup.exists_circleMap γ).choose_spec t

end AttachedBalls

namespace SimpleGraph

open AttachedBalls

/-- The vertices of a graph as the points of a discrete space. -/
structure VertexSpace (V : Type u) : Type u where
  /-- The vertex. -/
  vertex : V

variable {V : Type u} (G : SimpleGraph V)

instance : TopologicalSpace (VertexSpace V) := ⊥

instance : DiscreteTopology (VertexSpace V) := ⟨rfl⟩

/-- The ends of an edge, as a map of the boundary of the interval `[-1, 1]`. -/
noncomputable def edgeEnds (e : G.edgeSet) : C(sphere (0 : ℝ) 1, VertexSpace V) where
  toFun z := ⟨if (z : ℝ) < 0 then e.1.out.1 else e.1.out.2⟩
  continuous_toFun := by
    have := finite_sphere
    exact continuous_of_discreteTopology

/-- The **space of a graph**: the vertices, joined by an interval for each edge. -/
abbrev Realization : Type u :=
  AttachedBalls G.edgeEnds

/-- The point of a vertex. -/
noncomputable def vertexPoint (v : V) : G.Realization :=
  base G.edgeEnds ⟨v⟩

variable {G} {a b : V}

open Classical in
/-- The end of the interval of an edge from `a` to `b` that is attached to `a`. -/
noncomputable def edgeStart (_ : G.Adj a b) : sphere (0 : ℝ) 1 :=
  if s(a, b).out = (a, b) then -1 else 1

/-- The ordered pair of an edge has its ends in one of the two orders. -/
theorem out_eq (a b : V) : s(a, b).out = (a, b) ∨ s(a, b).out = (b, a) := by
  have h : s(s(a, b).out.1, s(a, b).out.2) = s(a, b) := Quot.out_eq _
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [.inl (Prod.ext h1 h2), .inr (Prod.ext h1 h2)]

/-- The two directions of an edge begin at opposite ends. -/
theorem edgeStart_symm (h : G.Adj a b) : edgeStart h.symm = -edgeStart h := by
  have hab : (a, b) ≠ (b, a) := fun e => h.ne (congrArg Prod.fst e)
  unfold edgeStart
  rw [Sym2.eq_swap]
  rcases out_eq a b with h1 | h1
  · rw [if_pos h1, if_neg (h1.trans_ne hab), neg_neg]
  · rw [if_pos h1, if_neg (h1.trans_ne hab.symm)]

/-- The start of an edge from `a` to `b` is attached to `a`. -/
theorem edgeEnds_edgeStart (h : G.Adj a b) : G.edgeEnds ⟨s(a, b), h⟩ (edgeStart h) = ⟨a⟩ := by
  have hab : (b, a) ≠ (a, b) := fun e => h.ne (congrArg Prod.snd e)
  unfold edgeStart
  change VertexSpace.mk (if _ then _ else _) = _
  rcases out_eq a b with h1 | h1
  · rw [if_pos h1, h1]
    norm_num
  · rw [if_neg (h1.trans_ne hab), h1]
    norm_num

/-- The two directions of an edge belong to the same edge. -/
theorem edge_symm (h : G.Adj a b) : (⟨s(b, a), h.symm⟩ : G.edgeSet) = ⟨s(a, b), h⟩ :=
  Subtype.ext Sym2.eq_swap

/-- The other end of an edge from `a` to `b` is attached to `b`. -/
theorem edgeEnds_neg_edgeStart (h : G.Adj a b) :
    G.edgeEnds ⟨s(a, b), h⟩ (-edgeStart h) = ⟨b⟩ := by
  rw [← edgeStart_symm, ← edge_symm, edgeEnds_edgeStart]

/-- Each end of the interval of an edge is the start of the edge, in one of the two directions. -/
theorem exists_edgeStart_eq (e : G.edgeSet) (z : sphere (0 : ℝ) 1) :
    ∃ (a b : V) (h : G.Adj a b), e = ⟨s(a, b), h⟩ ∧ z = edgeStart h := by
  have he : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq _
  have h : G.Adj e.1.out.1 e.1.out.2 := G.mem_edgeSet.1 (by rw [he]; exact e.2)
  have he' : e = ⟨s(e.1.out.1, e.1.out.2), h⟩ := Subtype.ext he.symm
  rcases eq_or_eq_neg (edgeStart h) z with hz | hz
  · exact ⟨_, _, h, he', hz⟩
  · exact ⟨_, _, h.symm, he'.trans (edge_symm h).symm, hz.trans (edgeStart_symm h).symm⟩

/-- The path along the interval of an edge. -/
noncomputable def edgePath (h : G.Adj a b) : _root_.Path (G.vertexPoint a) (G.vertexPoint b) :=
  ((diameter (edgeStart h)).map (cell G.edgeEnds ⟨s(a, b), h⟩).continuous).cast
    ((cell_sphereToBall _ _).trans (congrArg (base _) (edgeEnds_edgeStart h))).symm
    ((cell_sphereToBall _ _).trans (congrArg (base _) (edgeEnds_neg_edgeStart h))).symm

/-- The path of an edge in the other direction is the reversed path. -/
theorem edgePath_symm (h : G.Adj a b) : edgePath h.symm = (edgePath h).symm := by
  ext t
  refine (congrArg (fun e => cell G.edgeEnds e (diameter (edgeStart h.symm) t)) (edge_symm h)).trans
    (congrArg (cell G.edgeEnds ⟨s(a, b), h⟩) (Subtype.ext ?_))
  change (1 - 2 * t : ℝ) • (edgeStart h.symm : ℝ) = (1 - 2 * (σ t) : ℝ) • (edgeStart h : ℝ)
  rw [edgeStart_symm h, coe_neg_sphere, unitInterval.coe_symm_eq]
  simp only [smul_eq_mul]
  ring

/-- The path of a walk: it runs along the edges of the walk one after the other. -/
noncomputable def walkPath :
    ∀ {a b : V}, G.Walk a b → _root_.Path (G.vertexPoint a) (G.vertexPoint b)
  | _, _, .nil => _root_.Path.refl _
  | _, _, .cons h p => (edgePath h).trans (walkPath p)

/-- The **space of a two-complex**: the space of a graph with a disc attached along each closed walk
in `F`. -/
abbrev RealizationWith (F : ∀ u, Set (G.Walk u u)) : Type u :=
  AttachedBalls fun c : Σ u, F u => loopMap (walkPath c.2.1)

/-- The map of the space of the graph to the space of the two-complex. -/
noncomputable abbrev toRealizationWith (F : ∀ u, Set (G.Walk u u)) :
    C(G.Realization, RealizationWith F) :=
  base _

end SimpleGraph

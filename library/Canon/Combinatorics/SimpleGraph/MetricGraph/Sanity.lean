/-
Tests for the metric realisation of a graph.
-/
import Canon.Combinatorics.SimpleGraph.MetricGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tests for the realisation of a graph

Vertices have their distance in the graph, edges are isometric to the unit interval, a point of
the realisation lies on an edge, and in the path with two edges the midpoints of the edges are at
distance one.
-/

namespace SimpleGraph.MetricGraphSanity

open Set MetricGraph
open scoped ENNReal

variable {V : Type*} {G : SimpleGraph V}

/-- The point at parameter `t` of an edge. -/
noncomputable def edgePoint {u v : V} (h : G.Adj u v) (t : Icc (0 : ℝ) 1) : MetricGraph G :=
  ⟨Finsupp.single u (1 - (t : ℝ)) + Finsupp.single v (t : ℝ), u, v, Or.inr h,
    ⟨t, t.2, rfl⟩, ⟨t, t.2, rfl⟩⟩

theorem halfTotal_eq_of_segment {p q : MetricGraph G} {u v : V} {s t : ℝ} (hne : u ≠ v)
    (hp : p.1 = Finsupp.single u (1 - s) + Finsupp.single v s)
    (hq : q.1 = Finsupp.single u (1 - t) + Finsupp.single v t) :
    halfTotal p q = ENNReal.ofReal |s - t| := by
  classical
  have hd : p.1 - q.1 = Finsupp.single u (t - s) + Finsupp.single v (s - t) := by
    ext i
    rw [hp, hq]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  change ENNReal.ofReal (((p.1 - q.1).sum fun _ r => |r|) / 2) = _
  rw [hd, Finsupp.sum_add_index_of_disjoint (by
      rw [Finset.disjoint_left]
      intro i hi hi'
      have h1 := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
      have h2 := Finset.mem_singleton.1 (Finsupp.support_single_subset hi')
      exact hne (h1 ▸ h2)),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  rw [abs_sub_comm t s]
  congr 1
  ring

theorem edist_eq (p q : MetricGraph G) : EDist.edist p q = pathEDist p q := rfl

theorem halfTotal_le_edist (p q : MetricGraph G) : halfTotal p q ≤ EDist.edist p q := by
  rw [edist_eq]
  refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, _⟩ => ?_
  simpa [h0, hn] using halfTotal_le_brokenLength x n

theorem edist_le_halfTotal {p q : MetricGraph G} (h : G.InCommonEdge p.1 q.1) :
    EDist.edist p q ≤ halfTotal p q := by
  rw [edist_eq]
  refine (pathEDist_le (n := 1) (x := fun i => if i = 0 then p else q)
    ⟨rfl, rfl, fun i hi => ?_⟩).trans (by simp [brokenLength])
  obtain rfl : i = 0 := by omega
  simpa using h

/-- Each edge is isometric to the unit interval. -/
theorem edist_edgePoint {u v : V} (h : G.Adj u v) (s t : Icc (0 : ℝ) 1) :
    EDist.edist (edgePoint h s) (edgePoint h t) = ENNReal.ofReal |(s : ℝ) - t| := by
  have hh : halfTotal (edgePoint h s) (edgePoint h t) = ENNReal.ofReal |(s : ℝ) - t| :=
    halfTotal_eq_of_segment h.ne rfl rfl
  exact le_antisymm ((edist_le_halfTotal ⟨u, v, Or.inr h, ⟨s, s.2, rfl⟩, ⟨t, t.2, rfl⟩⟩).trans_eq hh)
    (hh ▸ halfTotal_le_edist _ _)

/-- The value of an integer-valued function at a point, by linear interpolation. -/
noncomputable def interpolate (f : V → ℝ) (p : MetricGraph G) : ℝ :=
  Finsupp.linearCombination ℝ f p.1

theorem abs_interpolate_sub_le (f : V → ℝ) (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1)
    {p q : MetricGraph G} (h : G.InCommonEdge p.1 q.1) :
    ENNReal.ofReal |interpolate f p - interpolate f q| ≤ halfTotal p q := by
  obtain ⟨u, v, huv, ⟨s, -, hp⟩, ⟨t, -, hq⟩⟩ := h
  rcases eq_or_ne u v with rfl | hne
  · have : p.1 = q.1 := by
      rw [← hp, ← hq]
      simp
    simp [interpolate, this]
  · rw [halfTotal_eq_of_segment hne hp.symm hq.symm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [interpolate, ← hp, ← hq, map_add, Finsupp.linearCombination_single, smul_eq_mul]
    rw [show (1 - s) * f u + s * f v - ((1 - t) * f u + t * f v) = (s - t) * (f v - f u) by ring,
      abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((abs_sub_comm _ _).trans_le (hf u v (huv.resolve_left hne)))

theorem abs_interpolate_sub_le_edist (f : V → ℝ) (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1)
    (p q : MetricGraph G) :
    ENNReal.ofReal |interpolate f p - interpolate f q| ≤ EDist.edist p q := by
  rw [edist_eq]
  refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, hs⟩ => ?_
  subst h0 hn
  have key : ∀ m ≤ n, ENNReal.ofReal |interpolate f (x 0) - interpolate f (x m)| ≤
      brokenLength m x := by
    intro m hm
    induction m with
    | zero => simp [brokenLength]
    | succ m ih =>
      rw [brokenLength, Finset.sum_range_succ]
      refine le_trans ?_ (add_le_add (ih (by omega)) (abs_interpolate_sub_le f hf (hs m (by omega))))
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  exact key n le_rfl

theorem interpolate_ofVertex (f : V → ℝ) (v : V) :
    interpolate f (ofVertex (G := G) v) = f v := by
  simp [interpolate, ofVertex, Finsupp.linearCombination_single]

theorem edist_ofVertex_le_walk {a b : V} (w : G.Walk a b) :
    EDist.edist (ofVertex (G := G) a) (ofVertex b) ≤ (w.length : ℝ≥0∞) := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    refine (edist_triangle _ (ofVertex b) _).trans ?_
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, add_comm (w.length : ℝ≥0∞), Nat.cast_one]
    refine add_le_add ?_ ih
    have h0 : ofVertex (G := G) a = edgePoint h ⟨0, by simp⟩ :=
      Subtype.ext (by simp [ofVertex, edgePoint])
    have h1 : ofVertex (G := G) b = edgePoint h ⟨1, by simp⟩ :=
      Subtype.ext (by simp [ofVertex, edgePoint])
    rw [h0, h1, edist_edgePoint]
    simp

/-- In a connected graph the distance of two vertices is their distance in the graph. -/
theorem edist_ofVertex (hG : G.Connected) (a b : V) :
    EDist.edist (ofVertex (G := G) a) (ofVertex b) = (G.dist a b : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := (hG a b).exists_walk_length_eq_dist
    exact hw ▸ edist_ofVertex_le_walk w
  · refine le_trans ?_ (abs_interpolate_sub_le_edist (fun v => (G.dist a v : ℝ)) (fun x y h => ?_) _ _)
    · rw [interpolate_ofVertex, interpolate_ofVertex, SimpleGraph.dist_self]
      simp
    · have h1 := hG.dist_triangle (u := a) (v := x) (w := y)
      have h2 := hG.dist_triangle (u := a) (v := y) (w := x)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h1
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at h2
      have h1 : (G.dist a y : ℝ) ≤ (G.dist a x : ℝ) + 1 := by exact_mod_cast h1
      have h2 : (G.dist a x : ℝ) ≤ (G.dist a y : ℝ) + 1 := by exact_mod_cast h2
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The two ends of the path with one edge are at distance one. -/
theorem edist_path_two :
    EDist.edist (ofVertex (G := SimpleGraph.pathGraph 2) 0) (ofVertex 1) = 1 := by
  have h : (SimpleGraph.pathGraph 2).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  rw [edist_ofVertex (SimpleGraph.pathGraph_connected 1), SimpleGraph.dist_eq_one_iff_adj.2 h,
    Nat.cast_one]

/-- The two ends of the path with two edges are at distance two. -/
theorem edist_path_three :
    EDist.edist (ofVertex (G := SimpleGraph.pathGraph 3) 0) (ofVertex 2) = 2 := by
  refine le_antisymm ?_ (le_trans ?_ (abs_interpolate_sub_le_edist
    (fun v : Fin 3 => ((v : ℕ) : ℝ)) (fun a b h => ?_) _ _))
  · have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
    exact (edist_ofVertex_le_walk (Walk.cons h01 (Walk.cons h12 Walk.nil))).trans (by simp [Walk.length_cons])
  · simp [interpolate_ofVertex]
  · fin_cases a <;> fin_cases b <;> revert h <;> simp [SimpleGraph.pathGraph_adj] <;> norm_num

/-- Vertices in different components are infinitely far apart. -/
theorem edist_ofVertex_eq_top {a b : V} (h : ¬ G.Reachable a b) :
    EDist.edist (ofVertex (G := G) a) (ofVertex b) = ⊤ := by
  classical
  refine ENNReal.eq_top_of_forall_nnreal_le fun N => ?_
  refine le_trans ?_ (abs_interpolate_sub_le_edist
    (fun v => if G.Reachable a v then 0 else (N : ℝ)) (fun x y hxy => ?_) _ _)
  · simp [interpolate_ofVertex, h]
  · simp [show G.Reachable a x ↔ G.Reachable a y from
      ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩]

/-- Every point of the realisation is a vertex or a point of an edge. -/
theorem exists_eq_ofVertex_or_edgePoint (p : MetricGraph G) :
    (∃ v, p = ofVertex v) ∨ ∃ u v, ∃ h : G.Adj u v, ∃ t, p = edgePoint h t := by
  obtain ⟨u, v, rfl | h, ⟨t, ht, hp⟩, -⟩ := p.2
  · exact Or.inl ⟨u, Subtype.ext (by simp [ofVertex, ← hp])⟩
  · exact Or.inr ⟨u, v, h, ⟨t, ht⟩, Subtype.ext hp.symm⟩

/-- The metric graph of a single vertex is a single point. -/
theorem eq_ofVertex_of_unit (p : MetricGraph (⊥ : SimpleGraph Unit)) : p = ofVertex () := by
  rcases exists_eq_ofVertex_or_edgePoint p with ⟨v, rfl⟩ | ⟨u, v, h, -⟩
  · rfl
  · exact h.elim

/-- In the path with two edges the midpoints of the edges are at distance one. -/
theorem edist_midpoints :
    EDist.edist (edgePoint (G := SimpleGraph.pathGraph 3) (u := 0) (v := 1) (by simp [SimpleGraph.pathGraph_adj])
        ⟨1 / 2, by norm_num, by norm_num⟩)
      (edgePoint (G := SimpleGraph.pathGraph 3) (u := 1) (v := 2) (by simp [SimpleGraph.pathGraph_adj])
        ⟨1 / 2, by norm_num, by norm_num⟩) = 1 := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  refine le_antisymm ?_ ?_
  · refine (edist_triangle _ (edgePoint h01 ⟨1, by simp⟩) _).trans ?_
    have e : edgePoint h01 ⟨1, by simp⟩ = edgePoint h12 ⟨0, by simp⟩ :=
      Subtype.ext (by simp [edgePoint])
    rw [edist_edgePoint, e, edist_edgePoint, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    norm_num
  · refine le_trans ?_ (abs_interpolate_sub_le_edist
      (fun v : Fin 3 => ((v : ℕ) : ℝ)) (fun a b h => ?_) _ _)
    · simp [interpolate, edgePoint, Finsupp.linearCombination_single]
      norm_num
    · fin_cases a <;> fin_cases b <;> revert h <;> simp [SimpleGraph.pathGraph_adj] <;> norm_num

end SimpleGraph.MetricGraphSanity

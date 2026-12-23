/-
The metric realisation of a simple graph with unit edges.
-/
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Data.ENNReal.Real
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The realisation of a graph as a length space

A point of the realisation of a graph is recorded by its barycentric coordinates: a vertex `v` is
the indicator function of `v`, and the point at parameter `t` of the edge from `u` to `v` is
`(1 - t) u + t v`.  Two points of one closed edge are at distance `|s - t|`, which is half the sum
of the absolute differences of their coordinates.  The distance of any two points is the infimum
of the lengths of broken lines that join them, each piece of which lies in one closed edge.

## Main definitions

* `SimpleGraph.MetricGraph G`: the realisation of `G` bundled with its path distance, an extended
  metric space in which every edge has length one.  Points of different components are infinitely far apart.
-/

open Set
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The closed segment of coordinate functions between the vertices `u` and `v`. -/
def closedEdge (u v : V) : Set (V →₀ ℝ) :=
  (fun t : ℝ => Finsupp.single u (1 - t) + Finsupp.single v t) '' Icc 0 1

/-- Two coordinate functions lie in one closed edge of `G`, an isolated vertex counting as a
degenerate edge. -/
def InCommonEdge (p q : V →₀ ℝ) : Prop :=
  ∃ u v, (u = v ∨ G.Adj u v) ∧ p ∈ closedEdge u v ∧ q ∈ closedEdge u v

/-- The barycentric coordinates of the vertices and of the points of the edges of `G`. -/
def RealisationPoint : Type _ :=
  {p : V →₀ ℝ // G.InCommonEdge p p}

namespace MetricGraph

variable {G}

/-- Half the sum of the absolute differences of the coordinates of two points; on a closed edge
it is the difference of the parameters. -/
noncomputable def halfTotal (p q : RealisationPoint G) : ℝ≥0∞ :=
  ENNReal.ofReal (((p.1 - q.1).sum fun _ r => |r|) / 2)

theorem halfTotal_comm (p q : RealisationPoint G) : halfTotal p q = halfTotal q p := by
  have h : q.1 - p.1 = -(p.1 - q.1) := (neg_sub _ _).symm
  simp only [halfTotal, h]
  rw [Finsupp.sum_neg_index (fun _ => abs_zero)]
  simp

/-- The points `x 0, …, x n` are the corners of a broken line from `p` to `q`: each piece lies in
one closed edge. -/
def IsBrokenLine (p q : RealisationPoint G) (n : ℕ) (x : ℕ → RealisationPoint G) : Prop :=
  x 0 = p ∧ x n = q ∧ ∀ i < n, G.InCommonEdge (x i).1 (x (i + 1)).1

/-- The length of a broken line, the sum of the lengths of its pieces. -/
noncomputable def brokenLength (n : ℕ) (x : ℕ → RealisationPoint G) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, halfTotal (x i) (x (i + 1))

/-- The path metric of the realisation: the infimum of the lengths of the broken lines. -/
noncomputable def pathEDist (p q : RealisationPoint G) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (x : ℕ → RealisationPoint G) (_ : IsBrokenLine p q n x), brokenLength n x

theorem pathEDist_le {p q : RealisationPoint G} {n : ℕ} {x : ℕ → RealisationPoint G}
    (h : IsBrokenLine p q n x) : pathEDist p q ≤ brokenLength n x :=
  iInf_le_of_le n (iInf_le_of_le x (iInf_le _ h))

theorem pathEDist_self (p : RealisationPoint G) : pathEDist p p = 0 :=
  le_antisymm ((pathEDist_le (n := 0) (x := fun _ => p)
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).trans (by simp [brokenLength])) bot_le

theorem pathEDist_comm_le (p q : RealisationPoint G) : pathEDist p q ≤ pathEDist q p := by
  refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, hs⟩ => ?_
  refine (pathEDist_le (n := n) (x := fun i => x (n - i))
    ⟨by simpa using hn, by simpa using h0, fun i hi => ?_⟩).trans (le_of_eq ?_)
  · obtain ⟨u, v, huv, hp, hq⟩ := hs (n - (i + 1)) (by omega)
    have e : n - (i + 1) + 1 = n - i := by omega
    rw [e] at hq
    exact ⟨u, v, huv, hq, hp⟩
  · rw [brokenLength, brokenLength, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have e1 : n - (n - 1 - i) = i + 1 := by omega
    have e2 : n - (n - 1 - i + 1) = i := by omega
    simp only [e1, e2, halfTotal_comm (x (i + 1))]

theorem pathEDist_triangle (p q r : RealisationPoint G) :
    pathEDist p r ≤ pathEDist p q + pathEDist q r := by
  simp only [pathEDist, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun m => le_iInf fun y => le_iInf fun hy => le_iInf fun n => le_iInf fun x =>
    le_iInf fun hx => ?_
  obtain ⟨y0, ym, ys⟩ := hy
  obtain ⟨x0, xn, xs⟩ := hx
  let z : ℕ → RealisationPoint G := fun i => if i < n then x i else y (i - n)
  have hz : ∀ i ≤ n, z i = x i := fun i hi => by
    rcases hi.lt_or_eq with h | h
    · simp [z, h]
    · simp [z, h, y0, xn]
  have hz' : ∀ i, z (n + i) = y i := fun i => by simp [z]
  refine iInf_le_of_le (n + m) (iInf_le_of_le z (iInf_le_of_le
    ⟨by rw [hz 0 (Nat.zero_le _), x0], by rw [hz', ym], fun i hi => ?_⟩ (le_of_eq ?_)))
  · by_cases h : i < n
    · rw [hz i h.le, hz (i + 1) h]
      exact xs i h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [hz', Nat.add_assoc, hz']
      exact ys j (by omega)
  · simp only [brokenLength, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [hz i hi.le, hz (i + 1) hi]
    · exact Finset.sum_congr rfl fun i _ => by rw [hz', Nat.add_assoc, hz']

theorem sum_abs_nonneg (f : V →₀ ℝ) : 0 ≤ f.sum fun _ r => |r| :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem halfTotal_triangle (p q r : RealisationPoint G) :
    halfTotal p r ≤ halfTotal p q + halfTotal q r := by
  classical
  simp only [halfTotal]
  rw [← ENNReal.ofReal_add (div_nonneg (sum_abs_nonneg _) zero_le_two)
      (div_nonneg (sum_abs_nonneg _) zero_le_two)]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : ∀ (f : V →₀ ℝ) (s : Finset V), f.support ⊆ s →
      (f.sum fun _ r => |r|) = ∑ i ∈ s, |f i| :=
    fun f s hs => Finsupp.sum_of_support_subset f hs _ (by simp)
  let s := p.1.support ∪ q.1.support ∪ r.1.support
  have hs : ∀ f g : RealisationPoint G, f.1.support ⊆ s → g.1.support ⊆ s →
      (f.1 - g.1).support ⊆ s :=
    fun f g hf hg => Finsupp.support_sub.trans (Finset.union_subset hf hg)
  have hp : p.1.support ⊆ s := fun x hx => by simp [s, hx]
  have hq : q.1.support ⊆ s := fun x hx => by simp [s, hx]
  have hr : r.1.support ⊆ s := fun x hx => by simp [s, hx]
  rw [key _ s (hs p r hp hr), key _ s (hs p q hp hq), key _ s (hs q r hq hr), ← add_div,
    ← Finset.sum_add_distrib]
  gcongr with i
  simpa using abs_sub_le (p.1 i) (q.1 i) (r.1 i)

theorem halfTotal_le_brokenLength (x : ℕ → RealisationPoint G) (n : ℕ) :
    halfTotal (x 0) (x n) ≤ brokenLength n x := by
  induction n with
  | zero => simp [halfTotal, brokenLength]
  | succ n ih =>
    rw [brokenLength, Finset.sum_range_succ]
    exact (halfTotal_triangle _ (x n) _).trans (add_le_add ih le_rfl)

/-- The path metric on the points of the realisation. -/
@[instance_reducible]
noncomputable def pathEMetricSpace (G : SimpleGraph V) : EMetricSpace (RealisationPoint G) where
  edist := pathEDist
  edist_self := pathEDist_self
  edist_comm p q := le_antisymm (pathEDist_comm_le p q) (pathEDist_comm_le q p)
  edist_triangle := pathEDist_triangle
  eq_of_edist_eq_zero {p q} h := by
    have h0 : halfTotal p q ≤ pathEDist p q := by
      refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, _⟩ => ?_
      simpa [h0, hn] using halfTotal_le_brokenLength x n
    rw [h, nonpos_iff_eq_zero, halfTotal, ENNReal.ofReal_eq_zero] at h0
    have hsum : ((p.1 - q.1).sum fun _ r => |r|) = 0 :=
      le_antisymm (by linarith) (sum_abs_nonneg _)
    refine Subtype.ext (sub_eq_zero.1 (Finsupp.ext fun i => ?_))
    by_contra hi
    have hle := Finset.single_le_sum (f := fun i => |(p.1 - q.1) i|) (fun _ _ => abs_nonneg _)
      (Finsupp.mem_support_iff.2 hi)
    have : |(p.1 - q.1) i| ≤ 0 := hle.trans hsum.le
    exact hi (abs_nonpos_iff.1 this)

end MetricGraph

/-- The metric graph of `G`: the union of its vertices and unit-length edges, as an extended
metric space with the shortest-path distance.  It bundles the points of the realisation, in
barycentric coordinates, with the infimum of the lengths of the broken lines joining two points.

See more: standard textbooks
Convention: edges have length one; points in different components have distance ⊤, so the distances are finite for a connected graph; an isolated vertex is a point by itself. -/
noncomputable def MetricGraph : CategoryTheory.Bundled EMetricSpace :=
  ⟨RealisationPoint G, MetricGraph.pathEMetricSpace G⟩

namespace MetricGraph

variable {G}

noncomputable instance : EMetricSpace (MetricGraph G) :=
  (MetricGraph G).str

/-- The point of the metric graph given by a vertex. -/
noncomputable def ofVertex (v : V) : MetricGraph G :=
  (⟨Finsupp.single v 1, v, v, Or.inl rfl, ⟨0, by simp⟩, ⟨0, by simp⟩⟩ : RealisationPoint G)

end MetricGraph

end SimpleGraph

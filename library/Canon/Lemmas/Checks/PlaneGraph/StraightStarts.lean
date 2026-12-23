/-
Winding numbers of flows on a graph drawn in the plane with straight ends of its edges.
-/
import Canon.Lemmas.Jordan.TwoPieces
import Canon.Lemmas.Jordan.ArcChain

/-!
# Plane graphs with straight starts

Each half of an edge of a plane graph leaves its vertex along a radius of a small disc, which it
never enters again. A flow on the halves of the edges has an integral winding number about every
point off the graph, constant on connected sets.

## Main definitions and results

* `Checks.PlaneGraph.StraightStarts`: a plane graph with straight starts.
* `Checks.PlaneGraph.StraightStarts.winding`: `2 π i` times the winding number of a flow, with
  `Checks.PlaneGraph.StraightStarts.exists_int_winding` and
  `Checks.PlaneGraph.StraightStarts.winding_eq_of_isPreconnected`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Filter Topology Jordan

namespace Checks.PlaneGraph

/-- Off the segment between two points the quotient of the differences with them has a continuous
logarithm. -/
theorem div_mem_slitPlane_of_notMem_segment {a b q : ℂ} (hq : q ∉ segment ℝ a b) :
    (b - q) / (a - q) ∈ Complex.slitPlane := by
  have ha : a - q ≠ 0 := fun h => hq (by
    rw [← sub_eq_zero.1 h]
    exact left_mem_segment ℝ _ _)
  by_contra hne
  rw [Complex.mem_slitPlane_iff_not_le_zero, not_not, Complex.le_def] at hne
  obtain ⟨hre, him⟩ := hne
  have h1 : (b - q) / (a - q) = (((b - q) / (a - q)).re : ℂ) :=
    Complex.ext (by simp) (by simpa using him)
  set s := -((b - q) / (a - q)).re with hs
  have hs0 : 0 ≤ s := by simpa [hs] using hre
  have h2 : b - q = -(s : ℂ) * (a - q) := by
    rw [hs]
    push_cast
    rw [neg_neg, ← h1, div_mul_cancel₀ _ ha]
  refine hq ⟨s / (1 + s), 1 / (1 + s), by positivity, by positivity, by field_simp; ring, ?_⟩
  have h3 : (1 + s : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + s : ℝ) ≠ 0)
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  linear_combination h2

/-- A graph drawn in the plane. Its edges are cut at inner points into halves, exchanged by `α`.
Each half runs from its vertex along a radius of length `r` and then along an arc that does not
enter the closed discs of radius `r` about the vertices again. -/
structure StraightStarts {D : Type*} (α : Equiv.Perm D) where
  /-- The vertex of a half edge. -/
  base : D → ℂ
  /-- The end of the radius. -/
  bend : D → ℂ
  /-- The point at which the edge is cut. -/
  mid : D → ℂ
  /-- The half edge after its radius. -/
  rest : D → Set ℂ
  /-- The length of the radii. -/
  r : ℝ
  r_pos : 0 < r
  dist_bend : ∀ d, dist (bend d) (base d) = r
  isArc : ∀ d, IsArc (rest d) (bend d) (mid d)
  mid_flip : ∀ d, mid (α d) = mid d
  lt_dist : ∀ d d', base d ≠ base d' → 2 * r < dist (base d) (base d')
  eq_bend : ∀ d d', ∀ x ∈ rest d, dist x (base d') ≤ r → x = bend d
  eq_mid : ∀ d d', d ≠ d' → ∀ x ∈ rest d, x ∈ rest d' → d' = α d ∧ x = mid d

namespace StraightStarts

variable {D : Type*} {α : Equiv.Perm D} (A : StraightStarts α)

/-- The half edges. -/
def graph : Set ℂ := ⋃ d, segment ℝ (A.base d) (A.bend d) ∪ A.rest d

/-- A radius does not end in its vertex. -/
theorem bend_ne_base (d : D) : A.bend d ≠ A.base d := fun h => by
  have := A.dist_bend d
  rw [h, dist_self] at this
  exact A.r_pos.ne this

/-- Half edges with one bend are equal. -/
theorem bend_injective : Function.Injective A.bend := fun d d' h => by
  by_contra hne
  obtain ⟨-, h1⟩ := A.eq_mid d d' hne _ (A.isArc d).left_mem (h ▸ (A.isArc d').left_mem)
  exact (A.isArc d).ne h1

/-- A continuous logarithm, off the rest of a half edge, of the quotient of the differences with
its two ends. -/
noncomputable def restLog (d : D) : ℂ → ℂ :=
  (exists_continuousOn_logDiff (A.isArc d).isLogTrivial (A.isArc d).isCompact
    (A.isArc d).isPreconnected (A.isArc d).right_mem (A.isArc d).left_mem).choose

/-- This logarithm is continuous off the rest of the half edge. -/
theorem continuousOn_restLog (d : D) : ContinuousOn (A.restLog d) (A.rest d)ᶜ :=
  (exists_continuousOn_logDiff (A.isArc d).isLogTrivial (A.isArc d).isCompact
    (A.isArc d).isPreconnected (A.isArc d).right_mem (A.isArc d).left_mem).choose_spec.1

/-- It is a logarithm of the quotient of the differences with the two ends. -/
theorem exp_restLog {d : D} {q : ℂ} (hq : q ∉ A.rest d) :
    Complex.exp (A.restLog d q) = (A.mid d - q) / (A.bend d - q) :=
  (exists_continuousOn_logDiff (A.isArc d).isLogTrivial (A.isArc d).isCompact
    (A.isArc d).isPreconnected (A.isArc d).right_mem (A.isArc d).left_mem).choose_spec.2.1 q hq

variable [Fintype D]

/-- `2 π i` times the winding number of a flow about a point. -/
noncomputable def winding (z : D → ℤ) (q : ℂ) : ℂ :=
  ∑ d, z d * (Complex.log ((A.bend d - q) / (A.base d - q)) + A.restLog d q)

variable {A} {z : D → ℤ}

/-- The winding number is an integer. -/
theorem exists_int_winding (hz : ∀ d, z (α d) = -z d)
    (hc : ∀ v, ∑ d, (if A.base d = v then z d else 0) = 0) {q : ℂ} (hq : q ∉ A.graph) :
    ∃ n : ℤ, A.winding z q = n * (2 * Real.pi * Complex.I) := by
  classical
  have hq' : ∀ d, q ∉ segment ℝ (A.base d) (A.bend d) ∧ q ∉ A.rest d := fun d =>
    not_or.1 fun h => hq (mem_iUnion.2 ⟨d, h⟩)
  have hbase : ∀ d, A.base d - q ≠ 0 := fun d h => (hq' d).1 (by
    rw [← sub_eq_zero.1 h]
    exact left_mem_segment ℝ _ _)
  have hbend : ∀ d, A.bend d - q ≠ 0 := fun d h => (hq' d).1 (by
    rw [← sub_eq_zero.1 h]
    exact right_mem_segment ℝ _ _)
  have hmid : ∀ d, A.mid d - q ≠ 0 := fun d h => (hq' d).2 (by
    rw [← sub_eq_zero.1 h]
    exact (A.isArc d).right_mem)
  set L : ℂ → ℂ := fun x => Complex.log (x - q) with hL
  have hterm : ∀ d, ∃ n : ℤ, Complex.log ((A.bend d - q) / (A.base d - q)) + A.restLog d q =
      L (A.mid d) - L (A.base d) + n * (2 * Real.pi * Complex.I) := by
    intro d
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hbend d) (hbase d)),
      A.exp_restLog (hq' d).2, Complex.exp_sub, Complex.exp_log (hmid d),
      Complex.exp_log (hbase d)]
    have h1 := hbase d
    have h2 := hbend d
    field_simp
  choose n hn using hterm
  have hS1 : ∑ d, (z d : ℂ) * L (A.mid d) = 0 := by
    have h1 : ∑ d, (z d : ℂ) * L (A.mid d) = -∑ d, (z d : ℂ) * L (A.mid d) := by
      nth_rewrite 1 [← Equiv.sum_comp α]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hz, A.mid_flip]
      push_cast
      ring
    exact self_eq_neg.1 h1
  have hS2 : ∑ d, (z d : ℂ) * L (A.base d) = 0 := by
    have h1 : ∑ d, (z d : ℂ) * L (A.base d) = ∑ v ∈ Finset.univ.image A.base,
        ∑ d, (if A.base d = v then (z d : ℂ) * L v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ d))]
    rw [h1]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h2 : ∑ d, (if A.base d = v then (z d : ℂ) * L v else 0) =
        ((∑ d, (if A.base d = v then z d else 0) : ℤ) : ℂ) * L v := by
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    rw [h2, hc v, Int.cast_zero, zero_mul]
  refine ⟨∑ d, z d * n d, ?_⟩
  have h3 : A.winding z q = ∑ d, (z d : ℂ) * L (A.mid d) - ∑ d, (z d : ℂ) * L (A.base d) +
      ∑ d, (z d : ℂ) * n d * (2 * Real.pi * Complex.I) := by
    rw [winding, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hn]
    ring
  rw [h3, hS1, hS2, sub_zero, zero_add, ← Finset.sum_mul]
  push_cast
  rfl

/-- Off the graph the winding number is continuous. -/
theorem continuousOn_winding : ContinuousOn (A.winding z) A.graphᶜ := by
  refine continuousOn_finsetSum _ fun d _ => continuousOn_const.mul (ContinuousOn.add ?_ ?_)
  · refine ContinuousOn.clog (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq h => hq ?_)
      fun q hq => div_mem_slitPlane_of_notMem_segment fun h => hq (mem_iUnion.2 ⟨d, Or.inl h⟩)
    refine mem_iUnion.2 ⟨d, Or.inl ?_⟩
    rw [← sub_eq_zero.1 h]
    exact left_mem_segment ℝ _ _
  · exact (A.continuousOn_restLog d).mono fun q hq h => hq (mem_iUnion.2 ⟨d, Or.inr h⟩)

/-- The winding number is constant on connected sets off the graph. -/
theorem winding_eq_of_isPreconnected (hz : ∀ d, z (α d) = -z d)
    (hc : ∀ v, ∑ d, (if A.base d = v then z d else 0) = 0) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : Disjoint S A.graph) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    A.winding z x = A.winding z y := by
  have hsub : S ⊆ A.graphᶜ := hd.subset_compl_right
  obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq hS (continuousOn_winding.mono hsub)
    (continuousOn_const (c := 0)) (fun q hq => by
      obtain ⟨n, hn⟩ := exists_int_winding hz hc (hsub hq)
      rw [hn, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_zero]) hx
  rw [hn x hx, hn y hy]

end StraightStarts

end Checks.PlaneGraph

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Extension by convex combinations

A function on a part of a metrisable space, continuous or not, extends to the complement of the
closure of this part by Dugundji's construction: the extension is a locally finite convex
combination of the values at nearly nearest points.  It is continuous there, and near a point of the
closure it lies in every convex set in which the given values near this point lie.

## Main results

* `exists_extension_forall_convex`
-/

open Set Filter Topology

/-- **Dugundji's extension.** A function `f` on a set `D` extends to the complement of the closure
of `D`.  The extension is continuous there, and near a point of the closure it stays in every convex
set in which `f` stays near this point. -/
theorem exists_extension_forall_convex {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (D : Set X) (f : X → E) :
    ∃ g : X → E, EqOn g f D ∧ ContinuousOn g (closure D)ᶜ ∧ ∀ c ∈ closure D, ∀ K : Set E,
      Convex ℝ K → (∀ᶠ x in 𝓝[D] c, f x ∈ K) → ∀ᶠ x in 𝓝[D ∪ (closure D)ᶜ] c, g x ∈ K := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, eqOn_empty _ _, continuousOn_const, fun c hc => (closure_empty.le hc).elim⟩
  have hpos (a : ((closure D)ᶜ : Set X)) : 0 < Metric.infDist (a : X) D :=
    (Metric.infDist_pos_iff_notMem_closure hne).1 a.2
  choose p hpD hp using fun a : ((closure D)ᶜ : Set X) =>
    (Metric.infDist_lt_iff hne).1 (show Metric.infDist (a : X) D < 2 * Metric.infDist (a : X) D by
      linarith [hpos a])
  obtain ⟨u, hu⟩ := PartitionOfUnity.exists_isSubordinate
    (isClosed_univ (X := ((closure D)ᶜ : Set X)))
    (fun a : ((closure D)ᶜ : Set X) => {x | dist (x : X) (a : X) < Metric.infDist (a : X) D / 2})
    (fun a => isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
    fun a _ => mem_iUnion.2 ⟨a, show dist (a : X) a < _ by rw [dist_self]; linarith [hpos a]⟩
  refine ⟨fun x => if h : x ∈ closure D then f x else ∑ᶠ a, u a ⟨x, h⟩ • f (p a),
    fun x hx => dif_pos (subset_closure hx), continuousOn_iff_continuous_domRestrict.2 ?_,
    fun c hc K hK h => ?_⟩
  · refine (u.continuous_finsum_smul (g := fun a _ => f (p a)) fun a x _ =>
      continuousAt_const).congr fun x => ?_
    rw [domRestrict_apply, dif_neg (show (x : X) ∉ closure D from x.2)]
  · obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 h
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c (show 0 < δ / 6 by linarith)),
      self_mem_nhdsWithin] with x hx hxD
    split_ifs with hxC
    · exact hb ⟨Metric.ball_subset_ball (by linarith) hx, hxD.resolve_right (absurd hxC)⟩
    refine u.finsum_smul_mem_convex (g := fun a _ => f (p a)) (mem_univ _)
      (fun a ha => hb (a := p a) ⟨?_, hpD a⟩) hK
    have h1 : dist x (a : X) < Metric.infDist (a : X) D / 2 :=
      hu a (subset_closure ha)
    have h2 := Metric.infDist_closure.symm.le.trans
      (Metric.infDist_le_dist_of_mem (x := (a : X)) hc)
    have h3 := dist_triangle (a : X) x c
    have h4 := dist_triangle (p a) (a : X) c
    rw [dist_comm (a : X) x] at h3
    rw [dist_comm (p a) (a : X)] at h4
    rw [Metric.mem_ball] at hx ⊢
    linarith [hp a]

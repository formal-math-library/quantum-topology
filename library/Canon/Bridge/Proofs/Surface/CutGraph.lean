/-
Parallels of a curve on a surface, and the graph of cut systems.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Assembly

/-!
# Parallels of a curve

A simple closed curve on an oriented surface has parallels near it which cross given curves as the
curve does.  The proofs about dual cut systems build on this and on the graph of smooth cut systems
of the other part of the library, whose connectedness and simple connectivity they get from the imports here.

## Main results

* `Canon.SimpleClosedCurve.exists_parallel`: the parallels.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve has parallels in a given open set, off the curve, which are transverse to given curves
and cross others as the curve does. -/
theorem SimpleClosedCurve.exists_parallel (o : ManifoldOrientation (𝓡 2) F) {V : Set F} (hV : IsOpen V)
    {c : SimpleClosedCurve (𝓡 2) F} (hc : c.range ⊆ V) {ι : Type*} [Finite ι]
    {g : ι → SimpleClosedCurve (𝓡 2) F} (hg : ∀ i, c.IsTransverse (g i)) :
    ∃ c' : SimpleClosedCurve (𝓡 2) F, c'.range ⊆ V ∧ Disjoint c.range c'.range ∧
      ∀ i, c'.IsTransverse (g i) ∧
        (c'.range ∩ (g i).range).ncard = (c.range ∩ (g i).range).ncard := by
  obtain ⟨f, hf, rfl, hfV⟩ := exists_annularBand_subset o hV hc
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun i => hf.eventually_ncard_eq o (hg i))
  refine ⟨hf.parallel (δ / 2), range_subset_iff.2 fun t => hfV ⟨(t, δ / 2), rfl⟩,
    hf.disjoint_parallel (half_pos hδ).ne, fun i => hev ?_ i⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

end Canon

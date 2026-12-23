/-
The crossings of two curve systems lie at the regions of their darts.
-/
import Canon.Bridge.Proofs.Sutured.Nice.ShrinkChart

/-!
# Crossings and the regions of their darts

The four quadrants at a crossing of two systems of curves accumulate at the crossing.  So a crossing
lies in the closure of the region of each of its darts.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.mem_closure_regionSet_dartRegion`: crossings and their regions.
-/

open Set Filter Topology Manifold
open scoped ContDiff

namespace Canon.Floer.Heegaard.CurveSystem

open _root_.Canon.Floer.Heegaard.Examples (E2)

/-- Each open quadrant about a point accumulates at the point. -/
theorem frequently_openQuadrant (Φ : ℂ ≃ₜ E2) {z : ℂ} (hΦ : Φ z = 0) (q : Fin 4) :
    ∃ᶠ w in 𝓝 z, Φ w ∈ openQuadrant q := by
  have ht : Tendsto (fun t : ℝ => Φ.symm (t • quadrant q)) (𝓝[>] 0) (𝓝 z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    refine (Φ.symm.continuous.comp (continuous_id.smul continuous_const)).tendsto' 0 z ?_
    show Φ.symm ((0 : ℝ) • quadrant q) = z
    rw [zero_smul, Φ.symm_apply_eq, hΦ]
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Φ.apply_symm_apply]
  constructor <;> fin_cases q <;> simp [quadrant] <;> linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- A crossing lies in the closure of the region of each of its darts. -/
theorem mem_closure_regionSet_dartRegion (hT : H.IsTransverse o) (d : H.Dart) :
    (d.1 : S) ∈ closure (H.regionSet (dartRegion hT d)) := by
  set c := dartChart hT d.1
  have htgt : ∀ v, v ∈ c.chart.target := fun v => c.target_eq ▸ mem_univ v
  have ht : Tendsto (fun t : ℝ => c.chart.symm (t • quadrant d.2)) (𝓝[>] 0) (𝓝 (d.1 : S)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h := ((c.chart.continuousAt_symm (htgt 0)).comp_of_eq
      (f := fun t : ℝ => t • quadrant d.2) (x := 0)
      (continuous_id.smul continuous_const).continuousAt (zero_smul _ _)).tendsto
    simpa [Function.comp_def, ← c.apply_eq_zero, c.chart.left_inv c.mem_source] using h
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine mem_regionSet_dartRegion hT d (c.chart.map_target (htgt _)) ?_
  rw [c.chart.right_inv (htgt _)]
  obtain ⟨q, i⟩ := d
  constructor <;> fin_cases i <;> simp [quadrant] <;> linarith

end Canon.Floer.Heegaard.CurveSystem

import Canon.Bridge.Proofs.Surgery.HalfSpaceModel
import Canon.Manifold.FundamentalCycle

/-!
# Fundamental cycles and the change from the half-space model

A manifold without boundary over the half-space and the same manifold over `ℝ^m` have the same
charts as maps, so they have the same fundamental cycles.

## Main results

* `Manifold.OverEuclidean.isFundamentalCycle_iff`
-/

open scoped Manifold Topology ContDiff
open Set Module CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Manifold.OverEuclidean

variable {m : ℕ} [NeZero m] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M] [IsManifold (𝓡∂ m) 1 M]

/-- The target of a chart of a manifold without boundary lies in the open half-space. -/
theorem pos_of_mem_extChartAt_target {x : M} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ (extChartAt (𝓡∂ m) x).target) : 0 < y 0 := by
  have hz : (extChartAt (𝓡∂ m) x).symm y ∈ (chartAt (EuclideanHalfSpace m) x).source := by
    rw [← extChartAt_source (𝓡∂ m)]
    exact (extChartAt (𝓡∂ m) x).map_target hy
  have h := ((𝓡∂ m).isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
    (chart_mem_atlas _ x) hz).1 BoundarylessManifold.isInteriorPoint
  replace h := interior_mono (OpenPartialHomeomorph.extend_target_subset_range _) h
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  have h' : ((chartAt (EuclideanHalfSpace m) x).extend (𝓡∂ m))
      ((extChartAt (𝓡∂ m) x).symm y) = y := (extChartAt (𝓡∂ m) x).right_inv hy
  rw [h'] at h
  exact h

/-- The two models give a point one chart target. -/
theorem extChartAt_target_eq (x : OverEuclidean m M) :
    (extChartAt (𝓡 m) x).target = (extChartAt (𝓡∂ m)
      ((ModelChange.equiv _ M (chartAt_mem_source_halfSpaceInterior m M)).symm x)).target := by
  ext y
  constructor
  · intro hy
    rw [extChartAt_target] at hy ⊢
    obtain ⟨⟨hy0, hy1⟩, -⟩ := hy
    refine ⟨hy1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (show 0 < y 0 from hy0)
  · intro hy
    have h0 := pos_of_mem_extChartAt_target hy
    rw [extChartAt_target] at hy ⊢
    exact ⟨⟨h0, hy.1⟩, mem_range_self _⟩

/-- The two models have the same fundamental cycles. -/
theorem isFundamentalCycle_iff (o : Orientation (𝓡∂ m) M) {n : ℕ} (z : singularChain M n) :
    IsFundamentalCycle (OverEuclidean.orientation m o)
      (show singularChain (OverEuclidean m M) n from z) ↔ IsFundamentalCycle o z := by
  have hb : (𝓡 m).boundary (OverEuclidean m M) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  have hb' : (𝓡∂ m).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  constructor
  · rintro ⟨hn, hbd, hloc⟩
    refine ⟨hn, ?_, fun x _ => ?_⟩
    · rw [hb']
      rw [hb] at hbd
      exact hbd
    obtain ⟨a, b, t₀, τ, w, u, c, h1, h2, h3, h4, h5, h6, h7⟩ :=
      hloc x BoundarylessManifold.isInteriorPoint
    have ho := orientation_toFun o (ModelChange.equiv _ M _ x)
    exact ⟨a, b, t₀, τ, w, u, c, h1,
      h2.imp (And.imp_left fun e => e.trans ho)
        (And.imp_left fun e => e.trans (congrArg Neg.neg ho)),
      h3, h4, fun t => ⟨(Set.ext_iff.1 (extChartAt_target_eq (ModelChange.equiv _ M _ x)) _).1
        (h5 t).1, (h5 t).2⟩, h6, h7⟩
  · rintro ⟨hn, hbd, hloc⟩
    refine ⟨hn, ?_, fun x _ => ?_⟩
    · rw [hb]
      rw [hb'] at hbd
      exact hbd
    obtain ⟨a, b, t₀, τ, w, u, c, h1, h2, h3, h4, h5, h6, h7⟩ :=
      hloc x BoundarylessManifold.isInteriorPoint
    have ho := orientation_toFun o x
    exact ⟨a, b, t₀, τ, w, u, c, h1,
      h2.imp (And.imp_left fun e => e.trans ho.symm)
        (And.imp_left fun e => e.trans (congrArg Neg.neg ho.symm)),
      h3, h4, fun t => ⟨(Set.ext_iff.1 (extChartAt_target_eq x) _).2 (h5 t).1, (h5 t).2⟩, h6, h7⟩

end Manifold.OverEuclidean

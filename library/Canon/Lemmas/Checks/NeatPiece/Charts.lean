/-
Charts of neat pieces.
-/
import Canon.Lemmas.Checks.NeatPiece.Basic
import Canon.Lemmas.Manifold.NeatCut.Chart

/-!
# Charts of neat pieces

A subset of a surface with boundary is a neat piece near a point of its interior, and near a point
at which it is the nonnegative set of a neat function.

## Main results

* `Checks.NeatChart.exists_of_mem_nhds`: charts at interior points of the subset.
* `Checks.NeatChart.exists_of_isNeatAt`: charts at the edge.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Checks.NeatChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N] {K : Set N} {x : N}

/-- Near a point at which it is the nonnegative set of a neat function a subset has a chart, with
this function as second coordinate. -/
theorem exists_of_isNeatAt {h : N → ℝ} (hx : IsNeatAt h x) {O : Set N} (hO : O ∈ 𝓝 x)
    (hh : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h O) (hK : ∀ y ∈ O, y ∈ K ↔ 0 ≤ h y) :
    ∃ c : NeatChart K, x ∈ c.source ∧ c.source ⊆ O ∧ ∀ y ∈ c.source, c.coord y 1 = h y := by
  obtain ⟨Φ, hxΦ, hΦO, hΦ⟩ := hx.exists_partialDiffeomorph hO hh
  exact ⟨⟨Φ, fun y hy => (hK y (hΦO hy)).trans (by rw [← hΦ y hy])⟩, hxΦ, hΦO, hΦ⟩

/-- A subset has a chart near its interior points. -/
theorem exists_of_mem_nhds (hx : K ∈ 𝓝 x) : ∃ c : NeatChart K, x ∈ c.source := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let h : N → ℝ := fun y => p (extChartAt (𝓡∂ 2) x y) + (1 - p (extChartAt (𝓡∂ 2) x x))
  have hs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h (chartAt (EuclideanHalfSpace 2) x).source :=
    (p.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt).add contMDiffOn_const
  have hxs := (chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds (mem_chart_source _ x)
  have hd : IsNeatAt h x := by
    refine ⟨EuclideanSpace.single 1 1, fun _ => by simp, ?_⟩
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x) :=
      (((contMDiffOn_extChartAt (n := 1)).contMDiffAt hxs).mdifferentiableAt
        one_ne_zero).hasMFDerivAt
    have h2 : HasFDerivAt (fun z => p z + (1 - p (extChartAt (𝓡∂ 2) x x))) p
        (extChartAt (𝓡∂ 2) x x) := p.hasFDerivAt.add_const _
    have h3 := (h2.hasMFDerivAt.comp x h1).mfderiv
    have h4 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (EuclideanSpace.single 1 1) = p (EuclideanSpace.single 1 1) :=
      (congrArg
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) h3).trans
        (congrArg p (congrArg
          (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
            L (EuclideanSpace.single 1 1)) (mfderiv_extChartAt_self (I := 𝓡∂ 2) (x := x))))
    have h5 : p (EuclideanSpace.single 1 1) = 1 := by simp [p]
    rw [h4, h5]
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
  have h0 : ∀ᶠ y in 𝓝 x, 0 < h y :=
    (hs.contMDiffAt hxs).continuousAt.eventually (lt_mem_nhds (by simp [h]))
  obtain ⟨c, hc, -, -⟩ := exists_of_isNeatAt (K := K) hd (inter_mem hxs (inter_mem hx h0))
    (hs.mono inter_subset_left) fun y hy => iff_of_true hy.2.1 (le_of_lt hy.2.2)
  exact ⟨c, hc⟩

end Checks.NeatChart

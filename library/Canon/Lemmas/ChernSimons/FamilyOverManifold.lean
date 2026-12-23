/-
Smooth families of connections over a manifold.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth families of connections over a manifold

A smooth family of connections has its parameters in a vector space. For a family over a manifold
`M` this is enough: it is smooth exactly when its composites with all smooth maps from the model
space to `M` are smooth families.

## Main results

* `ChernSimons.SurfaceBundle.contMDiff_iff_forall_isSmoothFamily`
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ, V) ∞ M]

/-- Near every point of a manifold some smooth map from the model space is inverse to a chart. -/
theorem exists_contMDiff_chartAt_eventuallyEq (x : M) :
    ∃ f : V → M, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f ∧ ∀ᶠ y in nhds x, f (chartAt V x y) = y := by
  have hx := mem_chart_source V x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (chartAt V x).open_target _ (mem_chart_target V x)
  let χ : ContDiffBump (chartAt V x x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hmem (v : V) : chartAt V x x + χ v • (v - chartAt V x x) ∈ (chartAt V x).target := by
    refine hball ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hv : v ∈ ball (chartAt V x x) (r / 2)
    · have := mem_ball_iff_norm.1 hv
      nlinarith [χ.le_one (x := v), χ.nonneg (x := v), norm_nonneg (v - chartAt V x x)]
    · rw [χ.zero_of_le_dist (not_lt.1 hv), zero_mul]
      exact hr
  refine ⟨fun v => (chartAt V x).symm (chartAt V x x + χ v • (v - chartAt V x x)), ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun v => chartAt V x x + χ v • (v - chartAt V x x) :=
      contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (n := ∞)).comp_contMDiff h.contMDiff hmem
  · filter_upwards [(chartAt V x).open_source.mem_nhds hx,
      ((chartAt V x).continuousAt hx).preimage_mem_nhds
        (closedBall_mem_nhds _ (by positivity : 0 < r / 4))] with y hy hy'
    rw [χ.one_of_mem_closedBall hy', one_smul, add_sub_cancel, (chartAt V x).left_inv hy]

namespace SurfaceBundle

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {P : SurfaceBundle I G}

/-- **Smooth families over a manifold.** A family of connections with parameters in a manifold is
smooth, the value on a tangent vector being smooth in the parameter and the vector together,
exactly when its composites with the smooth maps from the model space to the manifold are smooth
families. -/
theorem contMDiff_iff_forall_isSmoothFamily (γ : M → P.Connection) :
    ContMDiff (𝓘(ℝ, V).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : M × TangentBundle P.IQ P.bundle.E => @id E ((γ z.1).1 z.2.1 z.2.2)) ↔
      ∀ f : V → M, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f → P.IsSmoothFamily (γ ∘ f) := by
  refine ⟨fun h f hf => h.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd), fun h z => ?_⟩
  obtain ⟨f, hf, hx⟩ := exists_contMDiff_chartAt_eventuallyEq (V := V) z.1
  have hc : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V z.1) z.1 :=
    (contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞)).contMDiffAt (chart_source_mem_nhds V z.1)
  refine ((h f hf _).comp z ((hc.comp z contMDiffAt_fst).prodMk
    contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hx] with y hy
  exact congrArg (fun m => @id E ((γ m).1 y.2.1 y.2.2)) hy.symm

end SurfaceBundle

end ChernSimons

/-
Hadamard's lemma for families of functions on a manifold with corners.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Difference quotients of smooth families on a manifold with corners

Let `f (t, x)` be smooth for real `t` and `x` in a manifold with corners.  By Hadamard's lemma the
difference quotient `(f (t, x) - f (0, x)) / t` extends smoothly to `t = 0`.

## Main results

* `ChernSimons.contMDiff_integral_corners`: integrals over the unit interval are smooth.
* `ChernSimons.exists_eq_add_smul`: the difference quotient.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The integral over the unit interval of a smooth family of functions is smooth. -/
theorem contMDiff_integral_corners {f : N × ℝ → V} (hf : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ f) :
    ContMDiff J 𝓘(ℝ, V) ∞ fun x => ∫ t in (0 : ℝ)..1, f (x, t) := by
  intro x₀
  set φ := extChartAt J x₀
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := J) x₀)
  rw [inter_comm] at hball
  have hint := contDiffOn_intervalIntegral_of_convex
    (J.convex_range.inter (convex_ball (φ x₀) r)) (J.uniqueDiffOn.inter Metric.isOpen_ball)
    (ψ := fun y t => f (φ.symm y, t)) (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn
      (((contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.contMDiff.contMDiffOn
        fun q hq => hball hq.1).prodMk contDiff_snd.contMDiff.contMDiffOn)))
  have hS : (chartAt K x₀).source ∩ φ ⁻¹' Metric.ball (φ x₀) r ∈ 𝓝 x₀ :=
    Filter.inter_mem ((chartAt K x₀).open_source.mem_nhds (mem_chart_source _ x₀))
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  refine ((hint.contMDiffOn.comp ((contMDiffOn_extChartAt (x := x₀)).mono inter_subset_left)
    fun x hx => ⟨mem_range_self _, hx.2⟩).congr fun x hx => ?_).contMDiffAt hS
  have h : φ.symm (φ x) = x := φ.left_inv (by rw [extChartAt_source]; exact hx.1)
  exact intervalIntegral.integral_congr fun t _ => (congrArg (fun y => f (y, t)) h).symm

/-- **Hadamard's lemma** for a smooth family of functions on a manifold with corners. -/
theorem exists_eq_add_smul {f : ℝ × N → V} (hf : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, V) ∞ f) :
    ∃ g : ℝ × N → V, ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, V) ∞ g ∧
      (∀ t x, f (t, x) = f (0, x) + t • g (t, x)) ∧
      ∀ x, g (0, x) = deriv (fun t => f (t, x)) 0 := by
  have hd : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, V) ∞ fun p : ℝ × N =>
      fderiv ℝ (fun t => f (t, p.2)) p.1 1 := by
    have h : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ →L[ℝ] V) ∞ fun p : ℝ × N =>
        fderiv ℝ (fun t => f (t, p.2)) p.1 := by
      intro p₀
      have hf' : ContMDiffAt ((𝓘(ℝ).prod J).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞
          (Function.uncurry fun (p : ℝ × N) (t : ℝ) => f (t, p.2)) (p₀, p₀.1) :=
        (hf.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).contMDiffAt
      have h := ContMDiffAt.mfderiv (fun (p : ℝ × N) (t : ℝ) => f (t, p.2)) Prod.fst hf'
        contMDiffAt_fst (m := ∞) (by simp)
      erw [inTangentCoordinates_model_space] at h
      simpa only [mfderiv_eq_fderiv] using h
    exact h.clm_apply contMDiff_const
  have hm : ContMDiff ((𝓘(ℝ).prod J).prod 𝓘(ℝ)) (𝓘(ℝ).prod J) ∞
      fun q : (ℝ × N) × ℝ => (q.1.1 * q.2, q.1.2) :=
    ((contMDiff_fst.comp contMDiff_fst).smul contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  refine ⟨_, contMDiff_integral_corners (hd.comp hm), fun t x => ?_, fun x => by simp⟩
  have hx : ContDiff ℝ ∞ fun s => f (s, x) :=
    (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hc : Continuous fun s => fderiv ℝ (fun t => f (t, x)) s 1 :=
    hd.continuous.comp (Continuous.prodMk_left x)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => (hx.differentiable (by simp) s).hasDerivAt)
    (hc.intervalIntegrable _ _)
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s => fderiv ℝ (fun t => f (t, x)) s 1) t
  rw [mul_zero, mul_one, show (∫ s in (0 : ℝ)..t, fderiv ℝ (fun t => f (t, x)) s 1) = _ from h1]
    at h2
  exact eq_add_of_sub_eq' h2.symm

end ChernSimons

end

/-
Smooth flows of fields all of whose solutions exist for all times.
-/
import Canon.Lemmas.Analysis.FlowOrbit

/-!
# Complete fields

A smooth field on a finite-dimensional real normed space with a solution for all times through each
point has a smooth flow.  Such a solution exists if the solutions of the fields that are cut off
stay in a bounded set during each bounded time.

## Main results

* `SmoothFlow.exists_contDiff_flow_of_forall_solution`: the flow.
* `SmoothFlow.exists_solution_of_bounded`: a solution for all times.
-/

open Filter Set Topology
open scoped ContDiff

namespace SmoothFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : E → E}

/-- A smooth field with a solution for all times through each point has a smooth flow. -/
theorem exists_contDiff_flow_of_forall_solution (hv : ContDiff ℝ ∞ v)
    (h : ∀ x, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t) :
    ∃ Θ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun s => Θ s x) (v (Θ t x)) t) ∧
      ∀ s t x, Θ (s + t) x = Θ s (Θ t x) := by
  choose γ h0 hγ using h
  refine ⟨fun t x => γ x t, contDiff_iff_contDiffAt.2 ?_, h0, fun t x => hγ x t, fun s t x =>
    congrFun (FlowOrbit.eq_of_hasDerivAt (hv.of_le (by simp))
      (fun r => (hγ x (r + t)).comp_add_const r t) (hγ (γ x t)) (c := 0) (by simp [h0])) s⟩
  rintro ⟨t₀, x₀⟩
  obtain ⟨Θ, hΘ, -, -, -, h⟩ := FlowOrbit.exists_localFlow hv (hγ x₀) (T := |t₀| + 1)
    (by positivity)
  rw [h0] at h
  have ht : ∀ᶠ t in 𝓝 t₀, |t| < |t₀| + 1 :=
    (continuous_abs.tendsto t₀).eventually_lt_const (lt_add_one _)
  refine hΘ.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ht.prod_nhds h] with p hp
  exact (hp.2 (γ p.2) (h0 _) (hγ _) p.1 (abs_le.1 hp.1.le)).symm

/-- If during each bounded time the solutions of all fields `χ • v`, for cut-off functions `χ` with
values in `[0, 1]`, that start at a point stay in a bounded set, then the field `v` has a solution
for all times through this point. -/
theorem exists_solution_of_bounded (hv : ContDiff ℝ ∞ v) (x : E)
    (h : ∀ T : ℝ, ∃ R : ℝ, ∀ (χ : E → ℝ) (γ : ℝ → E), (∀ y, χ y ∈ Icc (0 : ℝ) 1) → γ 0 = x →
      (∀ t, HasDerivAt γ (χ (γ t) • v (γ t)) t) → ∀ t, |t| ≤ T → ‖γ t‖ ≤ R) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  have key : ∀ T : ℝ, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, |t| ≤ T → HasDerivAt γ (v (γ t)) t := fun T => by
    obtain ⟨R, hR⟩ := h T
    let ψ : ContDiffBump (0 : E) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
    obtain ⟨Θ, -, h0, hd, -⟩ := exists_contDiff_flow (v := fun y => ψ y • v y)
      (ψ.contDiff.smul hv) ψ.hasCompactSupport.smul_right
    refine ⟨fun t => Θ t x, h0 x, fun t ht => ?_⟩
    have h1 := hR ψ (fun t => Θ t x) (fun y => ⟨ψ.nonneg, ψ.le_one⟩) (h0 x) (fun t => hd t x) t ht
    have h2 := hd t x
    rwa [ψ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact h1.trans ((le_max_left R 0).trans (lt_add_one _).le)), one_smul] at h2
  choose γ h0 hγ using key
  have heq : ∀ {S T t : ℝ}, |t| ≤ S → S ≤ T → γ S t = γ T t := fun {S T t} ht hST =>
    FlowOrbit.eqOn_of_hasDerivWithinAt (hv.of_le (by simp)) (a := -S) (b := S) (c := 0)
      (abs_le.1 (by rw [abs_zero]; exact (abs_nonneg t).trans ht))
      (fun s hs => (hγ S s (abs_le.2 hs)).hasDerivWithinAt)
      (fun s hs => (hγ T s ((abs_le.2 hs).trans hST)).hasDerivWithinAt) (by rw [h0, h0])
      (abs_le.1 ht)
  refine ⟨fun t => γ |t| t, h0 _, fun t => ?_⟩
  have h1 : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 :=
    (continuous_abs.tendsto t).eventually_lt_const (lt_add_one _)
  have h2 := hγ (|t| + 1) t (lt_add_one _).le
  rw [← heq le_rfl (lt_add_one _).le] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1] with s hs
  exact heq le_rfl hs.le

end SmoothFlow

/-
The flow of a bounded smooth vector field with bounded derivative is smooth.
-/
import Canon.Lemmas.Analysis.SmoothFlow

/-!
# Smooth flows of bounded Lipschitz smooth vector fields

A smooth vector field on a finite-dimensional real normed space which is bounded and Lipschitz
(for instance a field which is periodic in some directions and constant outside a strip) has a
global flow, and this flow is smooth in time and initial point together.

The flow exists by `SmoothFlow.exists_flow`.  Near a given time and point it coincides with the
flow of the field cut off outside a large ball, because the orbits move with bounded speed; the
flow of the cut-off field is smooth by `SmoothFlow.exists_contDiff_flow`.

## Main result

* `SmoothFlow.exists_contDiff_flow_of_bounded`: the smooth global flow.
-/

open Set Metric Filter Topology LipschitzFlow
open scoped NNReal ContDiff

namespace SmoothFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a solution of a field bounded by `C` a point moves at most `C * |t|` in time `t`. -/
theorem norm_sub_le_of_isSol {v : E → E} {C : ℝ≥0} (hC : ∀ x, ‖v x‖ ≤ C) {γ : ℝ → E}
    (hγ : IsSol (fun _ => v) γ) (t : ℝ) : ‖γ t - γ 0‖ ≤ C * |t| := by
  have hlip : LipschitzWith C γ :=
    lipschitzWith_of_nnnorm_deriv_le (fun s => (hγ s).differentiableAt) fun s => by
      rw [(hγ s).deriv]
      exact_mod_cast hC _
  have h := hlip.dist_le_mul t 0
  rwa [dist_eq_norm, Real.dist_eq, sub_zero] at h

variable [FiniteDimensional ℝ E]

/-- **Smooth flow of a bounded Lipschitz field.**  A smooth vector field `v` on a
finite-dimensional real normed space which is bounded and Lipschitz has a flow `Θ` defined for
all times, which is smooth as a function of time and initial point and is a one-parameter
group. -/
theorem exists_contDiff_flow_of_bounded {v : E → E} (hv : ContDiff ℝ ∞ v) {K C : ℝ≥0}
    (hK : LipschitzWith K v) (hC : ∀ x, ‖v x‖ ≤ C) :
    ∃ Θ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun s => Θ s x) (v (Θ t x)) t) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Θ, h0, hΘ⟩ := exists_flow hK hC
  refine ⟨Θ, ?_, h0, fun t x => hΘ x t, flow_add hK h0 hΘ⟩
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t₀, x₀⟩
  -- cut the field off outside a large ball
  set T : ℝ := |t₀| + 1 with hT
  have hTpos : 0 < T := by positivity
  set R : ℝ := ‖x₀‖ + C * T + 2 with hR
  have hRpos : 0 < R := by positivity
  let ψ : ContDiffBump (0 : E) := ⟨R, R + 1, hRpos, by linarith⟩
  set w : E → E := fun x => ψ x • v x with hw
  have hwsmooth : ContDiff ℝ ∞ w := ψ.contDiff.smul hv
  have hwsupp : HasCompactSupport w := ψ.hasCompactSupport.smul_right
  obtain ⟨Ω, hΩ, hΩ0, hΩd, -, -⟩ := exists_contDiff_flow hwsmooth hwsupp
  have hwC : ∀ x, ‖w x‖ ≤ C := fun x => by
    rw [hw]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ψ.nonneg]
    calc ψ x * ‖v x‖ ≤ 1 * ‖v x‖ := mul_le_mul_of_nonneg_right ψ.le_one (norm_nonneg _)
      _ = ‖v x‖ := one_mul _
      _ ≤ C := hC x
  have hweq : ∀ x, ‖x‖ ≤ R → w x = v x := fun x hx => by
    have h1 : ψ x = 1 := ψ.one_of_mem_closedBall (by simpa using hx)
    rw [hw]
    simp [h1]
  -- the two flows agree near `(t₀, x₀)`
  have hagree : ∀ p : ℝ × E, |p.1| < T → ‖p.2 - x₀‖ < 1 → Θ p.1 p.2 = Ω p.1 p.2 := by
    rintro ⟨t, x⟩ ht hx
    simp only at ht hx ⊢
    have hsolΩ : IsSol (fun _ => w) fun s => Ω s x := fun s => hΩd s x
    have hxn : ‖x‖ < ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x₀
      linarith
    have hstay : ∀ s ∈ Ioo (-T) T, w (Ω s x) = v (Ω s x) := by
      intro s hs
      apply hweq
      have h1 := norm_sub_le_of_isSol hwC hsolΩ s
      rw [hΩ0] at h1
      have h2 : |s| < T := abs_lt.2 hs
      have h3 : (C : ℝ) * |s| ≤ C * T := mul_le_mul_of_nonneg_left h2.le C.coe_nonneg
      have h4 := norm_le_norm_add_norm_sub' (Ω s x) x
      linarith
    have h := ODE_solution_unique_of_mem_Ioo (v := fun _ => v) (s := fun _ => univ)
      (K := K) (t₀ := 0) (a := -T) (b := T) (f := fun s => Ω s x) (g := fun s => Θ s x)
      (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, hTpos⟩
      (fun s hs => ⟨by rw [← hstay s hs]; exact hΩd s x, mem_univ _⟩)
      (fun s _ => ⟨hΘ x s, mem_univ _⟩) (by rw [hΩ0, h0])
    exact (h (abs_lt.1 ht)).symm
  have hopen : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀), |p.1| < T ∧ ‖p.2 - x₀‖ < 1 := by
    have hc1 : Continuous fun p : ℝ × E => |p.1| := by fun_prop
    have hc2 : Continuous fun p : ℝ × E => ‖p.2 - x₀‖ := by fun_prop
    have e1 : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀), |p.1| < T :=
      (isOpen_lt hc1 continuous_const).mem_nhds (by
        show |t₀| < T
        rw [hT]
        linarith)
    have e2 : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀), ‖p.2 - x₀‖ < 1 :=
      (isOpen_lt hc2 continuous_const).mem_nhds (by
        show ‖x₀ - x₀‖ < 1
        rw [sub_self, norm_zero]
        exact one_pos)
    exact e1.and e2
  have hev : (fun p : ℝ × E => Θ p.1 p.2) =ᶠ[𝓝 (t₀, x₀)] fun p : ℝ × E => Ω p.1 p.2 := by
    filter_upwards [hopen] with p hp
    exact hagree p hp.1 hp.2
  exact hΩ.contDiffAt.congr_of_eventuallyEq hev

end SmoothFlow

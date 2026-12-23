/-
The graphs of small waves in bands along curves.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Graphs of small waves

A band along a curve is a map of two real variables whose second one is the distance from the
core.  The circles near the core are the graphs of small multiples of periodic functions.

## Main results

* `FarFloer.Signs.bandGraph`: the graphs.
* `FarFloer.Signs.eventually_abs_mul_lt`: small multiples of a periodic function are small.
-/

open Set Function Filter Topology
open scoped Real

namespace FarFloer.Signs

/-- The graphs of the multiple `c` of the waves `h` in the bands `G`. -/
def bandGraph {S n : Type*} (G : n → ℝ × ℝ → S) (h : n → ℝ → ℝ) (c : ℝ) (i : n) (u : ℝ) : S :=
  G i (u, c * h i u)

/-- A periodic continuous function is bounded, so its small multiples are small. -/
theorem eventually_abs_mul_lt {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f (2 * π)) {τ : ℝ}
    (hτ : 0 < τ) : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v, |c * f v| < τ := by
  have h : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) (2 * π), |c * f v| < τ :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun v _ =>
      ((show Continuous fun p : ℝ × ℝ => |p.1 * f p.2| by fun_prop).continuousAt).eventually
        (eventually_lt_nhds (by simpa using hτ))
  filter_upwards [h] with c hc v
  obtain ⟨w, hw, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos v
  rw [e]
  exact hc w ⟨hw.1, hw.2.le⟩

end FarFloer.Signs

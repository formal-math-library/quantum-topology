/-
Logarithms of maps to the circle on simplices.
-/
import Canon.Lemmas.Analysis.AffineSimplex
import Canon.Lemmas.ChernSimons.CircleLevel.AffineFace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Logarithms on simplices

A continuous map of the simplex to the circle has a continuous logarithm, unique up to a constant,
and a continuous logarithm is smooth where the map is.

## Main results

* `CircleLevel.exists_log`, `CircleLevel.log_sub_eq`, `CircleLevel.contDiffAt_of_exp`.
-/

open Set Filter Manifold
open scoped ContDiff Topology Real

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace CircleLevel

variable {k : ℕ}

/-- A retraction of the coordinate space on the affine simplex. -/
def retract (x : Fin k → ℝ) : Fin k → ℝ := fun j =>
  max (x j) 0 / max 1 (∑ l, max (x l) 0)

/-- The retraction is continuous. -/
theorem continuous_retract : Continuous (retract (k := k)) :=
  continuous_pi fun j => ((continuous_apply j).max continuous_const).div
    (continuous_const.max (continuous_finsetSum _ fun l _ =>
      (continuous_apply l).max continuous_const))
    fun _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

/-- The retraction lands in the simplex. -/
theorem retract_mem (x : Fin k → ℝ) : retract x ∈ affineSimplex k := by
  have hpos : (0 : ℝ) < max 1 (∑ l, max (x l) 0) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨fun j => div_nonneg (le_max_right _ _) hpos.le, ?_⟩
  simp only [retract, ← Finset.sum_div]
  rw [div_le_one hpos]
  exact le_max_right _ _

/-- The retraction fixes the simplex. -/
theorem retract_of_mem {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) : retract x = x := by
  funext j
  have h : ∀ l, max (x l) 0 = x l := fun l => max_eq_left (hx.1 l)
  simp only [retract, h, max_eq_left hx.2, div_one]

/-- The simplex lies in the closed unit ball. -/
theorem norm_le_one {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 j)]
    exact (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ j)).trans hx.2

/-- A continuous map of the coordinate space to the circle has a continuous logarithm. -/
theorem exists_log (φ : C(Fin k → ℝ, Circle)) :
    ∃ θ : C(Fin k → ℝ, ℝ), ∀ x, Circle.exp (θ x) = φ x := by
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts φ
    (a₀ := 0) (e₀ := Complex.arg (φ 0 : ℂ)) (Circle.exp_arg _)
  exact ⟨θ, fun x => congrFun hθ x⟩

/-- A map that is continuous on the simplex has a continuous logarithm there. -/
theorem exists_log_of_continuousOn {φ : (Fin k → ℝ) → Circle}
    (hφ : ContinuousOn φ (affineSimplex k)) :
    ∃ θ : (Fin k → ℝ) → ℝ, Continuous θ ∧ ∀ x ∈ affineSimplex k, Circle.exp (θ x) = φ x := by
  obtain ⟨θ, hθ⟩ := exists_log
    ⟨φ ∘ retract, hφ.comp_continuous continuous_retract retract_mem⟩
  exact ⟨θ, θ.continuous, fun x hx => (hθ x).trans (congrArg φ (retract_of_mem hx))⟩

/-- Two logarithms of one map on a preconnected set differ by a constant. -/
theorem log_sub_eq {s : Set (Fin k → ℝ)} (hs : IsPreconnected s) {θ θ' : (Fin k → ℝ) → ℝ}
    (hθ : ContinuousOn θ s) (hθ' : ContinuousOn θ' s)
    (h : ∀ x ∈ s, Circle.exp (θ x) = Circle.exp (θ' x)) {x y : Fin k → ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : θ x - θ' x = θ y - θ' y := by
  have hmaps : MapsTo (fun z => θ z - θ' z) s (AddSubgroup.zmultiples (2 * π) : Set ℝ) :=
    fun z hz => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h z hz)
      exact ⟨n, by simp [hn]⟩
  exact hs.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π) : Set ℝ))
    (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _))
    (hθ.sub hθ') hmaps hx hy

/-- The inclusion of the circle is smooth. -/
theorem contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
  contMDiff_coe_sphere (E := ℂ)

/-- A continuous logarithm of a smooth map is smooth. -/
theorem contDiffAt_of_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (hf : ContinuousAt f x)
    (he : ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ (fun y => Circle.exp (f y)) x) : ContDiffAt ℝ ∞ f x := by
  set g : E → ℂ := fun y => (Circle.exp (f y) : ℂ) * (Circle.exp (-f x) : ℂ)
  have hg : ContDiffAt ℝ ∞ g x :=
    (contMDiffAt_iff_contDiffAt.1 ((contMDiff_circle_coe _).comp x he)).mul contDiffAt_const
  have hgx : g x = 1 := by
    simp only [g]
    rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  have hlog : ContDiffAt ℝ ∞ (fun y => Complex.log (g y)) x :=
    ((Complex.contDiffAt_log (x := g x) (n := ∞) (by rw [hgx]; exact Complex.one_mem_slitPlane)
      ).restrict_scalars ℝ).comp x hg
  have him : ContDiffAt ℝ ∞ (fun y => f x + (Complex.log (g y)).im) x :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp x hlog)
  refine him.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 x, f y - f x ∈ Ioo (-π) π :=
    (hf.sub continuousAt_const).eventually_mem (by
      simp only [Pi.sub_apply, sub_self]; exact Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos)
          Real.pi_pos)
  filter_upwards [hev] with y hy
  rw [show g y = (Circle.exp (f y - f x) : ℂ) by
    simp only [g]; rw [← Circle.coe_mul, ← Circle.exp_add, sub_eq_add_neg], Complex.log_im,
    Circle.arg_exp hy.1 hy.2.le]
  ring

end CircleLevel

/-
Plane conics parametrised by functions with simple poles at `0` and `∞`.
-/
import Canon.Lemmas.ComplementaryLemmas.TopologicalRecursion.CircleLoops
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The functions `a z + b / z` on the sphere

Two such functions parametrise a conic with two points at infinity. The spectral curves of the
Gaussian matrix models are of this kind, with `x = z + 1 / z`.

## Main results

* `ComplementaryLemmas.LaurentCurves.injOn_laurent`: two independent functions separate the points other
  than `∞`.
* `ComplementaryLemmas.LaurentCurves.exists_loop`: over a circle of radius greater than `2` in the plane of
  `x = z + 1 / z` there is a loop with `|z| > 1`, and the integral of `(c z + d / z) dx` along it is
  `2 π i (c - d)`.
-/

noncomputable section

open Complex Filter OnePoint Set
open scoped ContDiff Manifold Topology

namespace ComplementaryLemmas.LaurentCurves

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace

variable (a b c d : ℂ)

/-- The function `a z + b / z` on the sphere. Its value at the poles `0` and `∞` is `0`. -/
def laurent (p : OnePoint ℂ) : ℂ :=
  p.elim 0 fun z => a * z + b * z⁻¹

@[simp] theorem laurent_coe (z : ℂ) : laurent a b (z : OnePoint ℂ) = a * z + b * z⁻¹ := rfl

theorem extChartAt_coe_apply (z : ℂ) : extChartAt 𝓘(ℂ) (z : OnePoint ℂ) z = z :=
  chartZero_coe z

theorem extChartAt_infty_apply : extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0 := by
  change chartInfty (∞ : OnePoint ℂ) = 0
  rw [chartInfty_apply, sphereInv_infty, chartZero_coe]

theorem laurent_comp_coe (z : ℂ) : laurent a b ∘ (extChartAt 𝓘(ℂ) (z : OnePoint ℂ)).symm =
    fun w : ℂ => a * w + b * w⁻¹ :=
  funext fun _ => rfl

theorem laurent_comp_infty : laurent a b ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm =
    fun w : ℂ => a * w⁻¹ + b * w := by
  funext w
  change laurent a b (chartInfty.symm w) = _
  rw [chartInfty_symm_apply]
  by_cases hw : w = 0
  · rw [hw, sphereInv_zero, inv_zero, mul_zero, mul_zero, add_zero]
    rfl
  · rw [sphereInv_coe_of_ne hw, laurent_coe, inv_inv]

theorem meromorphicAt_laurent (p : OnePoint ℂ) :
    MeromorphicAt (laurent a b ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [laurent_comp_infty]
    exact ((MeromorphicAt.const a _).mul (MeromorphicAt.id _).inv).add
      ((MeromorphicAt.const b _).mul (MeromorphicAt.id _))
  | coe z =>
    rw [laurent_comp_coe]
    exact ((MeromorphicAt.const a _).mul (MeromorphicAt.id _)).add
      ((MeromorphicAt.const b _).mul (MeromorphicAt.id _).inv)

theorem analyticAt_laurent {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (laurent a b ∘ (extChartAt 𝓘(ℂ) (z : OnePoint ℂ)).symm)
      (extChartAt 𝓘(ℂ) (z : OnePoint ℂ) z) := by
  rw [laurent_comp_coe, extChartAt_coe_apply]
  exact (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul (analyticAt_id.inv hz))

variable {a b c d}

/-- The function `a / w + b w` has a pole at `0`. -/
theorem not_analyticAt_zero (ha : a ≠ 0) : ¬ AnalyticAt ℂ (fun w : ℂ => a * w⁻¹ + b * w) 0 := by
  intro h
  have h1 : Tendsto (fun w : ℂ => w * (a * w⁻¹ + b * w)) (𝓝[≠] 0) (𝓝 (0 * (a * 0⁻¹ + b * 0))) :=
    (continuousAt_id.mul h.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => a + b * w ^ 2) (𝓝[≠] 0) (𝓝 (a + b * 0 ^ 2)) :=
    (by fun_prop : Continuous fun w : ℂ => a + b * w ^ 2).continuousAt.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun w : ℂ => w * (a * w⁻¹ + b * w)) (𝓝[≠] 0) (𝓝 (a + b * 0 ^ 2)) := by
    refine h2.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have : w ≠ 0 := hw
    field_simp
  have h4 := tendsto_nhds_unique h1 h3
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h4
  exact ha h4.symm

/-- The function `a z + b / z` is holomorphic at nonzero points of the plane only. -/
theorem exists_eq_coe (ha : a ≠ 0) (hb : b ≠ 0) {p : OnePoint ℂ}
    (h : AnalyticAt ℂ (laurent a b ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    ∃ z : ℂ, z ≠ 0 ∧ p = z := by
  induction p using OnePoint.rec with
  | infty =>
    rw [laurent_comp_infty, extChartAt_infty_apply] at h
    exact (not_analyticAt_zero ha h).elim
  | coe z =>
    refine ⟨z, ?_, rfl⟩
    rintro rfl
    rw [laurent_comp_coe, extChartAt_coe_apply] at h
    exact not_analyticAt_zero (b := a) hb (h.congr (.of_forall fun w => add_comm _ _))

/-- Two independent functions separate the points other than `∞`. -/
theorem injOn_laurent (h : a * d - b * c ≠ 0) : ∃ s : Set (OnePoint ℂ), s.Finite ∧
    InjOn (fun p => (laurent a b p, laurent c d p)) sᶜ := by
  have key : ∀ z : ℂ, z = (d * laurent a b z - b * laurent c d z) / (a * d - b * c) := fun z => by
    rw [eq_div_iff h, laurent_coe, laurent_coe]
    ring
  refine ⟨{(∞ : OnePoint ℂ)}, finite_singleton _, fun p hp q hq hpq => ?_⟩
  obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 hp
  obtain ⟨w, rfl⟩ := ne_infty_iff_exists.1 hq
  rw [Prod.mk.injEq] at hpq
  rw [key z, key w, hpq.1, hpq.2]

/-- Over a circle of radius `r > 2` in the plane of `x = z + 1 / z` there is a loop with `|z| > 1`,
and the integral of `(c z + d / z) dx` along this loop, run clockwise, is `2 π i (c - d)`. -/
theorem exists_loop {r : ℝ} (hr : 2 < r) : ∃ z : ℝ → ℂ, Continuous z ∧ z 0 = z 1 ∧
    (∀ t, 1 < ‖z t‖) ∧ (∀ t, z t + (z t)⁻¹ = r * exp (-(2 * Real.pi * I * t))) ∧
      ∀ c d : ℂ, (2 * Real.pi * I)⁻¹ * ∫ t in (0 : ℝ)..1, (c * z t + d * (z t)⁻¹) *
        deriv (fun t => z t + (z t)⁻¹) t = c - d := by
  obtain ⟨z, hz, hz1, hzx, hper⟩ := CircleLoops.exists_joukowsky_loop hr
  have hz0 : ∀ t, z t ≠ 0 := fun t => norm_pos_iff.1 (zero_lt_one.trans (hz1 t))
  have h01 : z 0 = z 1 := by rw [← hper 0, zero_add]
  refine ⟨z, hz.continuous, h01, hz1, hzx, fun c d => ?_⟩
  have hz' : ContDiff ℝ 1 z := hz.of_le (by simp)
  have hx : ContDiff ℝ 1 fun t => z t + (z t)⁻¹ := hz'.add (hz'.inv hz0)
  have hxd : ∀ t, HasDerivAt (fun t => z t + (z t)⁻¹) (deriv (fun t => z t + (z t)⁻¹) t) t :=
    fun t => (hx.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hxc : Continuous (deriv fun t => z t + (z t)⁻¹) := hx.continuous_deriv le_rfl
  have h1 : ∫ t in (0 : ℝ)..1, (z t + (z t)⁻¹) * deriv (fun t => z t + (z t)⁻¹) t = 0 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (z t + (z t)⁻¹) ^ 2 / 2)
        ((z t + (z t)⁻¹) * deriv (fun t => z t + (z t)⁻¹) t) t := fun t _ => by
      refine (((hxd t).pow 2).div_const 2).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hx.continuous.mul hxc).intervalIntegrable 0 1), h01, sub_self]
  have h2 := CircleLoops.integral_eq (q := 1) (x := fun t => z t + (z t)⁻¹)
    (y := fun t => (z t - (z t)⁻¹) / 2) (zero_lt_two.trans hr) (fun t _ => hzx t)
    (fun t _ => by field_simp [hz0 t]; ring) fun t _ => by
      have e1 : (z t - (z t)⁻¹) / 2 - (z t + (z t)⁻¹) / 2 = -(z t)⁻¹ := by ring
      have e2 : (z t - (z t)⁻¹) / 2 + (z t + (z t)⁻¹) / 2 = z t := by ring
      rw [e1, e2, norm_neg, norm_inv]
      exact (inv_lt_one_of_one_lt₀ (hz1 t)).trans (hz1 t)
  have h3 : ∀ t, (c * z t + d * (z t)⁻¹) * deriv (fun t => z t + (z t)⁻¹) t =
      (c + d) / 2 * ((z t + (z t)⁻¹) * deriv (fun t => z t + (z t)⁻¹) t) +
        (c - d) * ((z t - (z t)⁻¹) / 2 * deriv (fun t => z t + (z t)⁻¹) t) := fun t => by ring
  have i1 : IntervalIntegrable (fun t => (c + d) / 2 * ((z t + (z t)⁻¹) *
      deriv (fun t => z t + (z t)⁻¹) t)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hx.continuous.mul hxc)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun t => (c - d) * ((z t - (z t)⁻¹) / 2 *
      deriv (fun t => z t + (z t)⁻¹) t)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (((hz'.sub (hz'.inv hz0)).continuous.div_const 2).mul
      hxc)).intervalIntegrable 0 1
  simp only [h3]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, mul_zero, zero_add, mul_left_comm, h2, mul_one]

end ComplementaryLemmas.LaurentCurves

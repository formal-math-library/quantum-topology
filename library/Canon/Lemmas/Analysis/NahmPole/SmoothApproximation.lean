/-
Smooth approximation of functions with square integrable weak first derivatives.
-/
import Canon.Lemmas.Analysis.DiracSystem.Friedrichs
import Canon.Lemmas.Analysis.DiracSystem.Smooth
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth approximation with compact support

A function with compact support and square integrable weak first derivatives is the limit in
square mean, together with these derivatives, of smooth functions supported in a given
neighbourhood of its support; and weighted squares converge along such limits.  This carries a
priori inequalities from smooth functions to Sobolev classes.

## Main results

* `NahmPole.exists_smooth_approx`: the approximation.
* `NahmPole.tendsto_integral_weight_norm_sq`: weighted squares converge.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

/-- Convergence in square mean gives convergence of weighted squares, for a bounded weight. -/
theorem tendsto_integral_weight_norm_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] {w : E → ℝ} (hw : AEStronglyMeasurable w μ) {M : ℝ}
    (hwM : ∀ x, |w x| ≤ M) {u : E → F} {φ : ℕ → E → F} (hu : MemLp u 2 μ)
    (hφ : ∀ n, MemLp (φ n) 2 μ)
    (h : Tendsto (fun n => ∫ x, ‖φ n x - u x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x * ‖φ n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, w x * ‖u x‖ ^ 2 ∂μ)) := by
  have iw : ∀ {f : E → F}, MemLp f 2 μ → Integrable (fun x => w x * ‖f x‖ ^ 2) μ := fun hf =>
    hf.norm.integrable_sq.bdd_mul hw (Eventually.of_forall hwM)
  have id : ∀ n, Integrable (fun x => ‖φ n x - u x‖ ^ 2) μ := fun n =>
    ((hφ n).sub hu).norm.integrable_sq
  have iu : Integrable (fun x => ‖u x‖ ^ 2) μ := hu.norm.integrable_sq
  refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun b hb =>
    Eventually.of_forall fun n => hb.trans_le (norm_nonneg _), fun b hb => ?_⟩)
  set P := ∫ x, ‖u x‖ ^ 2 ∂μ
  have hP : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
  set s := b / (2 * (|M| + 1) * (P + 1)) with hs_def
  have hs : 0 < s := by positivity
  have key : ∀ n, ‖(∫ x, w x * ‖φ n x‖ ^ 2 ∂μ) - ∫ x, w x * ‖u x‖ ^ 2 ∂μ‖ ≤
      |M| * ((1 + 1 / s) * (∫ x, ‖φ n x - u x‖ ^ 2 ∂μ) + s * P) := by
    intro n
    rw [← integral_sub (iw (hφ n)) (iw hu)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((id n).const_mul _)
      (iu.const_mul _), ← integral_const_mul]
    refine integral_mono ((iw (hφ n)).sub (iw hu)).norm
      ((((id n).const_mul _).add (iu.const_mul _)).const_mul _) fun x => ?_
    simp only [Real.norm_eq_abs, ← mul_sub, abs_mul]
    refine mul_le_mul ((hwM x).trans (le_abs_self M)) ?_ (abs_nonneg _) (abs_nonneg _)
    have h1 : |‖φ n x‖ - ‖u x‖| ≤ ‖φ n x - u x‖ := abs_norm_sub_norm_le _ _
    have h2 : |‖φ n x‖ ^ 2 - ‖u x‖ ^ 2| ≤
        ‖φ n x - u x‖ ^ 2 + 2 * ‖φ n x - u x‖ * ‖u x‖ := by
      rw [abs_le] at h1 ⊢
      constructor <;> nlinarith [norm_nonneg (φ n x), norm_nonneg (u x)]
    have h3 : 2 * ‖φ n x - u x‖ * ‖u x‖ ≤ 1 / s * ‖φ n x - u x‖ ^ 2 + s * ‖u x‖ ^ 2 := by
      have e : 1 / s * ‖φ n x - u x‖ ^ 2 + s * ‖u x‖ ^ 2 - 2 * ‖φ n x - u x‖ * ‖u x‖ =
          (‖φ n x - u x‖ - s * ‖u x‖) ^ 2 / s := by field_simp; ring
      have : 0 ≤ (‖φ n x - u x‖ - s * ‖u x‖) ^ 2 / s := by positivity
      linarith
    linarith
  have hsP : |M| * (s * P) < b / 2 + b / 4 := by
    have e : (|M| + 1) * (s * (P + 1)) = b / 2 := by rw [hs_def]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one P)) hs.le)
      (abs_nonneg M)]
  have hlim : Tendsto (fun n => |M| * ((1 + 1 / s) * (∫ x, ‖φ n x - u x‖ ^ 2 ∂μ) + s * P)) atTop
      (𝓝 (|M| * (s * P))) := by
    simpa using ((h.const_mul (1 + 1 / s)).add_const (s * P)).const_mul |M|
  filter_upwards [(tendsto_order.1 hlim).2 b (hsP.trans (by linarith))] with n hn
  exact (key n).trans_lt hn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*}

/-- A function with compact support and square integrable weak first derivatives is approximated
by smooth functions supported within `r` of the support. -/
theorem exists_smooth_approx {K : Set E} {r : ℝ} (hr : 0 < r) {v : ι → E}
    {u : E → F} {g : ι → E → F} (hu : MemLp u 2 μ) (hu0 : ∀ x ∉ K, u x = 0)
    (hg : ∀ i, MemLp (g i) 2 μ) (hd : ∀ i, DiracSystem.HasWeakDeriv μ u (v i) (g i)) :
    ∃ φ : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (φ n)) ∧ (∀ n, tsupport (φ n) ⊆ cthickening r K) ∧
      Tendsto (fun n => ∫ x, ‖φ n x - u x‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => ∫ x, ‖fderiv ℝ (φ n) x (v i) - g i x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  set ε : ℕ → ℝ := fun n => r / (n + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεr : ∀ n, ε n ≤ r := fun n =>
    div_le_self hr.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hlim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hε0⟩
    simpa [hε, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  refine ⟨fun n => DiracSystem.mollify μ (ε n) u,
    fun n => DiracSystem.contDiff_mollify (hε0 n) (hu.locallyIntegrable one_le_two),
    fun n => closure_minimal (fun x hx => ?_) isClosed_cthickening,
    (DiracSystem.tendsto_integral_norm_sq_mollify_sub hu).comp hlim, fun i => ?_⟩
  · by_contra hxK
    refine hx (DiracSystem.mollify_eq_zero (hε0 n) fun y hy => hu0 y fun hyK => hxK ?_)
    exact mem_cthickening_of_dist_le x y r K hyK (by rw [dist_eq_norm]; exact hy.le.trans (hεr n))
  · simp only [(hd i).fderiv_mollify hu (hg i) (hε0 _)]
    exact (DiracSystem.tendsto_integral_norm_sq_mollify_sub (hg i)).comp hlim

end NahmPole

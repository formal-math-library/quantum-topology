import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Sections
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# An operator of infinite order

For a holomorphic function `f` the series `∑ f⁽ⁿ⁾ / (n!)²` converges, by Cauchy's estimates, to a
holomorphic function on the same open subset of the complex line. The value of the series at the
origin for `f = zᵐ` is `1 / m!`, so the operator has no finite order.

## Main results

* `ComplementaryLemmas.InfiniteOrder.differentiableOn_series`
* `ComplementaryLemmas.InfiniteOrder.series_pow_zero`
* `ComplementaryLemmas.InfiniteOrder.onSections`: the operator on the functions on an open subset.
-/

open Filter Metric Nat TopologicalSpace

noncomputable section

namespace ComplementaryLemmas.InfiniteOrder

variable {f g : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

/-- The series `∑ f⁽ⁿ⁾ / (n!)²`. -/
def series (f : ℂ → ℂ) (z : ℂ) : ℂ := ∑' n, iteratedDeriv n f z / (n ! : ℂ) ^ 2

theorem series_congr (h : f =ᶠ[nhds z] g) : series f z = series g z :=
  tsum_congr fun n => by rw [h.iteratedDeriv_eq]

/-- The terms of the series near a point are bounded by those of an exponential series. -/
theorem exists_norm_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hz : z ∈ U) :
    ∃ r > 0, ball z r ⊆ U ∧ ∃ C : ℝ, ∀ n, ∀ w ∈ ball z r,
      ‖iteratedDeriv n f w / (n ! : ℂ) ^ 2‖ ≤ C * ((r⁻¹) ^ n / n !) := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  obtain ⟨C, hC⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hRU)
  have hr : 0 < R / 2 := half_pos hR
  refine ⟨R / 2, hr, (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (half_le_self hR.le))).trans hRU, C, fun n w hw => ?_⟩
  have hw' : closedBall w (R / 2) ⊆ closedBall z R := closedBall_subset_closedBall' (by
    have := (mem_ball.1 hw).le
    linarith)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ((hf.mono (hw'.trans hRU)).diffContOnCl_ball subset_rfl)
    fun x hx => hC x (hw' (sphere_subset_closedBall hx))
  have hn : (0 : ℝ) < n ! := Nat.cast_pos.2 n.factorial_pos
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (pow_pos hn 2)]
  refine h.trans_eq ?_
  rw [inv_pow]
  field_simp

theorem summable_series (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hz : z ∈ U) :
    Summable fun n => iteratedDeriv n f z / (n ! : ℂ) ^ 2 := by
  obtain ⟨r, hr, -, C, hC⟩ := exists_norm_le hU hf hz
  exact ((Real.summable_pow_div_factorial r⁻¹).mul_left C).of_norm_bounded
    fun n => hC n z (mem_ball_self hr)

theorem differentiableOn_series (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (series f) U := fun z hz => by
  obtain ⟨r, hr, hrU, C, hC⟩ := exists_norm_le hU hf hz
  refine ((Complex.differentiableOn_tsum_of_summable_norm
    ((Real.summable_pow_div_factorial r⁻¹).mul_left C) (fun n w hw => ?_) isOpen_ball
      hC).differentiableAt (ball_mem_nhds z hr)).differentiableWithinAt
  have h : AnalyticAt ℂ (iteratedDeriv n f) w := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.analyticAt (hU.mem_nhds (hrU hw))).iterated_deriv n
  exact (h.differentiableAt.div_const _).differentiableWithinAt

theorem series_add (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hz : z ∈ U) : series (f + g) z = series f z + series g z := by
  rw [series, series, series, ← (summable_series hU hf hz).tsum_add (summable_series hU hg hz)]
  refine tsum_congr fun n => ?_
  rw [iteratedDeriv_add (hf.analyticAt (hU.mem_nhds hz)).contDiffAt
    (hg.analyticAt (hU.mem_nhds hz)).contDiffAt, add_div]

theorem series_const_smul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : series (c • f) z = c * series f z := by
  rw [series, series, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc]

theorem series_pow_zero (m : ℕ) : series (fun z => z ^ m) 0 = (m ! : ℂ)⁻¹ := by
  rw [series, tsum_eq_single m fun n hn => by rw [iteratedDeriv_fun_pow_zero, if_neg hn,
      Nat.cast_zero, zero_div],
    iteratedDeriv_fun_pow_zero, if_pos rfl]
  have := Nat.cast_ne_zero (R := ℂ).2 m.factorial_ne_zero
  field_simp

open Holomorphic.Line

/-- The series as an operator on the holomorphic functions on an open subset. -/
def onSections (V : Opens ℂ) : Fn V →ₗ[ℂ] Fn V where
  toFun f := ofDiff V (series (extend f))
    (differentiableOn_series V.isOpen (differentiableOn_extend f))
  map_add' f g := ContMDiffMap.ext fun x =>
    (series_congr (extend_eventuallyEq (F := extend f + extend g) (fun y => by simp) x)).trans
      (series_add V.isOpen (differentiableOn_extend f) (differentiableOn_extend g) x.2)
  map_smul' c f := ContMDiffMap.ext fun x =>
    (series_congr (extend_eventuallyEq (F := c • extend f) (fun y => by simp) x)).trans
      (series_const_smul c _ _)

theorem onSections_apply {V : Opens ℂ} {f : Fn V} {F : ℂ → ℂ} (h : ∀ x : V, f x = F x) (x : V) :
    onSections V f x = series F x :=
  series_congr (extend_eventuallyEq h x)

end ComplementaryLemmas.InfiniteOrder

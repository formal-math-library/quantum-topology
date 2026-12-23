/-
Real Laurent series on a half ring.
-/
import Canon.Lemmas.BareCurves.Node.Equation
import Canon.Lemmas.BareCurves.Node.PowerSeries
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.AnnulusLaurent
import Mathlib.Analysis.Complex.Liouville

/-!
# Laurent series on a half ring

A function on a half ring that is holomorphic inside and real on the real line has at most one
Laurent series with real coefficients.

## Main result

* `BareCurves.Series.eq_zero_of_inner_add_outer_eq_zero`: the series is determined by the function.
-/

open Filter Function Metric Set Topology
open scoped ComplexConjugate

noncomputable section

namespace BareCurves.Series

theorem shift_apply (a : Series) (n : ℕ) : shift a n = a (n + 1) := by
  have h : (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).comp shift =
      lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 (n + 1) := ext_monomial fun i => by
    rw [ContinuousLinearMap.comp_apply, shift_monomial]
    change (if i = 0 then 0 else monomial (i - 1) : Series) n = monomial i (n + 1)
    rcases i with - | i
    · simp [monomial]
    · by_cases h : n = i <;> simp [monomial, lp.single_apply, h]
  exact DFunLike.congr_fun h a

/-- The coefficients of a power series are determined by its values. -/
theorem eq_zero_of_inner_eq_zero {a : Series} (ha : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → a.inner s = 0) :
    a = 0 := by
  have h0 (a : Series) (ha : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → a.inner s = 0) : a 0 = 0 := by
    have h1 : a.inner 0 = a 0 := by
      rw [inner, tsum_eq_single 0 fun i hi => by simp [hi]]
      simp
    have h2 := (a.differentiableOn_inner.continuousOn.continuousAt
      (ball_mem_nhds (0 : ℂ) one_pos)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h3 : a.inner =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs1 using ha s hs1 hs
    exact_mod_cast h1.symm.trans (tendsto_nhds_unique h2 (tendsto_const_nhds.congr' h3.symm))
  suffices h : ∀ n, ∀ a : Series, (∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → a.inner s = 0) → a n = 0 from
    lp.ext (funext fun n => h n a ha)
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine fun a ha => shift_apply a n ▸ ih (shift a) fun s hs hs0 => ?_
    have h1 := ha s hs hs0
    have h2 := inner_mulInner (mem_ball_zero_iff.1 hs).le (monomial 1) (shift a)
    have h3 : mulInner (monomial 1) (shift a) = a := by
      have h4 := mulInner_shift_add a
      rwa [h0 a ha, zero_smul, add_zero] at h4
    rw [h3, h1, inner_eq_sum (mem_ball_zero_iff.1 hs).le (monomial 1), sum_monomial, pow_one] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hs0

theorem inner_conj (a : Series) (s : ℂ) : a.inner (conj s) = conj (a.inner s) := by
  rw [inner, inner, Complex.conj_tsum]
  exact tsum_congr fun i => by simp

theorem outer_conj (a : Series) (s : ℂ) : a.outer (conj s) = conj (a.outer s) := by
  rw [outer_eq_mul_inner, outer_eq_mul_inner, map_mul, ← inner_conj]
  simp [map_ofNat]

/-- The two parts of a Laurent series are determined by its values on half of the ring. -/
theorem eq_zero_of_inner_add_outer_eq_zero {a b : Series}
    (h : ∀ s : ℂ, 0 ≤ s.im → 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 → a.inner s + b.outer s = 0) :
    a = 0 ∧ b = 0 := by
  have h1 (s : ℂ) (hs : 1 / 2 ≤ ‖s‖) (hs' : ‖s‖ ≤ 1) : a.inner s = -b.outer s := by
    rcases le_total 0 s.im with h0 | h0
    · exact eq_neg_of_add_eq_zero_left (h s h0 hs hs')
    · have h2 := h (conj s) (by simpa using h0) (by rwa [Complex.norm_conj])
        (by rwa [Complex.norm_conj])
      rw [inner_conj, outer_conj, ← map_add, map_eq_zero] at h2
      exact eq_neg_of_add_eq_zero_left h2
  -- the two functions together are an entire function
  let H (s : ℂ) : ℂ := if ‖s‖ < 1 then a.inner s else -b.outer s
  have hH (s : ℂ) (hs : 1 / 2 < ‖s‖) : H s = -b.outer s := by
    by_cases hs' : ‖s‖ < 1
    · exact (if_pos hs').trans (h1 s hs.le hs'.le)
    · exact if_neg hs'
  have h2 : ∀ᶠ s : ℂ in cocompact ℂ, 1 / 2 < ‖s‖ :=
    (tendsto_norm_cocompact_atTop).eventually_gt_atTop _
  have h3 : H = const ℂ 0 := by
    refine Differentiable.eq_const_of_tendsto_cocompact (fun s => ?_) ?_
    · rcases lt_or_ge ‖s‖ 1 with hs | hs
      · refine (a.differentiableOn_inner.differentiableAt (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.2 hs))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs)] with z hz
        exact if_pos (mem_ball_zero_iff.1 hz)
      · have hs2 : s ∈ (closedBall (0 : ℂ) (1 / 2))ᶜ := by
          rw [mem_compl_iff, mem_closedBall_zero_iff]
          linarith
        refine (((contDiffOn_inner_outer.2.2 b).2.differentiableAt
          (isClosed_closedBall.isOpen_compl.mem_nhds hs2)).neg).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hs2] with z hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
        exact hH z hz
    · have h4 : Tendsto (fun s : ℂ => (2 * s)⁻¹) (cocompact ℂ) (𝓝 0) := by
        simpa [mul_inv, Metric.cobounded_eq_cocompact] using
          (tendsto_inv₀_cobounded (α := ℂ)).mul_const 2⁻¹
      have h5 := (b.differentiableOn_inner.continuousOn.continuousAt
        (ball_mem_nhds (0 : ℂ) one_pos)).tendsto.comp h4
      have h6 := (h4.mul h5).neg
      rw [zero_mul, neg_zero] at h6
      refine h6.congr' ?_
      filter_upwards [h2] with s hs
      rw [hH s hs, outer_eq_mul_inner]
      rfl
  refine ⟨eq_zero_of_inner_eq_zero fun s hs _ => ?_, eq_zero_of_inner_eq_zero fun x hx hx0 => ?_⟩
  · exact (if_pos (mem_ball_zero_iff.1 hs)).symm.trans (congrFun h3 s)
  · have h4 : (2 * (2 * x)⁻¹)⁻¹ = x := by
      field_simp
    have h5 : 1 / 2 < ‖(2 * x)⁻¹‖ := by
      rw [norm_inv, norm_mul, Complex.norm_two, one_div, inv_lt_inv₀ two_pos (by positivity)]
      linarith [mem_ball_zero_iff.1 hx]
    have h6 := (hH _ h5).symm.trans (congrFun h3 _)
    rw [outer_eq_mul_inner, h4] at h6
    exact (mul_eq_zero.1 (neg_eq_zero.1 h6)).resolve_left hx0

end BareCurves.Series

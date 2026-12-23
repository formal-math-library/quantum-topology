/-
Solutions near zero of a linear equation without slow coordinates.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Duhamel

/-!
# Lines near a rest point

Let `v' + D v = f` for a diagonal operator `D` without small eigenvalues, and let `f` be small
compared with `v`.  On an interval on which `v` is bounded it decays exponentially with the distance
from the ends of the interval.

## Main results

* `SemilinearFlow.exists_norm_le_exp_add_exp`
-/

open Set MeasureTheory
open FarTopology.InstantonClosed.Cylinder (IsSolution cut_apply)

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- The bound, if there is a positive error. -/
private theorem norm_le_exp_add_exp {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ |lam k|) {f v : ℝ → H}
    (hf : Continuous f) (hv : Continuous v) (h : IsSolution b lam f v) {s t V σ : ℝ} (hσ : 0 < σ)
    (hs : ∀ τ ∈ Icc s t, ‖v τ‖ ≤ V ∧ ‖f τ‖ ≤ c / 16 * ‖v τ‖ + σ) {τ : ℝ} (hτ : τ ∈ Icc s t) :
    ‖v τ‖ ≤ 2 * V * (Real.exp (-(c / 2) * (τ - s)) + Real.exp (-(c / 2) * (t - τ))) +
      16 / c * σ := by
  set m : ℝ → ℝ := fun τ =>
    2 * V * (Real.exp (-(c / 2) * (τ - s)) + Real.exp (-(c / 2) * (t - τ))) + 16 / c * σ with hm
  have hV : 0 ≤ V := (norm_nonneg _).trans (hs τ hτ).1
  have hσm (r : ℝ) : 16 / c * σ ≤ m r := le_add_of_nonneg_left (by positivity)
  have hm0 (r : ℝ) : 0 < m r := (by positivity : 0 < 16 / c * σ).trans_le (hσm r)
  have hmc : Continuous m := by fun_prop
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨τ, hτ⟩
    (f := fun r => ‖v r‖ / m r) ((hv.norm.div hmc fun r => (hm0 r).ne').continuousOn)
  set κ := ‖v x‖ / m x with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (norm_nonneg _) (hm0 x).le
  have h1 (r : ℝ) (hr : r ∈ Icc s t) : ‖v r‖ ≤ κ * m r := (div_le_iff₀ (hm0 r)).1 (hmax hr)
  have h2 (r : ℝ) : Real.exp (-(c / 2) * |r - x|) * m r ≤ m x := by
    have h3 {d d' : ℝ} (hd : d' ≤ |r - x| + d) :
        Real.exp (-(c / 2) * |r - x|) * Real.exp (-(c / 2) * d) ≤ Real.exp (-(c / 2) * d') := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h4 := h3 (d := r - s) (d' := x - s) (by linarith [neg_abs_le (r - x)])
    have h5 := h3 (d := t - r) (d' := t - x) (by linarith [le_abs_self (r - x)])
    have h6 : Real.exp (-(c / 2) * |r - x|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (r - x)])
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity : 0 ≤ 2 * V)
    have h8 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ 16 / c * σ)
    simp only [hm]
    linarith
  have h3 (r : ℝ) (hr : r ∈ Icc s t) : Real.exp (-c * |r - x|) * ‖f r‖ ≤
      c / 16 * (κ + 1) * m x * Real.exp (-(c / 2) * |r - x|) := by
    have h4 : σ ≤ c / 16 * m r := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hσm r) (by positivity))
      field_simp
    have h5 : ‖f r‖ ≤ c / 16 * (κ + 1) * m r := by
      linarith [(hs r hr).2, mul_le_mul_of_nonneg_left (h1 r hr) (by positivity : 0 ≤ c / 16)]
    have h6 : Real.exp (-c * |r - x|) =
        Real.exp (-(c / 2) * |r - x|) * Real.exp (-(c / 2) * |r - x|) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h6, mul_assoc, mul_comm (c / 16 * (κ + 1) * m x)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine (mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h2 r) (by positivity)
  have hi (a d : ℝ) : IntervalIntegrable
      (fun r => c / 16 * (κ + 1) * m x * Real.exp (-(c / 2) * |r - x|)) volume a d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h4 : ∫ r in s..x, Real.exp (-c * (x - r)) * ‖f r‖ ≤
      ∫ r in s..x, c / 16 * (κ + 1) * m x * Real.exp (-(c / 2) * |r - x|) := by
    refine intervalIntegral.integral_mono_on hx.1
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hi _ _) fun r hr => ?_
    have h5 := h3 r ⟨hr.1, hr.2.trans hx.2⟩
    rwa [abs_of_nonpos (sub_nonpos.2 hr.2), neg_sub] at h5 ⊢
  have h5 : ∫ r in x..t, Real.exp (-c * (r - x)) * ‖f r‖ ≤
      ∫ r in x..t, c / 16 * (κ + 1) * m x * Real.exp (-(c / 2) * |r - x|) := by
    refine intervalIntegral.integral_mono_on hx.2
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hi _ _) fun r hr => ?_
    have h5 := h3 r ⟨hx.1.trans hr.1, hr.2⟩
    rwa [abs_of_nonneg (sub_nonneg.2 hr.1)] at h5 ⊢
  have h6 : ∫ r in s..t, Real.exp (-(c / 2) * |r - x|) ≤ 4 / c := by
    have hst := hx.1.trans hx.2
    refine (intervalIntegral.integral_mono_interval (by linarith [hx.2]) hst (by linarith [hx.1])
      (ae_of_all _ fun r => Real.exp_nonneg _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans
      ((integral_exp_neg_mul_abs_le (half_pos hc) (sub_nonneg.2 hst) x).trans_eq ?_)
    field_simp
    norm_num
  have h7 := norm_le_of_cut_le (fun F hF => norm_cut_le_past hf h hF hx.1)
    (fun F hF => norm_cut_le_future hf h hF hx.2) (C := 0) fun F hF => by
      obtain rfl : F = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => (hF k hk).not_ge (hlam k)
      simp [cut_apply]
  have h8 {d : ℝ} (hd : 0 ≤ d) : Real.exp (-c * d) ≤ Real.exp (-(c / 2) * d) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hst := hx.1.trans hx.2
  have h9 := mul_le_mul (h8 (sub_nonneg.2 hx.1)) (hs s ⟨le_rfl, hst⟩).1 (norm_nonneg _)
    (Real.exp_nonneg _)
  have h10 := mul_le_mul (h8 (sub_nonneg.2 hx.2)) (hs t ⟨hst, le_rfl⟩).1 (norm_nonneg _)
    (Real.exp_nonneg _)
  have h11 := intervalIntegral.integral_add_adjacent_intervals (hi s x) (hi x t)
  rw [intervalIntegral.integral_const_mul _ _ (a := s) (b := t)] at h11
  have h12 := mul_le_mul_of_nonneg_left h6
    (mul_nonneg (by positivity) (hm0 x).le : 0 ≤ c / 16 * (κ + 1) * m x)
  have h13 : c / 16 * (κ + 1) * m x * (4 / c) = (κ + 1) / 4 * m x := by
    field_simp
    ring
  have h14 : ‖v x‖ = κ * m x := (div_mul_cancel₀ _ (hm0 x).ne').symm
  have h15 : V * (Real.exp (-(c / 2) * (x - s)) + Real.exp (-(c / 2) * (t - x))) ≤ 1 / 2 * m x := by
    simp only [hm]
    linarith [(by positivity : 0 ≤ 16 / c * σ)]
  have h16 : κ ≤ 1 := by
    have h17 : κ * m x ≤ (1 / 2 + (κ + 1) / 4) * m x := by linarith
    linarith [le_of_mul_le_mul_right h17 (hm0 x)]
  exact (h1 τ hτ).trans (mul_le_of_le_one_left (hm0 τ).le h16)

/-- **Lines near a rest point**: where the right side is small compared with the solution, the
solution decays exponentially with the distance from the ends of the interval. -/
theorem exists_norm_le_exp_add_exp {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ |lam k|) :
    ∃ C : ℝ, ∃ η > 0, ∀ f v : ℝ → H, Continuous f → Continuous v → IsSolution b lam f v →
      ∀ s t V σ : ℝ, 0 ≤ σ → (∀ τ ∈ Icc s t, ‖v τ‖ ≤ V ∧ ‖f τ‖ ≤ η * ‖v τ‖ + σ) → ∀ τ ∈ Icc s t,
        ‖v τ‖ ≤
          C * (V * (Real.exp (-(c / 2) * (τ - s)) + Real.exp (-(c / 2) * (t - τ))) + σ) := by
  refine ⟨2 + 16 / c, c / 16, by positivity, fun f v hf hv h s t V σ hσ hs τ hτ => ?_⟩
  have hV : 0 ≤ V := (norm_nonneg _).trans (hs τ hτ).1
  have h1 (ε : ℝ) (hε : 0 < ε) : ‖v τ‖ ≤ (2 + 16 / c) *
      (V * (Real.exp (-(c / 2) * (τ - s)) + Real.exp (-(c / 2) * (t - τ))) + σ) + ε := by
    have h2 := norm_le_exp_add_exp hc hlam hf hv h (σ := σ + c / 16 * ε) (V := V)
      (add_pos_of_nonneg_of_pos hσ (by positivity))
      (fun r hr => ⟨(hs r hr).1,
        (hs r hr).2.trans (by linarith [(by positivity : 0 ≤ c / 16 * ε)])⟩) hτ
    have h3 : 16 / c * (c / 16 * ε) = ε := by field_simp
    have h4 : 0 ≤
        16 / c * (V * (Real.exp (-(c / 2) * (τ - s)) + Real.exp (-(c / 2) * (t - τ)))) := by
      positivity
    linarith
  exact le_of_forall_pos_le_add h1

end SemilinearFlow

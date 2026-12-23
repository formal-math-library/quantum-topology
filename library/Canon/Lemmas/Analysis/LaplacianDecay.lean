/-
Exponential decay of the derivatives of a function on the plane from that of its Laplacian.
-/
import Canon.Lemmas.Analysis.LaplacianGradient
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Decay of derivatives on the plane

The derivative of a function at a point is bounded by the function and its Laplacian on a disc
about the point. As the Laplacian commutes with derivatives, a function decays exponentially with
all its derivatives up to order `n + 1` when it decays and its Laplacian decays up to order `n`.

## Main results

* `LaplacianDecay.norm_fderiv_le`: the estimate on a disc.
* `LaplacianDecay.isBigO_iteratedFDeriv`: exponential decay of the derivatives.
-/

open Asymptotics Complex Filter FloerAnalysis InnerProductSpace Laplacian Metric
open scoped ContDiff Topology

noncomputable section

namespace LaplacianDecay

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {z : ℂ} {c : ℝ}

/-- The derivative at the centre of a disc is bounded by the function and its Laplacian. -/
theorem norm_fderiv_le {M N : ℝ} (hf : ContDiff ℝ 2 f) (hM : ∀ w ∈ closedBall z 2, ‖f w‖ ≤ M)
    (hN : ∀ w ∈ closedBall z 2, ‖Δ f w‖ ≤ N) : ‖fderiv ℝ f z‖ ≤ 4 * M + N := by
  have h := norm_fderiv_le_of_contDiffOn two_pos isOpen_univ (Set.subset_univ _) hf.contDiffOn hM hN
  rw [finrank_real_complex, Nat.cast_ofNat] at h
  linarith [(norm_nonneg _).trans (hM z (mem_closedBall_self zero_le_two))]

/-- The derivative decays exponentially when the function and its Laplacian do. -/
theorem isBigO_fderiv (hf : ContDiff ℝ 2 f)
    (h0 : f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖))
    (h1 : Δ f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖)) :
    fderiv ℝ f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) := by
  obtain ⟨A, hA0, hA⟩ := h0.exists_pos
  obtain ⟨B, hB0, hB⟩ := h1.exists_pos
  have h2 := hA.bound.and hB.bound
  rw [← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h2
  obtain ⟨R, -, hR⟩ := h2
  refine IsBigO.of_bound ((4 * A + B) * Real.exp (2 * |c|)) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 2)] with z hz
  have h3 : ∀ w ∈ closedBall z 2, R ≤ ‖w‖ ∧ ‖Real.exp (-c * ‖w‖)‖ ≤
      Real.exp (2 * |c|) * ‖Real.exp (-c * ‖z‖)‖ := fun w hw => by
    have h4 := (abs_norm_sub_norm_le z w).trans (mem_closedBall_iff_norm'.1 hw)
    refine ⟨by linarith [(abs_le.1 h4).2], ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_add, Real.exp_le_exp]
    have h5 := (le_abs_self _).trans_eq (abs_mul c (‖z‖ - ‖w‖))
    have h6 := mul_le_mul_of_nonneg_left h4 (abs_nonneg c)
    linarith
  refine (norm_fderiv_le hf (fun w hw => ((hR (h3 w hw).1).1).trans
    (mul_le_mul_of_nonneg_left (h3 w hw).2 hA0.le)) fun w hw => ((hR (h3 w hw).1).2).trans
      (mul_le_mul_of_nonneg_left (h3 w hw).2 hB0.le)).trans_eq (by ring)

/-- **Exponential decay of the derivatives** from that of the Laplacian. -/
theorem isBigO_iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
    {n : ℕ} (hf : ContDiff ℝ ∞ f) (h0 : f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖))
    (h1 : ∀ k ≤ n, iteratedFDeriv ℝ k (Δ f) =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖)) :
    iteratedFDeriv ℝ (n + 1) f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) := by
  have h2 : fderiv ℝ f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) :=
    isBigO_fderiv (contDiff_infty.1 hf 2) h0
      ((isBigO_of_le _ fun _ => norm_iteratedFDeriv_zero.ge).trans (h1 0 n.zero_le))
  suffices h : iteratedFDeriv ℝ n (fderiv ℝ f) =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) from
    (isBigO_of_le _ fun _ => norm_iteratedFDeriv_fderiv.ge).trans h
  cases n with
  | zero => exact (isBigO_of_le _ fun _ => norm_iteratedFDeriv_zero.le).trans h2
  | succ n =>
    refine isBigO_iteratedFDeriv (hf.fderiv_right le_rfl) h2 fun k hk => ?_
    rw [funext (laplacian_fderiv (contDiff_infty.1 hf 3))]
    exact (isBigO_of_le _ fun _ => norm_iteratedFDeriv_fderiv.le).trans (h1 (k + 1) (by lia))

/-- The derivatives of a product of two functions with exponentially decaying derivatives. -/
theorem isBigO_iteratedFDeriv_smul {u : ℂ → ℝ} {n : ℕ} (hc : 0 ≤ c) (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ k ≤ n, iteratedFDeriv ℝ k u =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖))
    (h1 : ∀ k ≤ n, iteratedFDeriv ℝ k f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖)) :
    iteratedFDeriv ℝ n (fun z => u z • f z) =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) := by
  have h2 : (fun z : ℂ => Real.exp (-c * ‖z‖)) =O[cocompact ℂ] fun _ => (1 : ℝ) :=
    isBigO_of_le _ fun z => by
      rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.2 (by positivity)
  refine IsBigO.trans (IsBigO.of_norm_le fun z =>
    norm_iteratedFDeriv_smul_le hu hf z (mod_cast le_top)) (IsBigO.fun_sum fun i hi => ?_)
  have h3 := (((h0 i (by simp at hi; lia)).norm_left.trans h2).const_mul_left (n.choose i)).mul
    (h1 (n - i) (n.sub_le i)).norm_left
  simpa using h3

/-- Functions that agree near infinity have the same derivatives there. -/
theorem iteratedFDeriv_eventuallyEq {g : ℂ → F} {R : ℝ} (h : ∀ w, R < ‖w‖ → f w = g w) (n : ℕ) :
    iteratedFDeriv ℝ n f =ᶠ[cocompact ℂ] iteratedFDeriv ℝ n g := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  refine (EventuallyEq.iteratedFDeriv ℝ ?_ n).eq_of_nhds
  exact (continuous_norm.continuousAt.eventually_const_lt hz).mono h

/-- A continuous function that decays exponentially at infinity has an exponential bound. -/
theorem exists_norm_le (hf : Continuous f) (h : f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖)) :
    ∃ C, ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖) := by
  obtain ⟨A, hA⟩ := h.bound
  obtain ⟨K, hK, hKA⟩ := mem_cocompact.1 hA
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => Real.exp (c * ‖z‖) • f z) (by fun_prop)
  refine ⟨max A B, fun z => ?_⟩
  by_cases hz : z ∈ K
  · have h1 := hB z hz
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h1.trans (le_max_right _ _)
  · have h1 : ‖f z‖ ≤ A * ‖Real.exp (-c * ‖z‖)‖ := hKA hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- The Laplacian of an exponential. -/
theorem laplacian_exp (m : ℂ →L[ℝ] ℝ) (b : ℝ) (z : ℂ) :
    Δ (fun w => Real.exp (m w + b)) z = (m 1 ^ 2 + m I ^ 2) * Real.exp (m z + b) := by
  have h1 (w : ℂ) : HasFDerivAt (fun w => Real.exp (m w + b)) (Real.exp (m w + b) • m) w :=
    (m.hasFDerivAt.add_const b).exp
  have h2 : fderiv ℝ (fun w => Real.exp (m w + b)) = fun w => Real.exp (m w + b) • m :=
    funext fun w => (h1 w).fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, h2, ((h1 z).smul_const m).fderiv]
  simp
  ring

/-- **Comparison with an exponential.** A function that tends to zero at infinity, with
`c² φ ≤ Δ φ` where it is positive outside a disc, decays exponentially. -/
theorem le_exp_of_le_laplacian {φ : ℂ → ℝ} {R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hφ : ContDiff ℝ 2 φ) (h0 : Tendsto φ (cocompact ℂ) (𝓝 0)) (h1 : ∀ w, R ≤ ‖w‖ → φ w ≤ 1)
    (h2 : ∀ w, R < ‖w‖ → 0 < φ w → c ^ 2 * φ w ≤ Δ φ w) (hz : R ≤ ‖z‖) :
    φ z ≤ Real.exp (-c * (‖z‖ - R)) := by
  by_contra! h
  have hz0 : ‖z‖ ≠ 0 := (hR.trans_le hz).ne'
  set e : ℂ := (‖z‖⁻¹ : ℝ) • z with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0]
  have hez : inner ℝ e z = ‖z‖ := by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hz0]
  have hew (w : ℂ) : inner ℝ e w ≤ ‖w‖ := by simpa [he1] using real_inner_le_norm e w
  set m : ℂ →L[ℝ] ℝ := -c • innerSL ℝ e with hm
  have hmw (w : ℂ) : m w + c * R = -c * (inner ℝ e w - R) := by simp [hm]; ring
  have hm2 : m 1 ^ 2 + m I ^ 2 = c ^ 2 := by
    have h3 : e.re ^ 2 + e.im ^ 2 = 1 := by
      rw [← one_pow 2, ← he1, ← normSq_eq_norm_sq, normSq_apply]; ring
    simp [hm]
    linear_combination c ^ 2 * h3
  set f : ℂ → ℝ := fun w => φ w - Real.exp (m w + c * R) with hf
  have hfφ (w : ℂ) : f w < φ w := sub_lt_self _ (Real.exp_pos _)
  have hfz : 0 < f z := by
    simp only [hf, hmw, hez]
    linarith
  have h3 := h0.eventually_lt_const hfz
  rw [← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h3
  obtain ⟨ρ, -, hρ⟩ := h3
  have hK : IsCompact (closedBall (0 : ℂ) ρ ∩ {w | R ≤ inner ℝ e w}) :=
    (isCompact_closedBall 0 ρ).inter_right (isClosed_le continuous_const (by fun_prop))
  have hfc : Continuous f := hφ.continuous.sub (by fun_prop)
  have hzK : z ∈ closedBall (0 : ℂ) ρ ∩ {w | R ≤ inner ℝ e w} := by
    refine ⟨mem_closedBall_zero_iff.2 (le_of_not_gt fun h => ?_), hz.trans_eq hez.symm⟩
    exact (hρ h.le).not_gt (hfφ z)
  obtain ⟨w, ⟨hw1, hw2⟩, hmax⟩ := hK.exists_isMaxOn ⟨z, hzK⟩ hfc.continuousOn
  have hfw : f z ≤ f w := hmax hzK
  have hw3 : R < inner ℝ e w := by
    refine lt_of_le_of_ne hw2 fun h => ?_
    have h4 : f w = φ w - 1 := by simp only [hf, hmw, ← h, sub_self, mul_zero, Real.exp_zero]
    linarith [h1 w (hw2.trans (hew w))]
  have hw4 : ‖w‖ < ρ :=
    lt_of_not_ge fun h => ((hρ h).trans_le hfw).not_gt (hfφ w)
  have hloc : IsLocalMax f w := by
    refine hmax.isLocalMax (inter_mem (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hw4)) ?_)
    exact ((continuous_const.inner continuous_id).continuousAt.eventually_const_lt hw3).mono
      fun _ => le_of_lt
  have he2 : ContDiff ℝ 2 fun w => Real.exp (m w + c * R) := (m.contDiff.add contDiff_const).exp
  have h5 := hloc.laplacian_nonpos (hφ.sub he2).contDiffAt
  have h6 : Δ f w = Δ φ w - c ^ 2 * Real.exp (m w + c * R) := by
    rw [← hm2, ← laplacian_exp]
    exact hφ.contDiffAt.laplacian_sub he2.contDiffAt
  have h7 := h2 w (hw3.trans_le (hew w)) ((hfz.trans_le hfw).trans (hfφ w))
  have h8 : c ^ 2 * f w = c ^ 2 * φ w - c ^ 2 * Real.exp (m w + c * R) := by rw [hf]; ring
  linarith [mul_pos (pow_pos hc 2) (hfz.trans_le hfw)]

end LaplacianDecay

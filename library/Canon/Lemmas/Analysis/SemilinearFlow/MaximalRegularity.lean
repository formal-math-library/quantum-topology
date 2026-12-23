/-
Maximal regularity of linear equations on the line.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothFlowLines

/-!
# Maximal regularity

Let `v' + D v = f` for a diagonal operator `D`.  The means of the squares of `v'` and `D v` over an
interval are bounded by those of `f` and `v` over a larger interval.

## Main results

* `SemilinearFlow.hasDerivAt_inner_of_isDiagonal`: the derivative of `⟪v, D v⟫`.
* `SemilinearFlow.integral_norm_sq_diagonal_le`: the bound.
-/

open Set MeasureTheory Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- **The quadratic form of a diagonal operator** along a path on which the operator is
continuous. -/
theorem hasDerivAt_inner_of_isDiagonal {v p v' : ℝ → H} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hp : Continuous p) (h : ∀ t, IsDiagonal b lam (v t) (p t)) (t : ℝ) :
    HasDerivAt (fun t => ⟪v t, p t⟫) (2 * ⟪p t, v' t⟫) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hv t)).inner (𝕜 := ℝ)
    (((hp.tendsto t).mono_left nhdsWithin_le_nhds).add_const (p t))
  rw [← two_smul ℝ (p t), real_inner_smul_right, real_inner_comm] at h1
  refine h1.congr fun s => ?_
  have h2 := (h s).inner_eq (h t)
  rw [real_inner_comm] at h2
  simp only [slope, vsub_eq_sub, real_inner_smul_left, inner_sub_left, inner_add_right, h2,
    smul_eq_mul]
  ring

/-- **Maximal regularity** over a window. -/
theorem integral_norm_sq_diagonal_le [CompleteSpace H] {f v p : ℝ → H} (hf : Continuous f)
    (hv : Continuous v) (hp : Continuous p) (h : IsSolution b lam f v)
    (hvp : ∀ t, IsDiagonal b lam (v t) (p t)) (t : ℝ) :
    ∫ s in t..(t + 1), (‖p s‖ ^ 2 + ‖f s - p s‖ ^ 2) ≤
      16 * ∫ s in (t - 1)..(t + 2), (‖f s‖ ^ 2 + ‖v s‖ ^ 2) := by
  have hd (s : ℝ) : HasDerivAt v (f s - p s) s := hasDerivAt_of_forall_inner (b := b) (hf.sub hp)
    (fun k s => (h k s).congr_deriv (by rw [Pi.sub_apply, inner_sub_right, hvp s k])) s
  have hi {g : ℝ → ℝ} (hg : Continuous g) (r s : ℝ) : IntervalIntegrable g volume r s :=
    hg.intervalIntegrable _ _
  let χ : ℝ → ℝ := fun s => (s - (t - 1)) * (t + 2 - s) / 2
  let χ' : ℝ → ℝ := fun s => t + 1 / 2 - s
  have hχ (s : ℝ) : HasDerivAt χ (χ' s) s :=
    ((((hasDerivAt_id s).sub_const _).mul ((hasDerivAt_id s).const_sub _)).div_const 2).congr_deriv
      (by simp only [χ', id]; ring)
  let G : ℝ → ℝ := fun s => 2 * χ s ^ 1 * χ' s * ⟪v s, p s⟫ + χ s ^ 2 * (2 * ⟪p s, f s - p s⟫)
  have hG (s : ℝ) : HasDerivAt (fun s => χ s ^ 2 * ⟪v s, p s⟫) (G s) s :=
    ((hχ s).pow 2).mul (hasDerivAt_inner_of_isDiagonal hd hp hvp s)
  have hGc : Continuous G := by fun_prop
  have h1 : ∫ s in (t - 1)..(t + 2), G s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s) (hi hGc _ _)]
    simp [χ]
  have h2 (s : ℝ) (hs : s ∈ Icc (t - 1) (t + 2)) : χ s ^ 2 * (‖p s‖ ^ 2 + ‖f s - p s‖ ^ 2) ≤
      16 * (‖f s‖ ^ 2 + ‖v s‖ ^ 2) - 2 * G s := by
    have e1 : ‖f s‖ ^ 2 = ‖p s‖ ^ 2 + 2 * ⟪p s, f s - p s⟫ + ‖f s - p s‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    have e2 : 0 ≤ χ s :=
      div_nonneg (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])) zero_le_two
    have e3 : χ s = (9 / 4 - χ' s ^ 2) / 2 := by
      simp only [χ, χ']
      ring
    have e4 : χ' s ^ 2 ≤ 9 / 4 := by linarith
    have e5 : χ s ^ 2 ≤ 8 := by nlinarith [sq_nonneg (χ' s)]
    have e6 : χ s * χ' s * ⟪v s, p s⟫ ≤ |χ' s| * ‖v s‖ * (χ s * ‖p s‖) := by
      have e7 := (le_abs_self (χ' s * ⟪v s, p s⟫)).trans_eq (abs_mul _ _)
      have e8 := e7.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (v s) (p s))
        (abs_nonneg (χ' s)))
      linarith [mul_le_mul_of_nonneg_left e8 e2]
    have e7 := mul_le_mul_of_nonneg_right e4 (sq_nonneg ‖v s‖)
    have e8 := mul_le_mul_of_nonneg_right e5 (sq_nonneg ‖f s‖)
    have e9 : 0 ≤ χ s ^ 2 * ‖p s‖ ^ 2 - 4 * (|χ' s| * ‖v s‖ * (χ s * ‖p s‖)) +
        4 * (χ' s ^ 2 * ‖v s‖ ^ 2) := by
      refine (sq_nonneg (χ s * ‖p s‖ - 2 * (|χ' s| * ‖v s‖))).trans_eq ?_
      rw [← sq_abs (χ' s)]
      ring
    have e10 : 0 ≤ χ s ^ 2 * ‖f s - p s‖ ^ 2 := by positivity
    have e11 : χ s ^ 2 * ‖f s‖ ^ 2 =
        χ s ^ 2 * (‖p s‖ ^ 2 + 2 * ⟪p s, f s - p s⟫ + ‖f s - p s‖ ^ 2) := congrArg _ e1
    simp only [G, pow_one]
    linarith [sq_nonneg ‖v s‖]
  have h3 : Continuous fun s => ‖p s‖ ^ 2 + ‖f s - p s‖ ^ 2 := by fun_prop
  have h4 : Continuous fun s => χ s ^ 2 * (‖p s‖ ^ 2 + ‖f s - p s‖ ^ 2) := by fun_prop
  have h5 : ∫ s in (t - 1)..(t + 2), χ s ^ 2 * (‖p s‖ ^ 2 + ‖f s - p s‖ ^ 2) ≤
      16 * ∫ s in (t - 1)..(t + 2), (‖f s‖ ^ 2 + ‖v s‖ ^ 2) := by
    refine (intervalIntegral.integral_mono_on (by linarith) (hi h4 _ _) (hi (by fun_prop) _ _)
      h2).trans_eq ?_
    rw [intervalIntegral.integral_sub (hi (by fun_prop) _ _) (hi (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, mul_zero,
      sub_zero]
  refine le_trans ?_ h5
  refine (intervalIntegral.integral_mono_on (by linarith) (hi h3 _ _) (hi h4 _ _)
    fun s hs => ?_).trans (intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (ae_of_all _ fun s => by positivity) (hi h4 _ _))
  have h6 : 1 ≤ χ s := by
    simp only [χ]
    nlinarith [hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 hs.2)]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h6)

end SemilinearFlow

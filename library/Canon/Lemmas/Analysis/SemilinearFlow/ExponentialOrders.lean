/-
Half-line solutions which converge exponentially do so in every order.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Convergence
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines

/-!
# Exponential convergence in every order

Let a vector field be smooth in every order of the scale of a solvable operator.  A smooth path
which solves its equation at negative times and converges exponentially to a rest point in one order
does so in every order.

## Main results

* `SemilinearFlow.isBigO_lift_of_isBigO`: the next order.
* `SemilinearFlow.IsScaleField.exists_norm_embed_sub_le`: all orders.
-/

open Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal eq_of_forall_inner_basis)
open SpectralFlow (SolvableOperator)
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- **Solutions which decay exponentially** at an early end decay in the next order. -/
theorem isBigO_lift_of_isBigO {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {R : H →L[ℝ] H} {ρ : ι → ℝ}
    (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) {g : H → H} {p : H} (hg : ContDiffAt ℝ 1 g p)
    {f v v' : ℝ → H} (hf : Continuous f) (hv : Continuous v) (hs : IsSolution b lam f v)
    (hfv : ∀ᶠ t in atBot, f t = g p - g (p + v t)) (hv' : ∀ t, R (v' t) = v t) {μ : ℝ} (hμ : 0 < μ)
    (h : v =O[atBot] fun t => Real.exp (μ * t)) :
    v' =O[atBot] fun t => Real.exp (μ / 2 * t) := by
  have hinj : Function.Injective R := fun x y hxy => eq_of_forall_inner_basis (b := b) fun k => by
    have h1 : ρ k ≠ 0 := by
      rintro h0
      have := hρ k
      rw [h0, abs_zero, zero_mul] at this
      exact this.not_gt hc
    exact mul_left_cancel₀ h1 (by rw [← hR, ← hR, hxy])
  obtain ⟨L, W, hW, hL⟩ := hg.exists_lipschitzOnWith
  obtain ⟨C, hC0, hC⟩ := h.exists_pos
  have hvp : Tendsto (fun t => p + v t) atBot (𝓝 p) := by
    simpa using (h.trans_tendsto (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hμ))).const_add p
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hfv.and ((hvp.eventually hW).and hC.bound))
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le] at hT
  have hp : p ∈ W := mem_of_mem_nhds hW
  set D : ℝ := (1 + L) * C
  have hD : 0 ≤ D := by positivity
  have h1 {t : ℝ} (ht : t ≤ T) : ‖v t‖ ≤ D * Real.exp (μ * t) ∧ ‖f t‖ ≤ D * Real.exp (μ * t) := by
    obtain ⟨h2, h3, h4⟩ := hT t ht
    have h5 : ‖f t‖ ≤ L * ‖v t‖ := by
      rw [h2]
      simpa using hL.norm_sub_le hp h3
    have h6 : D * Real.exp (μ * t) = C * Real.exp (μ * t) + L * (C * Real.exp (μ * t)) := by ring
    rw [h6]
    exact ⟨h4.trans (le_add_of_nonneg_right (by positivity)),
      (h5.trans (mul_le_mul_of_nonneg_left h4 L.coe_nonneg)).trans
        (le_add_of_nonneg_left (by positivity))⟩
  set A : ℝ := L * √(80 * D ^ 2)
  set E : ℝ := D * Real.exp μ
  refine .of_bound √(60 / c ^ 2 * (E * (E + A))) ?_
  filter_upwards [eventually_le_atBot (min T 0 - 3)] with t ht
  have ht' (r : ℝ) (hr : |r - t| ≤ 3) : r ≤ T ∧ r ≤ 0 := by
    have h2 := (abs_le.1 hr).2
    exact ⟨by linarith [min_le_left T 0], by linarith [min_le_right T 0]⟩
  have ht0 : Real.exp (μ * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hμ.le (ht' t (by simp)).2)
  have h2 (r : ℝ) (hr : |r - t| ≤ 3) : ‖v r‖ ≤ D ∧ ‖f r‖ ≤ D := by
    have h3 : D * Real.exp (μ * r) ≤ D := mul_le_of_le_one_right hD
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hμ.le (ht' r hr).2))
    exact ⟨(h1 (ht' r hr).1).1.trans h3, (h1 (ht' r hr).1).2.trans h3⟩
  have h3 (r : ℝ) (hr : |r| ≤ 1) : |t + r - t| ≤ 3 := by
    rw [add_sub_cancel_left]
    linarith
  have h4 (r : ℝ) (hr : |r| ≤ 1) : ‖v (t + r)‖ ≤ E * Real.exp (μ * t) ∧
      ‖f (t + r)‖ ≤ E * Real.exp (μ * t) := by
    have h5 : D * Real.exp (μ * (t + r)) ≤ E * Real.exp (μ * t) := by
      rw [mul_assoc D, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [(abs_le.1 hr).2])) hD
    have h6 := h1 (ht' _ (h3 r hr)).1
    exact ⟨h6.1.trans h5, h6.2.trans h5⟩
  have h5 (r : ℝ) (hr : |r| ≤ 1) : ‖f (t + r) - f (t + 0)‖ ≤ A * √|r| := by
    have h6 := norm_sub_sq_le_of_isSolution hs hf hv h2 (t := t + r) (by simpa using hr)
    rw [add_sub_cancel_left] at h6
    have h7 := Real.le_sqrt_of_sq_le h6
    rw [Real.sqrt_mul (by positivity)] at h7
    obtain ⟨h8, h9, -⟩ := hT _ (ht' _ (h3 r hr)).1
    obtain ⟨h10, h11, -⟩ := hT _ (ht' t (by simp)).1
    rw [add_zero, h8, h10, sub_sub_sub_cancel_left, norm_sub_rev, mul_assoc]
    refine (hL.norm_sub_le h9 h11).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rwa [add_sub_add_left_eq_sub]
  obtain ⟨w, hw, hw'⟩ := exists_lift_of_isSolution hR hc hρ (f := fun r => f (t + r))
    (v := fun r => v (t + r)) (fun k r => (hs k (t + r)).comp_const_add t r) (by fun_prop)
    (by positivity) h4 h5
  obtain rfl : w = v' t := hinj (by rw [hw, add_zero, hv'])
  have hE : 0 ≤ E := by positivity
  have h6 : E * Real.exp (μ * t) * (E * Real.exp (μ * t) + A) ≤ E * (E + A) * Real.exp (μ * t) := by
    rw [mul_right_comm E (E + A)]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_of_le_one_right hE ht0) A)
      (by positivity)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, div_mul_eq_mul_div μ, Real.exp_half,
    ← Real.sqrt_mul (by positivity), mul_assoc]
  exact Real.le_sqrt_of_sq_le (hw'.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))

namespace IsScaleField

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {ι : Type*} {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}
  {U : Set (Completion S)} {N : ℕ → Completion S → Completion S} (h : IsScaleField hT b lam U N)
  {m : ℕ} {V : ℝ → S}
include h

/-- The orders of a point of the open set. -/
theorem embed_mem_iff (n : ℕ) (v : S) : hT.embed (m + n) v ∈ U ↔ hT.embed m v ∈ U := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, ← hT.inclusion_embed (m + n), h.inclusion_mem_iff, add_assoc]

/-- **The equation of a smooth path** in every order. -/
theorem deriv_embed_sub (hV : ∀ n, Differentiable ℝ fun t => hT.embed n (V t)) {t : ℝ}
    (hU : hT.embed m (V t) ∈ U) (hs : ∀ k, HasDerivAt (fun t => ⟪b k, hT.embed m (V t)⟫)
      (⟪b k, -N 0 (hT.embed m (V t))⟫ - lam k * ⟪b k, hT.embed m (V t)⟫) t) (n : ℕ) :
    deriv (fun t => hT.embed (m + n) (V t)) t - hT.embed (m + n) (T (V t)) =
      -N n (hT.embed (m + n) (V t)) := by
  induction n with
  | zero =>
    refine eq_of_forall_inner_basis (b := b) fun k => ?_
    have h1 := ((hasDerivAt_const t (b k)).inner ℝ (hV m t).hasDerivAt).unique (hs k)
    rw [inner_zero_left, add_zero] at h1
    rw [inner_sub_right, inner_embed_apply h.exists_eigenvector, add_zero, h1]
    ring
  | succ n ih =>
    have h1 := (hT.inclusion.hasFDerivAt.comp_hasDerivAt t (hV (m + n + 1) t).hasDerivAt).deriv
    simp only [Function.comp_def, hT.inclusion_embed] at h1
    refine hT.injective_inclusion_pow 1 ?_
    rw [pow_one, map_sub, map_neg, ← add_assoc, ← h1, hT.inclusion_embed, ih, h.inclusion_apply n
      (x := hT.embed (m + n + 1) (V t)) ((h.embed_mem_iff (m := m) (n + 1) (V t)).2 hU),
      hT.inclusion_embed]

/-- **Exponential convergence in every order.** -/
theorem exists_norm_embed_sub_le (hV : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (V t))
    (hU : ∀ t ≤ 0, hT.embed m (V t) ∈ U)
    (hs : ∀ k, ∀ t ≤ 0, HasDerivAt (fun t => ⟪b k, hT.embed m (V t)⟫)
      (⟪b k, -N 0 (hT.embed m (V t))⟫ - lam k * ⟪b k, hT.embed m (V t)⟫) t) {z : S}
    (hzU : hT.embed m z ∈ U) (hz : IsDiagonal b lam (hT.embed m z) (-N 0 (hT.embed m z))) {μ : ℝ}
    (hμ : 0 < μ) (hVz : (fun t => hT.embed m (V t) - hT.embed m z) =O[atBot]
      fun t => Real.exp (μ * t)) (n : ℕ) :
    ∃ C, ∃ μ > 0, ∀ t ≤ 0, ‖hT.embed n (V t) - hT.embed n z‖ ≤ C * Real.exp (μ * t) := by
  obtain ⟨ρ, c, hc0, hR, hρ⟩ := exists_inner_inclusion_basis (hT := hT) h.exists_eigenvector
  have hVd (n : ℕ) : Differentiable ℝ fun t => hT.embed n (V t) := (hV n).differentiable (by simp)
  have hVc (n : ℕ) : Continuous fun t => hT.embed n (V t - z) := by
    simp only [map_sub]
    exact (hV n).continuous.sub continuous_const
  have h0 (n : ℕ) : hT.embed (m + n) (T z) = N n (hT.embed (m + n) z) := by
    have h1 := h.deriv_embed_sub (V := fun _ => z) (t := 0) (fun n => differentiable_const _) hzU
      (fun k => (hasDerivAt_const 0 _).congr_deriv (by rw [hz k, sub_self])) n
    rwa [deriv_const, zero_sub, neg_inj] at h1
  have key (n : ℕ) : ∃ μ > 0,
      (fun t => hT.embed (m + n) (V t - z)) =O[atBot] fun t => Real.exp (μ * t) := by
    induction n with
    | zero => exact ⟨μ, hμ, by simpa only [map_sub, add_zero] using hVz⟩
    | succ n ih =>
      obtain ⟨μ, hμ, ih⟩ := ih
      refine ⟨μ / 2, half_pos hμ, isBigO_lift_of_isBigO hR hc0 hρ (g := N n)
        (p := hT.embed (m + n) z) (v := fun t => hT.embed (m + n) (V t - z))
        (f := fun t => deriv (fun t => hT.embed (m + n) (V t)) t - hT.embed (m + n) (T (V t - z)))
        ?_ ?_ ?_ ?_ ?_ (fun t => hT.inclusion_embed _ _) hμ ih⟩
      · exact ((h.contDiffOn n).contDiffAt
          (h.isOpen.mem_nhds ((h.embed_mem_iff n z).2 hzU))).of_le (by simp)
      · simp only [← SolvableOperator.scaleMap_embed (hT.isScaleBounded_self (m + n))]
        exact ((hV _).continuous_deriv (by simp)).sub
          ((ContinuousLinearMap.continuous _).comp (hVc _))
      · exact hVc _
      · intro k t
        have h1 : HasDerivAt (fun t => hT.embed (m + n) (V t - z))
            (deriv (fun t => hT.embed (m + n) (V t)) t) t := by
          simpa only [map_sub] using ((hVd (m + n) t).hasDerivAt).sub_const _
        refine ((hasDerivAt_const t (b k)).inner ℝ h1).congr_deriv ?_
        beta_reduce
        rw [inner_zero_left, inner_sub_right, inner_embed_apply h.exists_eigenvector]
        ring
      · filter_upwards [eventually_le_atBot 0] with t ht
        have h1 := h.deriv_embed_sub hVd (hU t ht) (fun k => hs k t ht) n
        rw [map_sub, map_sub, h0, map_sub, add_sub_cancel, ← sub_add, h1]
        abel
  obtain ⟨μ, hμ, h1⟩ := key n
  have h2 : (fun t => hT.embed n (V t - z)) =O[atBot] fun t => Real.exp (μ * t) := by
    refine (((hT.inclusion ^ m).isBigO_comp _ atBot).trans h1).congr_left fun t => ?_
    rw [add_comm, hT.inclusion_pow_embed]
  obtain ⟨C, hC⟩ := exists_forall_norm_le ((hVc n).comp continuous_neg) (δ := μ) (by
    simpa [Function.comp_def] using h2.comp_tendsto tendsto_neg_atTop_atBot) le_rfl
  refine ⟨C, μ, hμ, fun t ht => ?_⟩
  simpa using hC (-t) (neg_nonneg.2 ht)

end IsScaleField

end SemilinearFlow

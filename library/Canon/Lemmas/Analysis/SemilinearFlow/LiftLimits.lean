/-
Limits of solutions on the line gain orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GainOfOrder
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits in higher orders

Let `v n` be solutions of equations `v' + D v + N n v = 0` which converge locally uniformly, and let
the maps `N n` be Lipschitz near the limit, uniformly in `n`.  Then the solutions converge in each
order which is not higher than the domain of `D`.

## Main result

* `SemilinearFlow.tendstoLocallyUniformly_lift`: the convergence in an order.
-/

open Filter Topology Set
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {R : H →L[ℝ] H} {ρ : ι → ℝ}
  (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
  (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|))

include hR hc hρ

/-- **Limits of solutions gain orders**, if the equations are Lipschitz near the limit. -/
theorem tendstoLocallyUniformly_lift {N : ℕ → H → H} {v : ℕ → ℝ → H} {v₀ f₀ : ℝ → H}
    (hv : ∀ n, Continuous (v n)) (hN : ∀ n, Continuous fun t => N n (v n t))
    (hs : ∀ n, IsSolution b lam (fun t => -N n (v n t)) (v n)) (hv₀ : Continuous v₀)
    (hf₀ : Continuous f₀) (hs₀ : IsSolution b lam (fun t => -f₀ t) v₀)
    (hL : ∀ t, ∃ L, ∃ r > 0, ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (v₀ t) r,
      ∀ y ∈ Metric.ball (v₀ t) r, ‖N n x - N n y‖ ≤ L * ‖x - y‖)
    (hl : ∀ t, Tendsto (fun n => N n (v₀ t)) atTop (𝓝 (f₀ t)))
    (h : TendstoLocallyUniformly v v₀ atTop) {w : ℕ → ℝ → H} {w₀ : ℝ → H}
    (hw : ∀ n t, R (w n t) = v n t) (hw₀ : ∀ t, R (w₀ t) = v₀ t) :
    TendstoLocallyUniformly w w₀ atTop := by
  have hinj : Function.Injective R := fun x y hxy => eq_of_forall_inner_basis (b := b) fun k => by
    have h1 : ρ k ≠ 0 := by
      rintro h0
      have := hρ k
      rw [h0, abs_zero, zero_mul] at this
      exact this.not_gt hc
    exact mul_left_cancel₀ h1 (by rw [← hR, ← hR, hxy])
  -- the right hand sides converge
  have hf : TendstoLocallyUniformly (fun n t => N n (v n t)) f₀ atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε t
    obtain ⟨L, r, hr, hLr⟩ := hL t
    let η := min (r / 2) (ε / (8 * (|L| + 1)))
    have hη : 0 < η := lt_min (half_pos hr) (by positivity)
    have h1 : |L| * (2 * η) ≤ ε / 4 := by
      have h2 : η * (8 * (|L| + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [abs_nonneg L]
    obtain ⟨U, hU, hUn⟩ := Metric.tendstoLocallyUniformly_iff.1 h η hη t
    refine ⟨_, inter_mem hU (((hv₀.tendsto t).eventually (Metric.ball_mem_nhds _ hη)).and
      ((hf₀.tendsto t).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))), ?_⟩
    filter_upwards [hUn, hLr, Metric.tendsto_nhds.1 (hl t) (ε / 4) (by positivity)] with
      n h3 h4 h5 s ⟨hs, hs1, hs2⟩
    have h6 : ‖v n s - v₀ t‖ < 2 * η := by
      have h7 := h3 s hs
      rw [dist_comm] at h7
      have h8 := dist_triangle (v n s) (v₀ s) (v₀ t)
      rw [← dist_eq_norm]
      linarith [Metric.mem_ball.1 hs1]
    have h7 := h4 (v n s) (by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [min_le_left (r / 2) (ε / (8 * (|L| + 1)))]) (v₀ t) (Metric.mem_ball_self hr)
    have h8 : L * ‖v n s - v₀ t‖ ≤ |L| * (2 * η) :=
      mul_le_mul (le_abs_self L) h6.le (norm_nonneg _) (abs_nonneg L)
    have h9 := dist_triangle4 (N n (v n s)) (N n (v₀ t)) (f₀ t) (f₀ s)
    rw [dist_eq_norm (N n (v n s)) (N n (v₀ t))] at h9
    rw [dist_comm]
    rw [dist_comm (f₀ t)] at h9
    linarith [Metric.mem_ball.1 hs2]
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε s₀
  have hK : IsCompact (Metric.closedBall s₀ 6) := isCompact_closedBall s₀ 6
  have hvK := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 h _ hK)
  have hfK := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hf _ hK)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hv₀.prodMk hf₀).continuousOn
  obtain ⟨L, r, hr, hLr⟩ := hL s₀
  obtain ⟨η, hη, hη1, hηr⟩ : ∃ η > 0, η ≤ 1 ∧
      ∀ t, |t - s₀| < 2 * η → dist (v₀ t) (v₀ s₀) < r / 2 := by
    obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1
      ((hv₀.tendsto s₀).eventually (Metric.ball_mem_nhds _ (half_pos hr)))
    exact ⟨min (η / 2) 1, by positivity, min_le_right _ _, fun t ht => h1
      (by rw [Real.dist_eq]; linarith [min_le_left (η / 2) 1])⟩
  -- the right hand sides are Hölder continuous
  let D := C + 1
  have hD : 0 ≤ D := by
    linarith [(norm_nonneg _).trans (hC s₀ (Metric.mem_closedBall_self (by norm_num)))]
  let A := |L| * √(80 * D ^ 2) + 2 * D / √η
  have hA0 : 0 ≤ A := by positivity
  have hA : ∀ᶠ n in atTop, ∀ t s, |t - s₀| < η → |s| ≤ 1 →
      ‖N n (v n (t + s)) - N n (v n t)‖ ≤ A * √|s| := by
    filter_upwards [hvK (min 1 (r / 2)) (by positivity), hfK 1 one_pos, hLr]
      with n h1 h2 h3 t s ht hs'
    have h4 (x : ℝ) (hx : |x - s₀| ≤ 6) : ‖v n x‖ ≤ D ∧ ‖-N n (v n x)‖ ≤ D := by
      have h5 := norm_prod_le_iff.1 (hC x hx)
      have h6 := (h1 x hx).trans_le (min_le_left _ _)
      have h7 := h2 x hx
      rw [dist_comm, dist_eq_norm] at h6 h7
      rw [norm_neg]
      constructor
      · linarith [norm_le_norm_sub_add (v n x) (v₀ x), h5.1]
      · linarith [norm_le_norm_sub_add (N n (v n x)) (f₀ x), h5.2]
    have ht' := abs_lt.1 ht
    have hs'' := abs_le.1 hs'
    have h0 : 0 ≤ √|s| := Real.sqrt_nonneg _
    obtain h5 | h5 := lt_or_ge |s| η
    · have h6 (x : ℝ) (hx : |x - s₀| < 2 * η) : v n x ∈ Metric.ball (v₀ s₀) r := by
        have h7 := (h1 x (by rw [Metric.mem_closedBall, Real.dist_eq]; linarith)).trans_le
          (min_le_right _ _)
        rw [dist_comm] at h7
        refine Metric.mem_ball.2 ?_
        linarith [dist_triangle (v n x) (v₀ x) (v₀ s₀), hηr x hx]
      have h7 := h3 _ (h6 (t + s) (by
        rw [abs_lt] at h5 ⊢
        constructor <;> linarith)) _ (h6 t (by linarith))
      have h8 := norm_sub_sq_le_of_isSolution (hs n) (hN n).neg (hv n) (s := t) (t := t + s)
        (fun x hx => h4 x (by
          rw [abs_le] at hx ⊢
          constructor <;> linarith)) (by rwa [add_sub_cancel_left])
      rw [add_sub_cancel_left] at h8
      have h9 := Real.le_sqrt_of_sq_le h8
      rw [Real.sqrt_mul (by positivity)] at h9
      calc _ ≤ |L| * ‖v n (t + s) - v n t‖ :=
            h7.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
        _ ≤ |L| * (√(80 * D ^ 2) * √|s|) := by gcongr
        _ ≤ A * √|s| := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h0
    · have h6 := (h4 (t + s) (abs_le.2 ⟨by linarith, by linarith⟩)).2
      have h7 := (h4 t (by linarith)).2
      rw [norm_neg] at h6 h7
      calc _ ≤ 2 * D := (norm_sub_le _ _).trans (by linarith)
        _ = 2 * D / √η * √η := by field_simp
        _ ≤ 2 * D / √η * √|s| := by gcongr
        _ ≤ A * √|s| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h0
  have hA' (t s : ℝ) (ht : |t - s₀| < η) (hs : |s| ≤ 1) : ‖f₀ (t + s) - f₀ t‖ ≤ A * √|s| := by
    have h1 (t : ℝ) : Tendsto (fun n => N n (v n t)) atTop (𝓝 (f₀ t)) :=
      (tendstoLocallyUniformlyOn_univ.2 hf).tendsto_at (mem_univ t)
    exact le_of_tendsto ((h1 (t + s)).sub (h1 t)).norm (hA.mono fun n h => h t s ht hs)
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, 60 / c ^ 2 * (δ * (δ + 2 * A)) < ε ^ 2 := by
    have h1 : Continuous fun δ : ℝ => 60 / c ^ 2 * (δ * (δ + 2 * A)) := by fun_prop
    have h2 : 60 / c ^ 2 * (0 * (0 + 2 * A)) < ε ^ 2 := by simpa using pow_pos hε 2
    obtain ⟨δ, h2, h3⟩ := ((((h1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
      h2).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨δ, h3, h2⟩
  refine ⟨Metric.ball s₀ η, Metric.ball_mem_nhds _ hη, ?_⟩
  filter_upwards [hvK δ hδ, hfK δ hδ, hA] with n h2 h3 h4 t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have h5 {f v : ℝ → H} (h : IsSolution b lam f v) :
      IsSolution b lam (fun r => f (t + r)) fun r => v (t + r) :=
    fun k r => (h k (t + r)).comp_const_add t r
  have h6 (s : ℝ) (hs : |s| ≤ 1) : t + s ∈ Metric.closedBall s₀ 6 := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    have h7 := abs_lt.1 ht
    rw [abs_le] at hs ⊢
    constructor <;> linarith
  obtain ⟨x, hx, hx'⟩ := exists_lift_of_isSolution hR hc hρ ((h5 (hs n)).sub (h5 hs₀))
    (((hN n).comp (continuous_const_add t)).neg.sub (hf₀.comp (continuous_const_add t)).neg)
    (ε := δ) (A := 2 * A) (by positivity) (fun s hs => by
      have h7 := h2 _ (h6 s hs)
      have h8 := h3 _ (h6 s hs)
      rw [dist_comm, dist_eq_norm] at h7
      rw [dist_eq_norm] at h8
      simp only [Pi.sub_apply, neg_sub_neg]
      exact ⟨h7.le, h8.le⟩) fun s hs => by
      have h7 := norm_sub_le (N n (v n (t + s)) - N n (v n t)) (f₀ (t + s) - f₀ t)
      simp only [Pi.sub_apply, add_zero]
      rw [← norm_neg, show -(-N n (v n (t + s)) - -f₀ (t + s) - (-N n (v n t) - -f₀ t)) =
        N n (v n (t + s)) - N n (v n t) - (f₀ (t + s) - f₀ t) by abel]
      linarith [h4 t s ht hs, hA' t s ht hs]
  obtain rfl : x = w n t - w₀ t := hinj (by simp [hx, hw, hw₀])
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hx'.trans_lt h1)

end SemilinearFlow

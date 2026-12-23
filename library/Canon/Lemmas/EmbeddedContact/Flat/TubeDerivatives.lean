/-
Derivatives of functions on narrow tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivatives of functions on narrow tubes

A smooth function on `ℝ × ℂ`, periodic in the first variable, that vanishes on the axis to the
order `m` is multiplied by a function of `z / δ`.  At the distance `δ` from the axis its derivatives
of order `n` are of size `δ ^ (m - n)`.

## Main results

* `EmbeddedContact.Flat.norm_fderiv_fderiv_comp_le`: the second derivative of a composition.
* `EmbeddedContact.Flat.exists_norm_iteratedFDeriv_smul_le`: the bounds on narrow tubes.
-/

open Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

section Composition

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The second derivative of a composition. -/
theorem norm_fderiv_fderiv_comp_le {f : Y → Z} {g : X → Y} {x : X} (hf : ContDiffAt ℝ 2 f (g x))
    (hg : ContDiffAt ℝ 2 g x) : ‖fderiv ℝ (fderiv ℝ fun y => f (g y)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (g x)‖ * ‖fderiv ℝ g x‖ ^ 2 +
        ‖fderiv ℝ f (g x)‖ * ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  have h1 : (fderiv ℝ fun y => f (g y)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by simp), hg.continuousAt.eventually (hf.eventually (by simp))]
      with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have h2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp) |>.hasFDerivAt
  have h3 := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp) |>.hasFDerivAt
  have h4 := (h2.comp x (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp h3
  rw [(h4.congr_of_eventuallyEq h1).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(fderiv ℝ f (g x)).comp (fderiv ℝ (fderiv ℝ g) x v) +
    (fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v)).comp (fderiv ℝ g x)‖ ≤ _
  calc _ ≤ ‖fderiv ℝ f (g x)‖ * (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖v‖) +
        ‖fderiv ℝ (fderiv ℝ f) (g x)‖ * (‖fderiv ℝ g x‖ * ‖v‖) * ‖fderiv ℝ g x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

end Composition

/-- The norm of the second derivative. -/
theorem norm_fderiv_fderiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of a periodic function are periodic. -/
theorem periodic_iteratedFDeriv {T : ℝ} {k : ℝ × ℂ → V} (hp : ∀ t z, k (t + T, z) = k (t, z))
    (n : ℕ) (t : ℝ) (z : ℂ) : iteratedFDeriv ℝ n k (t + T, z) = iteratedFDeriv ℝ n k (t, z) := by
  have h1 : (fun q => k (q + (T, 0))) = k := funext fun q => by
    rw [← hp q.1 q.2]
    exact congrArg k (Prod.ext rfl (add_zero _))
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := k) n (T, (0 : ℂ)) (t, z)
  rw [h1, Prod.mk_add_mk, add_zero] at h2
  exact h2.symm

/-- Functions that vanish on the axis together with their derivative. -/
theorem iteratedFDeriv_eq_zero_of_lt_two {k : ℝ × ℂ → V} (h0 : ∀ t, k (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ k (t, 0) = 0) : ∀ j < 2, ∀ t, iteratedFDeriv ℝ j k (t, 0) = 0 := by
  intro j hj t
  rw [← norm_eq_zero]
  interval_cases j
  · rw [norm_iteratedFDeriv_zero, h0, norm_zero]
  · rw [norm_iteratedFDeriv_one, h1, norm_zero]

/-- The derivatives of a periodic function that vanishes on the axis to the order `m`. -/
theorem exists_norm_iteratedFDeriv_le {T : ℝ} (hT : 0 < T) {k : ℝ × ℂ → V} (hk : ContDiff ℝ ∞ k)
    (hp : ∀ t z, k (t + T, z) = k (t, z)) {m : ℕ}
    (h0 : ∀ j < m, ∀ t, iteratedFDeriv ℝ j k (t, 0) = 0) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ t z, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ n k (t, z)‖ ≤ C * ‖z‖ ^ (m - n) := by
  have h1 (n : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ n k) :=
    hk.iteratedFDeriv_right (m := ∞) (i := n) (by exact_mod_cast le_top)
  obtain ⟨i, hi⟩ : ∃ i, i = m - n := ⟨_, rfl⟩
  induction i generalizing n with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_norm_le hT (h1 n).continuous (periodic_iteratedFDeriv hp n)
    exact ⟨C, hC, fun t z hz => by simpa [← hi] using h t z hz⟩
  | succ i ih =>
    obtain ⟨C, hC, h⟩ := ih (n + 1) (by omega)
    refine ⟨C, hC, fun t z hz => ?_⟩
    rw [← hi]
    refine norm_le_of_norm_fderiv_le (f := fun w => iteratedFDeriv ℝ n k (t, w))
      (((h1 n).comp (contDiff_prodMk_right t)).differentiable (by simp)) (h0 n (by omega) t) hC.le
      (fun w hw => ?_) hz
    have h2 : i = m - (n + 1) := by omega
    rw [h2]
    refine le_trans ?_ (h t w hw)
    have h3 : HasFDerivAt (fun w => iteratedFDeriv ℝ n k (t, w)) _ w :=
      (((h1 n).differentiable (by simp)) (t, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
    rw [h3.fderiv, ← norm_fderiv_iteratedFDeriv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))

/-- The derivatives of a function of `z / δ`. -/
theorem exists_norm_iteratedFDeriv_scaled_le {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (c : ℝ) (n : ℕ) :
    ∃ A, 0 < A ∧ ∀ i ≤ n, ∀ δ, 0 < δ → ∀ p : ℝ × ℂ, ‖p.2‖ ≤ c * δ →
      ‖iteratedFDeriv ℝ i (fun q : ℝ × ℂ => θ (δ⁻¹ • q.2)) p‖ * δ ^ i ≤ A := by
  have h1 (i : ℕ) : ∃ A, ∀ ζ ∈ Metric.closedBall (0 : ℂ) c, ‖iteratedFDeriv ℝ i θ ζ‖ ≤ A :=
    (isCompact_closedBall (0 : ℂ) c).exists_bound_of_continuousOn
      (hθ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  choose A hA using h1
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), |A i|, by positivity, fun i hi δ hδ p hp => ?_⟩
  let L : ℝ × ℂ →L[ℝ] ℂ := δ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ
  have hL : ‖L‖ ≤ δ⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ..)
  have h2 : iteratedFDeriv ℝ i (fun q : ℝ × ℂ => θ (δ⁻¹ • q.2)) p = _ :=
    L.iteratedFDeriv_comp_right hθ p (i := i) (by exact_mod_cast le_top)
  have h3 : L p ∈ Metric.closedBall (0 : ℂ) c := by
    rw [mem_closedBall_zero_iff]
    change ‖δ⁻¹ • p.2‖ ≤ c
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]
    linarith
  have h4 : ‖iteratedFDeriv ℝ i (fun q : ℝ × ℂ => θ (δ⁻¹ • q.2)) p‖ ≤ |A i| * δ⁻¹ ^ i := by
    rw [h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact (hA i _ h3).trans (le_abs_self _)
  calc _ ≤ |A i| * δ⁻¹ ^ i * δ ^ i := by gcongr
    _ = |A i| := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, mul_one]
    _ ≤ ∑ i ∈ Finset.range (n + 1), |A i| := Finset.single_le_sum (f := fun i => |A i|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    _ ≤ _ := by linarith

/-- The derivatives of a function that vanishes on the axis to the order `m`, cut off at the
distance `δ`. -/
theorem exists_norm_iteratedFDeriv_smul_le {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) {T : ℝ} (hT : 0 < T)
    {k : ℝ × ℂ → V} (hk : ContDiff ℝ ∞ k) (hp : ∀ t z, k (t + T, z) = k (t, z)) {m : ℕ}
    (h0 : ∀ j < m, ∀ t, iteratedFDeriv ℝ j k (t, 0) = 0) (c : ℝ) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ δ, 0 < δ → δ ≤ 1 → c * δ ≤ 1 → ∀ p : ℝ × ℂ, ‖p.2‖ ≤ c * δ →
      ‖iteratedFDeriv ℝ n (fun q : ℝ × ℂ => θ (δ⁻¹ • q.2) • k q) p‖ * δ ^ n ≤ C * δ ^ m := by
  obtain ⟨A, hA, h1⟩ := exists_norm_iteratedFDeriv_scaled_le hθ c n
  choose B hB h2 using exists_norm_iteratedFDeriv_le hT hk hp h0
  refine ⟨∑ i ∈ Finset.range (n + 1), n.choose i * A * (B (n - i) * (max c 1) ^ m),
    Finset.sum_pos (fun i hi => ?_) ⟨0, by simp⟩, fun δ hδ hδ1 hcδ p hp => ?_⟩
  · have := Nat.choose_pos (Finset.mem_range_succ_iff.1 hi)
    have := hB (n - i)
    positivity
  have hθ' : ContDiff ℝ ∞ fun q : ℝ × ℂ => θ (δ⁻¹ • q.2) := hθ.comp (by fun_prop)
  refine (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_smul_le hθ' hk p (n := n)
    (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Finset.mem_range_succ_iff.1 hi
  have h3 := h1 i hi' δ hδ p hp
  have h4 : ‖iteratedFDeriv ℝ (n - i) k p‖ * δ ^ (n - i) ≤ B (n - i) * (max c 1) ^ m * δ ^ m := by
    have hB' := hB (n - i)
    have hz : ‖p.2‖ ≤ max c 1 * δ := hp.trans (by gcongr; exact le_max_left _ _)
    calc _ ≤ B (n - i) * (max c 1 * δ) ^ (m - (n - i)) * δ ^ (n - i) := by
          gcongr
          exact (h2 (n - i) p.1 p.2 (hp.trans hcδ)).trans (by gcongr)
      _ = B (n - i) * max c 1 ^ (m - (n - i)) * δ ^ (m - (n - i) + (n - i)) := by
          rw [mul_pow, pow_add]
          ring
      _ ≤ B (n - i) * max c 1 ^ m * δ ^ m := by
          gcongr B (n - i) * ?_ * ?_
          · exact pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _)
          · exact pow_le_pow_of_le_one hδ.le hδ1 (by omega)
  calc _ = n.choose i * (‖iteratedFDeriv ℝ i (fun q : ℝ × ℂ => θ (δ⁻¹ • q.2)) p‖ * δ ^ i) *
        (‖iteratedFDeriv ℝ (n - i) k p‖ * δ ^ (n - i)) := by
        rw [← pow_mul_pow_sub δ hi']
        ring
    _ ≤ n.choose i * A * (B (n - i) * (max c 1) ^ m * δ ^ m) := by gcongr
    _ = _ := by ring

end EmbeddedContact.Flat

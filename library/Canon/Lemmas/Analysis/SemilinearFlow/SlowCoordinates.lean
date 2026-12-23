/-
Bounds for bounded solutions of a linear equation without slow coordinates.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Duhamel

/-!
# Solutions without slow coordinates

Let `v' + D v = f` for a diagonal operator `D`, and let the coordinates of the bounded solution `v`
with eigenvalues smaller than `μ` vanish.  Then `v` at a time is bounded by the right side near the
time, and the rest of the line counts as little as `exp (-μ T)`, where `T` is its distance.

With slow coordinates for the eigenvalue zero only, bounded solutions grow at most linearly.

## Main results

* `SemilinearFlow.norm_le_windows_add`, `SemilinearFlow.exists_norm_le_windows`
* `SemilinearFlow.exists_norm_le_add_mul`
-/

open Set MeasureTheory Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution cut cut_apply)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- The integral of a function over the line with the weight `exp (-μ |s - t|)`. -/
private theorem integral_exp_mul_le {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s)
    {μ M T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) (hM : ∀ s, ∫ τ in s..(s + 1), g τ ≤ M) (t : ℝ) (n : ℕ) :
    ∫ s in (t - (T + n))..(t + (T + n)), Real.exp (-μ * |s - t|) * g s ≤
      (∫ s in (t - T)..(t + T), g s) +
        2 * M * Real.exp (-μ * T) * ∑ j ∈ Finset.range n, Real.exp (-μ) ^ j := by
  have hi (a c : ℝ) : IntervalIntegrable (fun s => Real.exp (-μ * |s - t|) * g s) volume a c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hgi (a c : ℝ) : IntervalIntegrable g volume a c := hg.intervalIntegrable _ _
  have h1 {a c d : ℝ} (hac : a ≤ c) (h : ∀ s ∈ Icc a c, d ≤ |s - t|) :
      ∫ s in a..c, Real.exp (-μ * |s - t|) * g s ≤ Real.exp (-μ * d) * ∫ s in a..c, g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hac (hi _ _) ((hgi _ _).const_mul _) fun s hs => ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [h s hs])) (hg0 s)
  induction n with
  | zero => simpa using h1 (a := t - T) (c := t + T) (d := 0) (by linarith) fun s _ => abs_nonneg _
  | succ n ih =>
    have h2 : Real.exp (-μ * (T + n)) = Real.exp (-μ * T) * Real.exp (-μ) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have h3 := h1 (a := t - (T + n) - 1) (c := t - (T + n)) (d := T + n) (by linarith)
      fun s hs => le_abs.2 (.inr (by linarith [hs.2]))
    have h4 := h1 (a := t + (T + n)) (c := t + (T + n) + 1) (d := T + n) (by linarith)
      fun s hs => le_abs.2 (.inl (by linarith [hs.1]))
    have h5 := hM (t - (T + n) - 1)
    rw [sub_add_cancel] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg (-μ * (T + n)))
    have h7 := mul_le_mul_of_nonneg_left (hM (t + (T + n))) (Real.exp_nonneg (-μ * (T + n)))
    have h8 := intervalIntegral.integral_add_adjacent_intervals
      (hi (t - (T + n) - 1) (t - (T + n))) (hi _ (t + (T + n)))
    have h9 := intervalIntegral.integral_add_adjacent_intervals
      (hi (t - (T + n) - 1) (t + (T + n))) (hi _ (t + (T + n) + 1))
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc T, ← sub_sub, ← add_assoc t]
    rw [h2] at h3 h4 h6 h7
    linarith

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- A bounded solution is bounded by its slow coordinates and by the right side near the time. -/
theorem norm_le_windows_add {μ : ℝ} (hμ : 0 < μ) {f v : ℝ → H} (hf : Continuous f)
    (h : IsSolution b lam f v) {B : ℝ} (hB : ∀ t, ‖v t‖ ≤ B) {M T t D : ℝ} (hT : 0 ≤ T)
    (hM : ∀ s, ∫ τ in s..(s + 1), ‖f τ‖ ≤ M)
    (hD : ∀ F : Finset ι, (∀ k ∈ F, |lam k| < μ) → ‖cut b F (v t)‖ ≤ D) :
    ‖v t‖ ≤ 2 / (1 - Real.exp (-μ)) *
      (Real.exp (-μ * T) * M + ∫ s in (t - T)..(t + T), ‖f s‖) + D := by
  have hq : 0 < 1 - Real.exp (-μ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hμ))
  have hq1 : 1 ≤ 2 / (1 - Real.exp (-μ)) := by
    rw [le_div_iff₀ hq]
    linarith [Real.exp_pos (-μ)]
  have hM0 : 0 ≤ M :=
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _).trans (hM 0)
  have hI : 0 ≤ ∫ s in (t - T)..(t + T), ‖f s‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  have h1 (n : ℕ) : ‖v t‖ ≤ Real.exp (-μ * (T + n)) * (B + B) + (2 / (1 - Real.exp (-μ)) *
      (Real.exp (-μ * T) * M + ∫ s in (t - T)..(t + T), ‖f s‖) + D) := by
    have h2 := norm_le_window hf h (r := T + n) (by positivity) hD
    have h3 := integral_exp_mul_le hf.norm (fun s => norm_nonneg _) hμ hT hM t n
    have h4 : ∑ j ∈ Finset.range n, Real.exp (-μ) ^ j ≤ (1 - Real.exp (-μ))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀' hq, mul_neg_geom_sum]
      linarith [pow_nonneg (Real.exp_nonneg (-μ)) n]
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * M * Real.exp (-μ * T) by positivity)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (hB (t - (T + n))) (hB (t + (T + n))))
      (Real.exp_nonneg (-μ * (T + n)))
    have h7 := mul_le_mul_of_nonneg_right hq1 hI
    have h8 : 2 / (1 - Real.exp (-μ)) * (Real.exp (-μ * T) * M) =
        2 * M * Real.exp (-μ * T) * (1 - Real.exp (-μ))⁻¹ := by ring
    rw [mul_add (2 / _), h8]
    linarith
  have h2 : Tendsto (fun n : ℕ => Real.exp (-μ * (T + n))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hμ)
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
  have h3 := (h2.mul_const (B + B)).add_const (2 / (1 - Real.exp (-μ)) *
      (Real.exp (-μ * T) * M + ∫ s in (t - T)..(t + T), ‖f s‖) + D)
  rw [zero_mul, zero_add] at h3
  exact ge_of_tendsto' h3 h1

/-- **Bounded solutions without slow coordinates** are bounded by the right side near the time. -/
theorem exists_norm_le_windows {μ : ℝ} (hμ : 0 < μ) : ∃ C : ℝ, ∀ f v : ℝ → H,
    Continuous f → Continuous v → IsSolution b lam f v → (∃ B, ∀ t, ‖v t‖ ≤ B) →
      (∀ k, |lam k| < μ → ∀ t, ⟪b k, v t⟫ = 0) → ∀ M T t : ℝ, 0 ≤ T →
        (∀ s, ∫ τ in s..(s + 1), ‖f τ‖ ≤ M) →
          ‖v t‖ ≤ C * (Real.exp (-μ * T) * M + ∫ s in (t - T)..(t + T), ‖f s‖) := by
  refine ⟨2 / (1 - Real.exp (-μ)), fun f v hf hv h ⟨B, hB⟩ h0 M T t hT hM => ?_⟩
  refine (norm_le_windows_add hμ hf h hB (D := 0) hT hM fun F hF => ?_).trans_eq (add_zero _)
  rw [cut_apply, Finset.sum_eq_zero fun k hk => by rw [h0 k (hF k hk), zero_smul], norm_zero]

/-- **Bounded solutions grow slowly**, if the eigenvalues other than zero are not small. -/
theorem exists_norm_le_add_mul {μ : ℝ} (hμ : 0 < μ) (hlam : ∀ k, lam k = 0 ∨ μ ≤ |lam k|) :
    ∃ C : ℝ, ∀ f v : ℝ → H, Continuous f → IsSolution b lam f v → (∃ B, ∀ t, ‖v t‖ ≤ B) →
      ∀ M : ℝ, (∀ s, ∫ τ in s..(s + 1), ‖f τ‖ ≤ M) →
        ∀ s t, ‖v t‖ ≤ ‖v s‖ + C * M * (1 + |t - s|) := by
  refine ⟨2 / (1 - Real.exp (-μ)) + 1, fun f v hf h ⟨B, hB⟩ M hM s t => ?_⟩
  have hq : 0 < 1 - Real.exp (-μ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hμ))
  have hM0 : 0 ≤ M :=
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _).trans (hM 0)
  have hi (a c : ℝ) : IntervalIntegrable (fun s => ‖f s‖) volume a c :=
    hf.norm.intervalIntegrable _ _
  have h1 (s : ℝ) (n : ℕ) : ∫ τ in s..(s + n), ‖f τ‖ ≤ n * M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi s (s + n)) (hi _ _), Nat.cast_succ,
        add_one_mul, ← add_assoc]
      exact add_le_add ih (hM _)
  have h2 {s t : ℝ} (hst : s ≤ t) : ∫ τ in s..t, ‖f τ‖ ≤ M * (1 + (t - s)) := by
    have h3 := Nat.le_ceil (t - s)
    have h4 := Nat.ceil_lt_add_one (sub_nonneg.2 hst)
    refine (intervalIntegral.integral_mono_interval le_rfl hst (by linarith)
      (ae_of_all _ fun τ => norm_nonneg _) (hi s (s + ⌈t - s⌉₊))).trans ((h1 s _).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hM0
  have h3 (F : Finset ι) (hF : ∀ k ∈ F, |lam k| < μ) :
      ‖cut b F (v t)‖ ≤ ‖v s‖ + M * (1 + |t - s|) := by
    have h4 (k : ι) (hk : k ∈ F) : lam k = 0 := (hlam k).resolve_right (hF k hk).not_ge
    obtain hst | hst := le_total s t
    · have h5 := norm_cut_le_past hf h (μ := 0) (fun k hk => (h4 k hk).ge) hst
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h5
      rw [abs_of_nonneg (sub_nonneg.2 hst)]
      exact h5.trans (add_le_add_right (h2 hst) _)
    · have h5 := norm_cut_le_future hf h (μ := 0) (fun k hk => by rw [h4 k hk, neg_zero]) hst
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h5
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact h5.trans (add_le_add_right (h2 hst) _)
  have h4 := norm_le_windows_add hμ hf h hB le_rfl hM h3
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero, add_zero,
    intervalIntegral.integral_same] at h4
  have h5 : 0 ≤ 2 / (1 - Real.exp (-μ)) * M * |t - s| := by positivity
  linarith

end SemilinearFlow

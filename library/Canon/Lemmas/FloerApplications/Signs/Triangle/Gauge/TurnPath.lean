/-
Carrying an intertwiner along segments by turning in small steps.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeTrivialisation

/-!
# Turning along segments

A field of square roots of minus one and a field of invertible maps that carries `i` to it at the
first ends of a family of segments give such a field at the second ends, by turning in small
steps along the segments; where a segment is a point nothing changes.

## Main results

* `FarFloer.Signs.exists_turn_segment`: the field at the second ends.
-/

open scoped ContDiff
open Set FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A turn of a square root of minus one to itself does nothing. -/
theorem turn_self {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : A * A = -1) : turn A A = 1 := by
  simp only [turn, h]
  module

/-- **Turning along segments.** `j` is a smooth field of square roots of minus one on `S`, `Φ₀`
carries `i` to it at the ends `P q` of segments in `S` that are points or lie in the compact `K`.
Then a smooth field carries `i` to it at the ends `Q q`, equal to `Φ₀` where `P q = Q q`. -/
theorem exists_turn_segment {j : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {S K D : Set (ℝ × ℝ)}
    (hj : ContDiffOn ℝ ∞ j S) (hsq : ∀ p ∈ S, j p * j p = -1) (hK : IsCompact K) (hKS : K ⊆ S)
    {P Q : ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hseg : ∀ q ∈ D, (P q = Q q ∧ P q ∈ S) ∨
      ∀ l ∈ Icc (0 : ℝ) 1, P q + l • (Q q - P q) ∈ K)
    {Φ₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hΦ₀ : ContDiffOn ℝ ∞ Φ₀ D)
    (h₀ : ∀ q ∈ D, IsUnit (Φ₀ q) ∧ j (P q) * Φ₀ q = Φ₀ q * Gauge.mulI d) :
    ∃ Φ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ Φ D ∧
      ∀ q ∈ D, IsUnit (Φ q) ∧ j (Q q) * Φ q = Φ q * Gauge.mulI d ∧ (P q = Q q → Φ q = Φ₀ q) := by
  have hjK : ContinuousOn j K := hj.continuousOn.mono hKS
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hjK
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => p) continuousOn_id
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hjK) (1 / (|C| + 1)) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * |L| + 1) / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  set H : ℕ → ℝ × ℝ → ℝ × ℝ := fun k q => P q + (k / n : ℝ) • (Q q - P q) with hH
  have hHs : ∀ k, ContDiff ℝ ∞ (H k) := fun k => hP.add ((hQ.sub hP).const_smul (k / n : ℝ))
  have hH0 : ∀ q, H 0 q = P q := fun q => by simp [hH]
  have hHn : ∀ q, H n q = Q q := fun q => by simp [hH, div_self hn0.ne']
  have hHe : ∀ k q, P q = Q q → H k q = P q := fun k q h => by simp [hH, ← h]
  have hk1 : ∀ k, k ≤ n → (k / n : ℝ) ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hk)⟩
  have hHS : ∀ k, k ≤ n → ∀ q ∈ D, H k q ∈ S := fun k hk q hq => by
    rcases hseg q hq with ⟨h, hS⟩ | h
    · rw [hHe k q h]
      exact hS
    · exact hKS (h _ (hk1 k hk))
  have hstep : ∀ k, k + 1 ≤ n → ∀ q ∈ D,
      ‖j (H (k + 1) q) - j (H k q)‖ * ‖j (H k q)‖ < 2 := by
    intro k hk q hq
    rcases hseg q hq with ⟨h, -⟩ | h
    · simp [hHe _ q h]
    have h0 := h 0 (left_mem_Icc.2 zero_le_one)
    have h1 := h 1 (right_mem_Icc.2 zero_le_one)
    rw [zero_smul, add_zero] at h0
    rw [one_smul, add_sub_cancel] at h1
    have hd : dist (H (k + 1) q) (H k q) < δ := by
      have e : H (k + 1) q - H k q = (1 / n : ℝ) • (Q q - P q) := by
        simp only [hH]
        push_cast
        rw [add_div]
        module
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div,
        div_lt_iff₀ hn0]
      calc ‖Q q - P q‖ ≤ |L| + |L| := (norm_sub_le _ _).trans
            (add_le_add ((hL _ h1).trans (le_abs_self L)) ((hL _ h0).trans (le_abs_self L)))
        _ < δ * n := by
          rw [div_lt_iff₀ hδ] at hn
          linarith
    have h2 := hδ' _ (h _ (hk1 (k + 1) hk)) _ (h _ (hk1 k (by omega))) hd
    rw [dist_eq_norm] at h2
    calc _ ≤ 1 / (|C| + 1) * (|C| + 1) := by
          gcongr
          exact ((hC _ (h _ (hk1 k (by omega)))).trans (le_abs_self C)).trans (by linarith)
      _ < 2 := by rw [div_mul_cancel₀ _ (by positivity)]; norm_num
  set Φ : ℕ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun k q =>
    Nat.rec (Φ₀ q) (fun i A => turn (j (H (i + 1) q)) (j (H i q)) * A) k with hΦ
  have hmain : ∀ k, k ≤ n → ContDiffOn ℝ ∞ (Φ k) D ∧ ∀ q ∈ D, IsUnit (Φ k q) ∧
      j (H k q) * Φ k q = Φ k q * Gauge.mulI d ∧ (P q = Q q → Φ k q = Φ₀ q) := by
    intro k hk
    induction k with
    | zero => exact ⟨hΦ₀, fun q hq => ⟨(h₀ q hq).1, by rw [hH0]; exact (h₀ q hq).2, fun _ => rfl⟩⟩
    | succ k ih =>
      obtain ⟨hs, hp⟩ := ih (by omega)
      have hjs : ∀ i, i ≤ n → ContDiffOn ℝ ∞ (fun q => j (H i q)) D := fun i hi =>
        hj.comp (hHs i).contDiffOn (hHS i hi)
      refine ⟨((contDiffOn_const (c := (1 / 2 : ℝ))).smul
        (contDiffOn_const.sub ((hjs (k + 1) hk).clm_comp (hjs k (by omega))))).clm_comp hs,
        fun q hq => ?_⟩
      obtain ⟨hu, hi, he⟩ := hp q hq
      have hsk := hsq _ (hHS k (by omega) q hq)
      refine ⟨(isUnit_turn hsk (hstep k hk q hq)).mul hu, ?_, fun h => ?_⟩
      · show j (H (k + 1) q) * (turn _ _ * Φ k q) = turn _ _ * Φ k q * _
        rw [← mul_assoc, mul_turn (hsq _ (hHS (k + 1) hk q hq)) hsk, mul_assoc, hi, mul_assoc]
      · show turn _ _ * Φ k q = _
        rw [he h, hHe _ _ h, hHe _ _ h, turn_self (hHe k q h ▸ hsk), one_mul]
  obtain ⟨h1, h2⟩ := hmain n le_rfl
  exact ⟨Φ n, h1, fun q hq => by simpa only [hHn] using h2 q hq⟩

end FarFloer.Signs

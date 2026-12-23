/-
Exponential decay with terms which are small but need not converge.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.WindowBound

/-!
# Decay with small terms

Let `v` be a bounded solution of `v' + D v + B v = f`, where `D + B` is bounded below on the
imaginary axis.  If late `f` is small compared with `v`, then `v` decays exponentially.

## Main results

* `SemilinearFlow.exists_isBigO_of_norm_le`: the decay.
-/

open Asymptotics Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsClear)
open scoped RealInnerProductSpace

namespace SemilinearFlow

variable {ι H : Type*} [Countable ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {B : H →L[ℝ] H} {c : ℝ}

/-- **Bounded solutions decay exponentially**, if late the right side is small compared with
them. -/
theorem exists_isBigO_of_norm_le (h : IsClear b lam B c) (hc : 0 < c) :
    ∃ η > 0, ∃ δ > 0, ∀ {f v : ℝ → H}, Continuous f → Continuous v →
      IsSolution b lam (fun t => f t - B (v t)) v → (∀ᶠ t in atTop, ‖f t‖ ≤ η * ‖v t‖) →
        v =O[atTop] (fun _ => (1 : ℝ)) → v =O[atTop] fun t => Real.exp (-δ * t) := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_sq_le_window h hc
  set R := max 2 (8 * K)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR : 0 < R := two_pos.trans_le hR2
  have hRK : 8 * K ≤ R := le_max_right _ _
  refine ⟨1 / R, by positivity, Real.log 2 / R, by positivity, fun {f v} hf hv hs hfv hv1 => ?_⟩
  obtain ⟨M, hM0, hM⟩ := hv1.exists_nonneg
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hM.bound.and hfv)
  simp only [norm_one, mul_one] at hT
  -- every interval of length `R` halves the bound
  have h1 (n : ℕ) : ∀ t, T + n * R ≤ t → ‖v t‖ ≤ M / 2 ^ n := by
    induction n with
    | zero => exact fun t ht => by simpa using (hT t (by simpa using ht)).1
    | succ n ih =>
      intro t ht
      rw [Nat.cast_succ] at ht
      have h2 (s : ℝ) (hs : |s - t| ≤ R) : T + n * R ≤ s := by linarith [(abs_le.1 hs).1]
      have h3 := hKb hf hv hs hR2 (t₀ := t) (η := 1 / R * (M / 2 ^ n)) (V := M / 2 ^ n)
        (fun s hs => (hT s ((le_add_of_nonneg_right (by positivity)).trans (h2 s hs))).2.trans
          (mul_le_mul_of_nonneg_left (ih s (h2 s hs)) (by positivity)))
        fun s hs => ih s (h2 s hs)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h3.trans ?_)
      have h4 : K * (R * (1 / R * (M / 2 ^ n)) ^ 2 + (M / 2 ^ n) ^ 2 / R) =
          2 * K / R * (M / 2 ^ n) ^ 2 := by
        field_simp
        ring
      have h5 : 2 * K / R ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hR (by norm_num)]
        linarith
      have h6 : (M / 2 ^ (n + 1)) ^ 2 = 1 / 4 * (M / 2 ^ n) ^ 2 := by
        rw [pow_succ 2 n, ← div_div, div_pow _ 2]
        ring
      rw [h4, h6]
      exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
  refine .of_bound (M * 2 * Real.exp (Real.log 2 / R * T)) ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  set n := ⌊(t - T) / R⌋₊
  have h2 : (n : ℝ) ≤ (t - T) / R := Nat.floor_le (div_nonneg (sub_nonneg.2 ht) hR.le)
  have h3 : (t - T) / R ≤ n + 1 := (Nat.lt_floor_add_one _).le
  rw [le_div_iff₀ hR] at h2
  refine (h1 n t (by linarith)).trans ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ hM0).trans_eq' (div_eq_mul_inv _ _)
  have h4 : ((2 : ℝ) ^ n)⁻¹ = Real.exp (-(Real.log 2 * n)) := by
    rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
  have h5 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  rw [h4]
  nth_rewrite 2 [h5]
  rw [← Real.exp_add, Real.exp_le_exp]
  have h6 := mul_le_mul_of_nonneg_left h3 (Real.log_pos one_lt_two).le
  have h7 : Real.log 2 / R * T + -(Real.log 2 / R) * t = -(Real.log 2 * ((t - T) / R)) := by ring
  linarith

end SemilinearFlow

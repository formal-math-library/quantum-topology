/-
Frames of the range of a field of idempotents on the strip.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Frames along the strip

The tangent spaces along a map of the strip are, through finitely many charts, the ranges of a
smooth field of idempotent endomorphisms of a fixed space.  A frame of these ranges on a compact
part of the strip is obtained from a frame at the last time by composing the idempotents at
nearby times, without solving a differential equation.

## Main results

* `FloerAnalysis.GLUA.exists_frame`.
-/

open Set Metric
open scoped ContDiff
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis.GLUA

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The composite of the frame at the time `b` with the idempotents at the times between `p.2`
and `b` of step `(p.2 - b) / n`. -/
def frameProduct (N : ℝ × ℝ → V →L[ℝ] V) (L₀ : ℝ → V →L[ℝ] E) (b : ℝ) (n : ℕ) :
    ℕ → ℝ × ℝ → V →L[ℝ] E
  | 0, p => L₀ p.1
  | k + 1, p => (frameProduct N L₀ b n k p).comp (N (p.1, b + (p.2 - b) * (k / n)))

theorem contDiffOn_frameProduct {N : ℝ × ℝ → V →L[ℝ] V} {L₀ : ℝ → V →L[ℝ] E} (b : ℝ) (n : ℕ)
    (hN : ContDiffOn ℝ ∞ N strip) (hL : ContDiff ℝ ∞ L₀) :
    ∀ k, ContDiffOn ℝ ∞ (frameProduct N L₀ b n k) strip
  | 0 => (hL.comp contDiff_fst).contDiffOn
  | k + 1 => (contDiffOn_frameProduct b n hN hL k).clm_comp <|
      hN.comp (by fun_prop : ContDiff ℝ ∞
          fun p : ℝ × ℝ => (p.1, b + (p.2 - b) * (k / n : ℝ))).contDiffOn
        fun _ hp => ⟨hp.1, mem_univ _⟩

theorem uIcc_step_mem {b t : ℝ} {n k : ℕ} (hk : k ≤ n) :
    b + (t - b) * ((k : ℝ) / n) ∈ uIcc t b := by
  have h₁ : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)
  have h₂ : (0 : ℝ) ≤ k / n := by positivity
  rcases le_total t b with hle | hle
  · rw [uIcc_of_le hle]; constructor <;> nlinarith
  · rw [uIcc_of_ge hle]; constructor <;> nlinarith

theorem mapsTo_frameProduct {N : ℝ × ℝ → V →L[ℝ] V} {L₀ : ℝ → V →L[ℝ] E} {b : ℝ} {n : ℕ}
    {s t : ℝ} {W : Set V} {S : Set E} (hW : ∀ t' ∈ uIcc t b, MapsTo (N (s, t')) W W)
    (hS : MapsTo (L₀ s) W S) : ∀ k ≤ n + 1, MapsTo (frameProduct N L₀ b n k (s, t)) W S
  | 0, _ => hS
  | k + 1, hk => fun _ hv => mapsTo_frameProduct hW hS k (Nat.le_of_succ_le hk)
      (hW _ (uIcc_step_mem (Nat.le_of_succ_le_succ hk)) hv)

theorem frameProduct_apply_of_fixed {N : ℝ × ℝ → V →L[ℝ] V} {L₀ : ℝ → V →L[ℝ] E} {b : ℝ}
    {n : ℕ} {s t : ℝ} {v : V} (h : ∀ t' ∈ uIcc t b, N (s, t') v = v) :
    ∀ k ≤ n + 1, frameProduct N L₀ b n k (s, t) v = L₀ s v
  | 0, _ => rfl
  | k + 1, hk => by
    have hmem : b + (t - b) * ((k : ℝ) / n) ∈ uIcc t b :=
      uIcc_step_mem (Nat.le_of_succ_le_succ hk)
    show frameProduct N L₀ b n k (s, t) (N (s, _) v) = _
    rw [h _ hmem]
    exact frameProduct_apply_of_fixed h k (Nat.le_of_succ_le hk)

/-- **A frame along a part of the strip.**  A smooth field `N` of idempotents on the strip and a
smooth family `L₀` injective on their ranges at the time `b` give a smooth family injective on
the ranges at all times of `[a, b]`, which at `(s, t)` maps into `S` every set `W` that the
idempotents at `s` and the times between `t` and `b` preserve and `L₀` maps into `S`, and which
agrees with `L₀` on vectors fixed at all times up to `b`. -/
theorem exists_frame {N : ℝ × ℝ → V →L[ℝ] V} (hN : ContDiffOn ℝ ∞ N strip)
    (hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v) {a b : ℝ} {L₀ : ℝ → V →L[ℝ] E}
    (hL : ContDiff ℝ ∞ L₀)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, N (s, b) v = v → L₀ s v = 0 → v = 0) :
    ∃ Λ : ℝ × ℝ → V →L[ℝ] E, ContDiffOn ℝ ∞ Λ strip ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ∀ v, N (s, t) v = v → Λ (s, t) v = 0 → v = 0) ∧
      (∀ (s t : ℝ) (W : Set V) (S : Set E), (∀ t' ∈ uIcc t b, MapsTo (N (s, t')) W W) →
        MapsTo (L₀ s) W S → MapsTo (Λ (s, t)) W S) ∧
      ∀ (s t : ℝ) (v : V), (∀ t' ∈ uIcc t b, N (s, t') v = v) → Λ (s, t) v = L₀ s v := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous
      (hN.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))) 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (|b - a| / δ)
  have hn₀ : (0 : ℝ) < n := (div_nonneg (abs_nonneg _) hδ.le).trans_lt hn
  refine ⟨frameProduct N L₀ b n (n + 1), contDiffOn_frameProduct b n hN hL _,
    fun s hs t ht v hv h0 => ?_, fun s t W S hW hS => mapsTo_frameProduct hW hS _ le_rfl,
    fun s t v h => frameProduct_apply_of_fixed h _ le_rfl⟩
  set τ : ℕ → ℝ := fun k => b + (t - b) * (k / n) with hτ
  have hτmem : ∀ k ≤ n, τ k ∈ Icc a b := fun k hk => by
    have h₁ : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hn₀.le
    have h₂ : (0 : ℝ) ≤ k / n := by positivity
    constructor <;> simp only [hτ] <;> nlinarith [ht.1, ht.2]
  have hstep : ∀ k < n, ‖N (s, τ (k + 1)) - N (s, τ k)‖ < 1 := fun k hk => by
    rw [← dist_eq_norm]
    refine hclose _ ⟨hs, hτmem _ hk⟩ _ ⟨hs, hτmem _ hk.le⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      show τ (k + 1) - τ k = (t - b) / n by simp only [hτ]; push_cast; ring, abs_div,
      Nat.abs_cast, div_lt_iff₀ hn₀]
    rw [div_lt_iff₀ hδ] at hn
    have : |t - b| ≤ |b - a| := by
      rw [abs_sub_comm t b, abs_of_nonneg (sub_nonneg.2 ht.2),
        abs_of_nonneg (by linarith [ht.1, ht.2])]
      linarith [ht.1]
    linarith
  -- fixed vectors of the last idempotent used are seen
  have key : ∀ k ≤ n, ∀ w, N (s, τ k) w = w →
      frameProduct N L₀ b n (k + 1) (s, t) w = 0 → w = 0 := fun k => by
    induction k with
    | zero =>
      intro _ w hw h
      have hb : τ 0 = b := by simp [hτ]
      rw [hb] at hw
      refine hinj s hs w hw ?_
      simpa [frameProduct, hw] using h
    | succ k ih =>
      intro hk w hw h
      have h' : frameProduct N L₀ b n (k + 1) (s, t) (N (s, τ (k + 1)) w) = 0 := h
      rw [hw] at h'
      have h₁ := ih (Nat.le_of_succ_le hk) (N (s, τ k) w) (hid _ ⟨hs, mem_univ _⟩ w)
        (by
          have he : frameProduct N L₀ b n (k + 1) (s, t) w =
              frameProduct N L₀ b n k (s, t) (N (s, τ k) w) := rfl
          show frameProduct N L₀ b n k (s, t) (N (s, τ k) (N (s, τ k) w)) = 0
          rw [hid _ ⟨hs, mem_univ _⟩, ← he]
          exact h')
      have h₂ : ‖w‖ ≤ ‖N (s, τ (k + 1)) - N (s, τ k)‖ * ‖w‖ := by
        simpa [hw, h₁] using (N (s, τ (k + 1)) - N (s, τ k)).le_opNorm w
      by_contra hw0
      have := norm_pos_iff.2 hw0
      nlinarith [hstep k (Nat.lt_of_succ_le hk)]
  have hτn : τ n = t := by simp [hτ, div_self hn₀.ne']
  exact key n le_rfl v (by rw [hτn]; exact hv) h0

end FloerAnalysis.GLUA

/-
A smooth increasing function with given pieces.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Increasing functions with given pieces

## Main statements

* `Real.exists_increasing_pieces`: smooth increasing functions on intervals in order, with values in
  order, are pieces of one.
-/

open Set
open scoped ContDiff

namespace Real

/-- Smooth functions with positive derivatives on increasing intervals, with increasing values, are
pieces of one, together with one such function on either side. -/
theorem exists_increasing_pieces {m : ℕ} {A : Fin m → ℝ → ℝ} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hA' : ∀ i t, 0 < deriv (A i) t) {l r : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl' : ∀ t, 0 < deriv l t)
    (hr : ContDiff ℝ ∞ r) (hr' : ∀ t, 0 < deriv r t) {u v : Fin m → ℝ} {c d : ℝ} (hcd : c < d)
    (hlr : l c < r d) (huv : ∀ i, u i ≤ v i) (hu : ∀ i, c < u i ∧ l c < A i (u i))
    (hv : ∀ i, v i < d ∧ A i (v i) < r d)
    (h : ∀ i i', i < i' → v i < u i' ∧ A i (v i) < A i' (u i')) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ≤ c, g t = l t) ∧
      (∀ t, d ≤ t → g t = r t) ∧ ∀ i, ∀ t ∈ Icc (u i) (v i), g t = A i t := by
  suffices H : ∀ k ≤ m, ∃ (g : ℝ → ℝ) (b : ℝ), ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      (∀ t ≤ c, g t = l t) ∧ c ≤ b ∧ b < d ∧ g b < r d ∧
      (∀ i : Fin m, (i : ℕ) < k → v i ≤ b ∧ ∀ t ∈ Icc (u i) (v i), g t = A i t) ∧
      ∀ i : Fin m, k ≤ (i : ℕ) → b < u i ∧ g b < A i (u i) by
    obtain ⟨g, b, hg, hg', hgc, hcb, hbd, hgb, hin, -⟩ := H m le_rfl
    obtain ⟨f, hf, hf', hfl, hfr⟩ :=
      RibbonGraphB.exists_smooth_increasing_glue hg hr hg' hr' hbd hgb
    exact ⟨f, hf, hf', fun t ht => (hfl t (ht.trans hcb)).trans (hgc t ht), hfr, fun i t ht =>
      (hfl t (ht.2.trans (hin i i.2).1)).trans ((hin i i.2).2 t ht)⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨l, c, hl, hl', fun _ _ => rfl, le_rfl, hcd, hlr,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => hu i⟩
  | succ k ih =>
    obtain ⟨g, b, hg, hg', hgc, hcb, hbd, hgb, hin, hout⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin m := ⟨k, hk⟩
    obtain ⟨f, hf, hf', hfl, hfr⟩ := RibbonGraphB.exists_smooth_increasing_glue hg (hA i₀) hg'
      (hA' i₀) (hout i₀ le_rfl).1 (hout i₀ le_rfl).2
    have hv₀ : f (v i₀) = A i₀ (v i₀) := hfr _ (huv i₀)
    refine ⟨f, v i₀, hf, hf', fun t ht => (hfl t (ht.trans hcb)).trans (hgc t ht),
      (hcb.trans (hout i₀ le_rfl).1.le).trans (huv i₀), (hv i₀).1, hv₀ ▸ (hv i₀).2,
      fun i hi => ?_, fun i hi => hv₀ ▸ h i₀ i hi⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h' | h'
    · exact ⟨((h i i₀ h').1.le).trans (huv i₀), fun t ht =>
        (hfl t (ht.2.trans (hin i h').1)).trans ((hin i h').2 t ht)⟩
    · obtain rfl : i = i₀ := Fin.ext h'
      exact ⟨le_rfl, fun t ht => hfr t ht.1⟩

end Real

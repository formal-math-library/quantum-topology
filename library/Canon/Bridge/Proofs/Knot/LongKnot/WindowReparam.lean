/-
Changes of parameter of the circle prescribed on a window.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Other.Proofs.Knot.Link.Basic

/-!
# Changes of parameter prescribed on a window

An increasing map of the line that stretches a window by less than a period extends from it to a
change of parameter of the circle.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.CircleReparam

/-- An increasing map of the line agrees on `[a, b]` with a change of parameter of the circle if it
carries that interval, shorter than a period, to one shorter than a period. -/
theorem exists_eq_on {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) {a b : ℝ}
    (hab : a ≤ b) (hlen : b < a + 1) (hlen' : φ b < φ a + 1) :
    ∃ g : CircleReparam, ∀ t ∈ Icc a b, g.toFun t = φ t := by
  obtain ⟨ψ, hψ, hψd, h₀, h₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between hlen
    (ψ₀ := φ) (ψ₁ := fun t => φ (t - 1) + 1) (Eventually.of_forall fun t => hφ.contDiffAt)
    (Eventually.of_forall fun t =>
      ((hφ.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt)
    (by simpa using hlen') (hd b) (by
      rw [deriv_add_const, deriv_comp_sub_const (f := φ)]; exact hd _)
  set Φ : ℝ → ℝ := fun t => if t ≤ b then φ t else ψ t with hΦ
  have hΦb : Φ =ᶠ[𝓝 b] φ := h₀.mono fun t e => by
    simp only [hΦ]; split_ifs <;> [rfl; exact e]
  have hΦloc : ∀ t, Φ =ᶠ[𝓝 t] φ ∨ Φ =ᶠ[𝓝 t] ψ := fun t => by
    rcases lt_trichotomy t b with h | rfl | h
    · exact Or.inl ((eventually_lt_nhds h).mono fun y hy => if_pos hy.le)
    · exact Or.inl hΦb
    · exact Or.inr ((eventually_gt_nhds h).mono fun y hy => if_neg hy.not_ge)
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun t => (hΦloc t).elim
    (fun e => hφ.contDiffAt.congr_of_eventuallyEq e) fun e =>
      hψ.contDiffAt.congr_of_eventuallyEq e
  have hΦd : ∀ t, 0 < deriv Φ t := fun t => (hΦloc t).elim
    (fun e => e.deriv_eq ▸ hd t) fun e => e.deriv_eq ▸ hψd t
  have hshift : ∀ᶠ t in 𝓝 a, Φ (t + 1) = Φ t + 1 := by
    have e1 : ∀ᶠ t in 𝓝 a, ψ (t + 1) = φ t + 1 :=
      ((continuous_add_const (1 : ℝ)).tendsto a).eventually h₁ |>.mono fun t e => by simpa using e
    have e2 : ∀ᶠ t in 𝓝 a, b < t + 1 :=
      ((continuous_add_const (1 : ℝ)).tendsto a).eventually (eventually_gt_nhds hlen)
    have e3 : ∀ᶠ t in 𝓝 a, Φ t = φ t := by
      rcases eq_or_lt_of_le hab with rfl | h
      · exact hΦb
      · exact (eventually_lt_nhds h).mono fun t ht => if_pos ht.le
    filter_upwards [e1, e2, e3] with t h1 h2 h3
    rw [h3, ← h1]
    exact if_neg h2.not_ge
  set g : ℝ → ℝ := fun t => Φ (t - ⌊t - a⌋) + ⌊t - a⌋ with hg
  have hgloc : ∀ t, g =ᶠ[𝓝 t] fun y => Φ (y - ⌊t - a⌋) + ⌊t - a⌋ := fun t => by
    set n : ℤ := ⌊t - a⌋
    rcases eq_or_lt_of_le (Int.floor_le (t - a)) with h | h
    · have ht : t = a + n := by linarith
      have hs : ∀ᶠ y in 𝓝 t, Φ (y - n + 1) = Φ (y - n) + 1 := by
        have := ((continuous_sub_right (n : ℝ)).tendsto t)
        rw [show t - (n : ℝ) = a by linarith] at this
        exact this.eventually hshift
      filter_upwards [hs, Ioo_mem_nhds (show t - 1 / 2 < t by linarith)
        (show t < t + 1 / 2 by linarith)] with y hy hy'
      rcases le_or_gt t y with hty | hty
      · have : ⌊y - a⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hy'.2]⟩
        simp [hg, this]
      · have : ⌊y - a⌋ = n - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hy'.1], by push_cast; linarith⟩
        simp only [hg, this]
        push_cast
        rw [show y - ((n : ℝ) - 1) = y - n + 1 by ring, hy]
        ring
    · filter_upwards [Ioo_mem_nhds (show a + n < t by linarith)
        (show t < a + n + 1 by linarith [Int.lt_floor_add_one (t - a)])] with y hy
      have : ⌊y - a⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simp [hg, this]
  refine ⟨⟨g, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t ht => ?_⟩
  · exact ((hΦs.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).contDiffAt.congr_of_eventuallyEq (hgloc t)
  · rw [(hgloc t).deriv_eq, deriv_add_const, deriv_comp_sub_const (f := Φ)]
    exact hΦd _
  · simp only [hg, show t + 1 - a = t - a + 1 by ring, Int.floor_add_one]
    push_cast
    ring_nf
  · have : ⌊t - a⌋ = 0 := Int.floor_eq_iff.2
      ⟨by simpa using ht.1, by push_cast; linarith [ht.2]⟩
    simp [hg, this, hΦ, ht.2]

end Canon.CircleReparam

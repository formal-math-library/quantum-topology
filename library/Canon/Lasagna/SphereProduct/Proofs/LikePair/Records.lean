/-
Records of a pair of like parallels with two crossings, merged, and of the edge of the thin disc.
-/
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Curves

/-!
# Records of a pair of parallels

In a narrow model tube of a winding link in general position the three families of curves beside
one core, together with curves in the other solid tori, are mirror images of drawn records, if the
places `b` and `b - 2 d` are free of the windows of the crossings.  The width of the tube does not
depend on the size of the saddle.

## Main definitions

* `StatementNotions.LikePair.IsFree`: the numbers `b`, `d` and `A` suit the windows.

## Main results

* `StatementNotions.LikePair.exists_isFree`: there are such numbers.
* `StatementNotions.LikePair.IsFree.exists_crossed`, `StatementNotions.LikePair.IsFree.exists_merged`,
  `StatementNotions.LikePair.IsFree.exists_thin`: the records.
-/

open Real Lasagna Lasagna.CableBraid
open scoped ContDiff

noncomputable section

namespace StatementNotions.LikePair

variable {m : ℕ} {W : Winding m} {j : Fin m} {η σ γ ε s b d A θ : ℝ}

/-- The places of the two crossings are free of windows of width `η`, and the angles are small. -/
structure IsFree (W : Winding m) (j : Fin m) (η b d A : ℝ) : Prop where
  /-- The place of the saddle is free. -/
  le_abs : ∀ i s₀ t₀, W.Meets j i s₀ t₀ → 2 * η ≤ |b - s₀|
  /-- The crossings are different. -/
  pos : 0 < d
  /-- They are close to each other on the circle. -/
  two_mul_le_pi : 2 * d ≤ π
  /-- They are close to each other with respect to the windows. -/
  two_mul_le : 2 * d ≤ η
  /-- The angle is not zero. -/
  ne_zero : A ≠ 0
  /-- The angle is small. -/
  abs_lt : |A| < π / 4

/-- There are places free of windows. -/
theorem exists_isFree (hW : W.IsWindows η σ γ) (j : Fin m) :
    ∃ b d, ∀ A ≠ 0, |A| < π / 4 → IsFree W j η b d A := by
  obtain ⟨b, hb⟩ := hW.exists_free j
  have hη := hW.width_pos
  exact ⟨b, min (η / 2) 1, fun A h0 h => ⟨hb, by positivity,
    by linarith [min_le_right (η / 2) 1, pi_gt_three],
    by linarith [min_le_left (η / 2) 1], h0, h⟩⟩

namespace IsFree

variable (h : IsFree W j η b d A)

include h

/-- The place of the saddle is free, up to full turns. -/
theorem le_abs_add {i : Fin m} {s₀ t₀ : ℝ} (hm : W.Meets j i s₀ t₀) (k : ℤ) :
    2 * η ≤ |s₀ - b - k * (2 * π)| := by
  have := h.le_abs i _ _ (hm.add_turns (-k) 0)
  rw [abs_sub_comm] at this
  convert this using 2
  push_cast
  ring

/-- The zeros of the first function are free. -/
theorem le_of_tilt {i : Fin m} {s₀ t₀ : ℝ} (hm : W.Meets j i s₀ t₀) (ht : tilt b d θ = 0) :
    η ≤ |θ - s₀| := by
  have h0 := h.pos
  have h1 := h.two_mul_le
  rcases tilt_eq_zero_iff.1 ht with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have := h.le_abs_add hm k
    rw [abs_sub_comm, show s₀ - (b + k * (2 * π)) = s₀ - b - k * (2 * π) by ring]
    linarith
  · have := h.le_abs_add hm k
    have h2 := abs_add_le (s₀ - (b - 2 * d + k * (2 * π))) (-(2 * d))
    rw [abs_neg, abs_of_pos (by linarith : 0 < 2 * d),
      show s₀ - (b - 2 * d + k * (2 * π)) + -(2 * d) = s₀ - b - k * (2 * π) by ring] at h2
    rw [abs_sub_comm]
    linarith

/-- In the windows there is no saddle. -/
theorem bump_eq_zero (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0)
    {i : Fin m} {s₀ t₀ : ℝ} (hm : W.Meets j i s₀ t₀) (ht : |θ - s₀| < η) : bump s b θ = 0 :=
  hb θ fun k => by
    have h0 := h.two_mul_le
    have h1 := h.le_abs_add hm k
    have h2 := abs_sub (θ - b - k * (2 * π)) (θ - s₀)
    rw [show θ - b - k * (2 * π) - (θ - s₀) = s₀ - b - k * (2 * π) by ring] at h2
    linarith

theorem isTame_crossed : (crossed j b d A).IsTame W η 1 where
  deriv_ne_zero e _ _ _ _ t _ := by
    rw [show deriv ((crossed j b d A).param e) t = 1 from deriv_id t]
    exact one_ne_zero
  abs_deriv_le e _ _ _ _ t _ := by
    rw [(hasDerivAt_across_crossed j b d A e t).deriv,
      show deriv ((crossed j b d A).param e) t = 1 from deriv_id t, abs_one, mul_one, abs_neg,
      abs_mul, abs_mul, abs_mul, abs_neg, abs_div]
    have h0 : |side e| = 1 := by cases e <;> simp [side]
    have h1 := abs_cos_le_one (A * tilt b d t)
    have h2 := abs_sin_le_one (t - b + d)
    have h3 : |A| ≤ 1 := by linarith [h.abs_lt, pi_lt_four]
    rw [h0]
    calc 1 / |(12 : ℝ)| * (|cos (A * tilt b d t)| * (|A| * |sin (t - b + d)|))
        ≤ 1 / |(12 : ℝ)| * (1 * (1 * 1)) := by gcongr
      _ ≤ 1 := by norm_num
  free e e' s t hp he hne i s₀ t₀ hm :=
    h.le_of_tilt hm (tilt_eq_zero_of_crossed h.ne_zero h.abs_lt hp he hne).2.1

theorem isTame_merged (hs : 0 < s) (hs1 : s < 1)
    (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0) {ρ : ℝ → ℂ}
    {hρ : ContDiff ℝ ∞ ρ} {hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ}
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) : (merged j ρ hρ hper).IsTame W η 1 where
  deriv_ne_zero _ _ _ _ _ t _ := by
    rw [deriv_param_merged]
    exact two_ne_zero
  abs_deriv_le _ i s₀ t₀ hm t ht := by
    change |2 * t - s₀| < η at ht
    have h0 := h.bump_eq_zero hb hm ht
    have h1 := congrArg norm (mul_deriv_root hs hs1 hρ hsq h0)
    have h2 : ‖ρ (2 * t)‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, cover, h0, Complex.ofReal_zero, zero_sub, norm_neg,
        Complex.norm_exp_ofReal_mul_I]
    have h3 : ‖ρ (2 * t)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    rw [norm_mul, norm_mul, norm_mul, h3, one_mul, Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_mul] at h1
    have h4 : ‖deriv ρ (2 * t)‖ ≤ 1 := by
      rw [h1]
      exact mul_le_one₀ (by rw [norm_eq_abs]; linarith [h.abs_lt, pi_lt_four]) (norm_nonneg _)
        (abs_sin_le_one _)
    rw [(hasDerivAt_across_merged t).deriv, deriv_param_merged, abs_div, abs_two, one_mul]
    have h5 := (Complex.abs_re_le_norm (deriv ρ (2 * t))).trans h4
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  free _ _ s' t hp he hne i s₀ t₀ hm := by
    obtain ⟨k, hk⟩ := eq_of_root_re_eq_zero hs hs1 h.ne_zero h.abs_lt hsq
      (re_eq_zero_of_merged hp he hne).1
    exact h.le_of_tilt hm (tilt_eq_zero_iff.2 (.inr ⟨k, hk⟩))

theorem isTame_thin {hs : 0 < s} {hs1 : s < 1}
    (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0) :
    (thin j b d A hs hs1).IsTame W η 1 where
  deriv_ne_zero _ i s₀ t₀ hm t ht := by
    obtain ⟨h1, -⟩ := deriv_reach_eq_zero hs hs1 (h.bump_eq_zero hb hm ht)
    have h2 : sin t ≠ 0 := (reach_eq_zero_iff hs hs1).not.1 fun h2 => by norm_num [h2] at h1
    have h3 : √(s ^ 2 + sin t ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    show deriv (bend s b) t ≠ 0
    rw [(hasDerivAt_bend hs b t).deriv]
    positivity
  abs_deriv_le _ i s₀ t₀ hm t ht := by
    obtain ⟨h1, h2⟩ := deriv_reach_eq_zero hs hs1 (h.bump_eq_zero hb hm ht)
    have h3 : |reach s t| = 1 := by rwa [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    show _ ≤ 1 * |deriv (bend s b) t|
    rw [(hasDerivAt_across_thin t).deriv, h2, zero_div, zero_mul, zero_add, abs_neg, abs_mul,
      abs_mul, abs_mul, abs_mul, abs_neg, abs_div, h3]
    have h4 := abs_cos_le_one (A * tilt b d (bend s b t))
    have h5 := abs_sin_le_one (bend s b t - b + d)
    have h6 : |A| ≤ 1 := by linarith [h.abs_lt, pi_lt_four]
    calc 1 / |(12 : ℝ)| * (|cos (A * tilt b d (bend s b t))| *
          (|A| * |sin (bend s b t - b + d)|) * |deriv (bend s b) t|)
        ≤ 1 / |(12 : ℝ)| * (1 * (1 * 1) * |deriv (bend s b) t|) := by gcongr
      _ ≤ 1 * |deriv (bend s b) t| := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        linarith [abs_nonneg (deriv (bend s b) t)]
  free _ _ s' t hp he hne i s₀ t₀ hm :=
    h.le_of_tilt hm (tilt_eq_zero_of_thin h.ne_zero h.abs_lt hp he hne).2.2.2.2

theorem lt_pi : d < π := by linarith [h.two_mul_le_pi, pi_pos]

/-- At the second crossing there is no saddle. -/
theorem bump_sub_eq_zero
    (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0) :
    bump s b (b - 2 * d) = 0 :=
  hb _ fun k => by
    have h0 := h.pos
    have h1 := h.two_mul_le_pi
    rw [le_abs']
    rcases lt_or_ge k 0 with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      exact .inr (by nlinarith [pi_pos])
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      exact .inl (by nlinarith [pi_pos])

variable {ι : Type} [Fintype ι] {R : Strings m ι} (hW : W.IsWindows η σ γ)
  (hN : Strings.IsNarrow W ε σ γ 1) (hR : R.IsApart) (hR' : R.IsTame W η 1)
  (hj : ∀ a, R.comp a ≠ j)

include hW hN hR hR' hj

/-- **The record of the crossed parallels**, with curves in the other solid tori. -/
theorem exists_crossed : ∃ (X : DrawnRecord) (e : Fin X.frame.n ≃ ι ⊕ Bool),
    ∀ i t, X.link.mirror i t = (R.sum (crossed j b d A)).curve W ε (e i) t :=
  hN.exists_record (hR'.sum (fun a _ => hj a) h.isTame_crossed)
    (hR.sum (fun a _ => hj a) (isApart_crossed j h.pos h.lt_pi h.ne_zero h.abs_lt)) hW

/-- **The record of the merged curve**, with curves in the other solid tori. -/
theorem exists_merged (hs : 0 < s) (hs1 : s < 1)
    (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0) {ρ : ℝ → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ)
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) :
    ∃ (Y : DrawnRecord) (e : Fin Y.frame.n ≃ ι ⊕ Unit),
      ∀ i t, Y.link.mirror i t = (R.sum (merged j ρ hρ hper)).curve W ε (e i) t :=
  hN.exists_record (hR'.sum (fun a _ => hj a) (h.isTame_merged hs hs1 hb hsq))
    (hR.sum (fun a _ => hj a) (isApart_merged hs hs1 h.pos h.lt_pi h.ne_zero h.abs_lt
      (h.bump_sub_eq_zero hb) hsq)) hW

/-- **The record of the edge of the thin disc**, with curves in the other solid tori. -/
theorem exists_thin (hs : 0 < s) (hs1 : s < 1)
    (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0) :
    ∃ (Z : DrawnRecord) (e : Fin Z.frame.n ≃ ι ⊕ Unit),
      ∀ i t, Z.link.mirror i t = (R.sum (thin j b d A hs hs1)).curve W ε (e i) t :=
  hN.exists_record (hR'.sum (fun a _ => hj a) (h.isTame_thin hb))
    (hR.sum (fun a _ => hj a) (isApart_thin h.pos h.lt_pi h.ne_zero h.abs_lt
      (h.bump_sub_eq_zero hb))) hW

end IsFree

end StatementNotions.LikePair

end

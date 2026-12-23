import Canon.Lemmas.ContinuousLog.Basic

/-!
# A square whose two edges pass on different sides of the origin covers the origin

Let `f` be a continuous complex function on the square `[0, 1] × [0, 1]` which is constant on
each of the two sides `t = 0` and `t = 1`, its values there having imaginary parts of opposite
signs.  If the top edge `t ↦ f (t, 1)` avoids the closed positive real half-line and the bottom
edge `t ↦ f (t, 0)` avoids the closed negative real half-line, then `f` vanishes somewhere on
the square: the two edges are paths between the same two points which pass the origin on
different sides, so they are not homotopic relative to their end points in the complement of
the origin.

## Main statement

* `ContinuousLog.exists_eq_zero_of_square`: the statement above.
-/

open Set Complex

namespace ContinuousLog

/-- A continuous logarithm is constant along a segment on which the function is constant. -/
private theorem log_eq_of_const {Θ : ℝ × ℝ → ℂ} {f : ℝ × ℝ → ℂ} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hΘ : ContinuousOn Θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f p = Complex.exp (Θ p))
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, f (t₀, u) = f (t₀, 1)) : Θ (t₀, 0) = Θ (t₀, 1) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hφ : ContinuousOn (fun u : ℝ => Θ (t₀, u)) (Icc (0 : ℝ) 1) :=
    hΘ.comp (by fun_prop) fun u hu => ⟨ht₀, hu⟩
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc hφ
    (continuousOn_const (c := Θ (t₀, 1))) (fun u hu => by
      rw [← hf _ ⟨ht₀, hu⟩, ← hf _ ⟨ht₀, h1⟩, hc u hu]) h1
  have hn1 := hn 1 h1
  have hn0 : (n : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    have := hn1
    simpa using this.symm
  rw [hn 0 h0, hn0, add_zero]

/-- The case of `exists_eq_zero_of_square` in which the imaginary part is negative on the side
`t = 0` and positive on the side `t = 1`. -/
private theorem exists_eq_zero_of_square_aux {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hleft : ∀ u ∈ Icc (0 : ℝ) 1, f (0, u) = f (0, 1))
    (hright : ∀ u ∈ Icc (0 : ℝ) 1, f (1, u) = f (1, 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, -f (t, 1) ∈ slitPlane)
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, f (t, 0) ∈ slitPlane)
    (ha : (f (0, 1)).im < 0) (hb : 0 < (f (1, 1)).im) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f p = 0 := by
  by_contra hex
  have hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f p ≠ 0 := fun p hp h0 => hex ⟨p, hp, h0⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨Θ, hΘ, hfΘ⟩ := hasLogOn_of_isCompact_convex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) hf hne
  -- the logarithm along the top edge
  have hφt : ContinuousOn (fun t : ℝ => Θ (t, 1)) (Icc (0 : ℝ) 1) :=
    hΘ.comp (by fun_prop) fun t ht => ⟨ht, h1⟩
  have hft : ContinuousOn (fun t : ℝ => f (t, 1)) (Icc (0 : ℝ) 1) :=
    hf.comp (by fun_prop) fun t ht => ⟨ht, h1⟩
  have hψt : ContinuousOn (fun t : ℝ => Complex.log (-f (t, 1)) + Real.pi * Complex.I)
      (Icc (0 : ℝ) 1) :=
    (ContinuousOn.clog hft.neg htop).add continuousOn_const
  obtain ⟨n₂, hn₂⟩ := exists_int_of_exp_eq isPreconnected_Icc hφt hψt (fun t ht => by
    rw [← hfΘ _ ⟨ht, h1⟩, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 (hne _ ⟨ht, h1⟩)),
      Complex.exp_pi_mul_I]
    ring) h0
  -- the logarithm along the bottom edge
  have hφb : ContinuousOn (fun t : ℝ => Θ (t, 0)) (Icc (0 : ℝ) 1) :=
    hΘ.comp (by fun_prop) fun t ht => ⟨ht, h0⟩
  have hfb : ContinuousOn (fun t : ℝ => f (t, 0)) (Icc (0 : ℝ) 1) :=
    hf.comp (by fun_prop) fun t ht => ⟨ht, h0⟩
  have hψb : ContinuousOn (fun t : ℝ => Complex.log (f (t, 0))) (Icc (0 : ℝ) 1) :=
    ContinuousOn.clog hfb hbot
  obtain ⟨n₁, hn₁⟩ := exists_int_of_exp_eq isPreconnected_Icc hφb hψb (fun t ht => by
    rw [← hfΘ _ ⟨ht, h0⟩, Complex.exp_log (hne _ ⟨ht, h0⟩)]) h0
  -- the two sides
  have hl := log_eq_of_const h0 hΘ hfΘ hleft
  have hr := log_eq_of_const h1 hΘ hfΘ hright
  rw [hn₁ 0 h0, hn₂ 0 h0, hleft 0 h0] at hl
  rw [hn₁ 1 h1, hn₂ 1 h1, hright 0 h0] at hr
  have hl' := congrArg Complex.im hl
  have hr' := congrArg Complex.im hr
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero] at hl' hr'
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg ha] at hl'
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hb] at hr'
  have hpi := Real.pi_pos
  have e1 : ((n₁ : ℝ) - n₂ - 1) * (2 * Real.pi) = 0 := by linarith
  have e2 : ((n₁ : ℝ) - n₂) * (2 * Real.pi) = 0 := by linarith
  have e3 : (n₁ : ℝ) - n₂ - 1 = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · linarith
  have e4 : (n₁ : ℝ) - n₂ = 0 := by
    rcases mul_eq_zero.1 e2 with h | h
    · exact h
    · linarith
  linarith

/-- **A square around the origin.**  Let `f` be a continuous complex function on the square
`[0, 1] × [0, 1]` which is constant on the side `t = 0` and on the side `t = 1`, the two
constants having imaginary parts of opposite signs.  If the top edge `t ↦ f (t, 1)` avoids the
closed positive real half-line and the bottom edge `t ↦ f (t, 0)` avoids the closed negative
real half-line, then `f` vanishes at some point of the square. -/
theorem exists_eq_zero_of_square {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hleft : ∀ u ∈ Icc (0 : ℝ) 1, f (0, u) = f (0, 1))
    (hright : ∀ u ∈ Icc (0 : ℝ) 1, f (1, u) = f (1, 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, -f (t, 1) ∈ slitPlane)
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, f (t, 0) ∈ slitPlane)
    (him : (f (0, 1)).im * (f (1, 1)).im < 0) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f p = 0 := by
  rcases mul_neg_iff.1 him with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · -- reflect the square in the line `t = 1 / 2`
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨p, hp, hp0⟩ := exists_eq_zero_of_square_aux (f := fun p => f (1 - p.1, p.2))
      (hf.comp (by fun_prop) fun p hp => ⟨hmem _ hp.1, hp.2⟩)
      (fun u hu => by simpa using hright u hu) (fun u hu => by simpa using hleft u hu)
      (fun t ht => htop _ (hmem t ht)) (fun t ht => hbot _ (hmem t ht))
      (by simpa using ha) (by simpa using hb)
    exact ⟨(1 - p.1, p.2), ⟨hmem _ hp.1, hp.2⟩, hp0⟩
  · exact exists_eq_zero_of_square_aux hf hleft hright htop hbot ha hb

end ContinuousLog

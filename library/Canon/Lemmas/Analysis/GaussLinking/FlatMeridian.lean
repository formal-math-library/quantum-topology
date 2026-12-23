/-
The Gauss linking integral of a closed curve with the boundary of a flat disc that the curve
crosses once.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking

/-!
# A flat meridian disc links its curve once

Let `K` be a closed curve of period `T` in `ℝ × ℝ × ℝ`, twice continuously differentiable, and
let the flat disc `{K s₀ + x u + y v : x² + y² ≤ 1}` meet the curve only in its centre `K s₀`,
transversally.  Then the Gauss linking integral of `K` with the boundary circle of the disc is
`4π` times the sign of `det (u, v, K' s₀)`
(`GaussLinking.gaussLinking_flat_meridian`): the boundary of the disc, oriented by `(u, v)`,
links the curve `+1` times exactly when `u`, `v` and the velocity of the curve form a
right-handed basis.
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

/-- **A flat meridian disc links its curve once.**  Let `K` be a twice continuously
differentiable curve of period `T` in `ℝ × ℝ × ℝ` and suppose that the flat disc
`{K s₀ + x u + y v : x² + y² ≤ 1}` meets the curve only in its centre `K s₀`, where the
determinant `D` of `u`, `v` and the velocity of `K` is not zero.  Then the Gauss linking integral
of `K` with the boundary `t ↦ K s₀ + cos (2πt/T) u + sin (2πt/T) v` of the disc is `4π` times
the sign of `D`.

A circle of radius `1/4` in the disc is pushed across the centre: it meets the curve once, where
the linking integral jumps by `4π` (`GaussLinking.gaussLinking_jump`); before, it is concentric
with the boundary of the disc, and after, it shrinks to a point away from the curve. -/
theorem gaussLinking_flat_meridian {K : ℝ → ℝ × ℝ × ℝ} {T s₀ : ℝ} (hT : 0 < T)
    (hK : ContDiff ℝ 2 K) (hper : Function.Periodic K T) {u v : ℝ × ℝ × ℝ}
    (honly : ∀ (s x y : ℝ), x ^ 2 + y ^ 2 ≤ 1 → K s = K s₀ + x • u + y • v →
      x = 0 ∧ y = 0 ∧ ∃ m : ℤ, s = s₀ + m * T)
    (hD : det3 u v (deriv K s₀) ≠ 0) :
    gaussLinking T K (fun t => K s₀ + Real.cos (2 * Real.pi * t / T) • u +
        Real.sin (2 * Real.pi * t / T) • v) =
      4 * Real.pi * Real.sign (det3 u v (deriv K s₀)) := by
  have hT0 : T ≠ 0 := hT.ne'
  have hpi := Real.pi_pos
  -- periodicity of the angle
  have hang : ∀ t : ℝ, 2 * Real.pi * (t + T) / T = 2 * Real.pi * t / T + 2 * Real.pi := by
    intro t
    field_simp
  have hcosP : ∀ t : ℝ, Real.cos (2 * Real.pi * (t + T) / T) = Real.cos (2 * Real.pi * t / T) :=
    fun t => by rw [hang, Real.cos_add_two_pi]
  have hsinP : ∀ t : ℝ, Real.sin (2 * Real.pi * (t + T) / T) = Real.sin (2 * Real.pi * t / T) :=
    fun t => by rw [hang, Real.sin_add_two_pi]
  have hhalf : 2 * Real.pi * (T / 2) / T = Real.pi := by field_simp
  -- the two families
  set c₁ : ℝ → ℝ → ℝ × ℝ × ℝ := fun _ s => K s with hc₁
  set c₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun w t =>
    K s₀ + ((w + 1) / 4 + 1 / 4 * Real.cos (2 * Real.pi * t / T)) • u +
      (1 / 4 * Real.sin (2 * Real.pi * t / T)) • v with hc₂
  have h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2) := hK.comp contDiff_snd
  have h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2) := by
    simp only [hc₂]
    fun_prop
  have hp₁ : ∀ w s, c₁ w (s + T) = c₁ w s := fun w s => hper s
  have hp₂ : ∀ w t, c₂ w (t + T) = c₂ w t := fun w t => by
    simp only [hc₂, hcosP, hsinP]
  have h0 : c₁ 0 s₀ = c₂ 0 (T / 2) := by
    simp only [hc₁, hc₂, hhalf, Real.cos_pi, Real.sin_pi]
    norm_num
  have hsq : ∀ a b : ℝ, |a| ≤ 3 / 4 → |b| ≤ 1 / 4 → a ^ 2 + b ^ 2 ≤ 1 := by
    intro a b ha hb
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    nlinarith
  have hbd : ∀ θ : ℝ, -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 ∧ -1 ≤ Real.sin θ ∧ Real.sin θ ≤ 1 :=
    fun θ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ, Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
  have honly' : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ s t, c₁ w s = c₂ w t →
      w = 0 ∧ (∃ m : ℤ, s = s₀ + m * T) ∧ (∃ n : ℤ, t = T / 2 + n * T) := by
    intro w hw s t h
    obtain ⟨hc', hc, hs', hs⟩ := hbd (2 * Real.pi * t / T)
    obtain ⟨hx, hy, hm⟩ := honly s _ _ (hsq _ _
      (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)) h
    have hsin0 : Real.sin (2 * Real.pi * t / T) = 0 := by linarith
    have hcos2 : Real.cos (2 * Real.pi * t / T) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t / T)
      rw [hsin0] at this
      linarith
    have hcos : Real.cos (2 * Real.pi * t / T) = -1 := by
      have h2 : (Real.cos (2 * Real.pi * t / T) - 1) * (Real.cos (2 * Real.pi * t / T) + 1) = 0 := by
        linear_combination hcos2
      rcases mul_eq_zero.1 h2 with h1 | h1
      · exfalso
        have h3 : Real.cos (2 * Real.pi * t / T) = 1 := by linarith
        rw [h3] at hx
        linarith [hw.1]
      · linarith
    refine ⟨by rw [hcos] at hx; linarith, hm, ?_⟩
    have h1 : Real.cos (2 * Real.pi * t / T - Real.pi) = 1 := by
      rw [Real.cos_sub_pi, hcos, neg_neg]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
    refine ⟨n, ?_⟩
    field_simp at hn ⊢
    linarith
  -- the velocities at the double point
  have hcosD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t / T))
      (-Real.sin (2 * Real.pi * t / T) * (2 * Real.pi / T)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const T).cos
    simpa using h
  have hsinD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t / T))
      (Real.cos (2 * Real.pi * t / T) * (2 * Real.pi / T)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const T).sin
    simpa using h
  have dA : deriv (c₁ 0) s₀ = deriv K s₀ := rfl
  have dB : deriv (c₂ 0) (T / 2) = -(Real.pi / (2 * T)) • v := by
    have h : HasDerivAt (c₂ 0) ((1 / 4 * (-Real.sin (2 * Real.pi * (T / 2) / T) *
        (2 * Real.pi / T))) • u + (1 / 4 * (Real.cos (2 * Real.pi * (T / 2) / T) *
          (2 * Real.pi / T))) • v) (T / 2) :=
      (((((hcosD (T / 2)).const_mul (1 / 4)).const_add ((0 + 1) / 4)).smul_const u).const_add
        (K s₀)).add (((hsinD (T / 2)).const_mul (1 / 4)).smul_const v)
    rw [h.deriv, hhalf, Real.sin_pi, Real.cos_pi]
    simp only [neg_zero, zero_mul, mul_zero, zero_smul, zero_add]
    congr 1
    field_simp
    ring
  have dw₂ : deriv (fun w => c₂ w (T / 2)) 0 = (1 / 4 : ℝ) • u := by
    have h : HasDerivAt (fun w => c₂ w (T / 2)) ((1 / 4 : ℝ) • u) 0 := by
      have h1 : HasDerivAt (fun w : ℝ => (w + 1) / 4 + 1 / 4 * Real.cos (2 * Real.pi * (T / 2) / T))
          (1 / 4) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 4).add_const
          (1 / 4 * Real.cos (2 * Real.pi * (T / 2) / T))
        simpa using this
      have h2 := ((h1.smul_const u).const_add (K s₀)).add_const
        ((1 / 4 * Real.sin (2 * Real.pi * (T / 2) / T)) • v)
      exact h2
    exact h.deriv
  have dw₁ : deriv (fun w => c₁ w s₀) 0 = 0 := by simp [hc₁]
  have hdet : det3 (deriv (c₁ 0) s₀) (deriv (c₂ 0) (T / 2))
      (deriv (fun w => c₁ w s₀) 0 - deriv (fun w => c₂ w (T / 2)) 0) =
      -(Real.pi / (8 * T) * det3 u v (deriv K s₀)) := by
    rw [dA, dB, dw₁, dw₂]
    simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  have hpos : 0 < Real.pi / (8 * T) := by positivity
  have hsign : Real.sign (-(Real.pi / (8 * T) * det3 u v (deriv K s₀))) =
      -Real.sign (det3 u v (deriv K s₀)) := by
    rw [Real.sign_neg]
    congr 1
    rcases lt_trichotomy (det3 u v (deriv K s₀)) 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hpos h)]
    · exact absurd h hD
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hpos h)]
  have hjump := gaussLinking_jump (c₁ := c₁) (c₂ := c₂) (T := T) (a := -1) (b := 1)
    (s₀ := s₀) (t₀ := T / 2) hT (by norm_num) one_pos h₁ h₂ hp₁ hp₂ h0 honly'
    (by rw [hdet]; exact neg_ne_zero.2 (mul_ne_zero hpos.ne' hD))
  rw [hdet, hsign] at hjump
  -- the circle at `w = 1` contracts in the complement
  have hone : gaussLinking T (c₁ 1) (c₂ 1) = 0 := by
    set d₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun r t =>
      K s₀ + (1 / 2 + r / 4 * Real.cos (2 * Real.pi * t / T)) • u +
        (r / 4 * Real.sin (2 * Real.pi * t / T)) • v with hd₂
    have hd : ContDiff ℝ 2 (fun p : ℝ × ℝ => d₂ p.1 p.2) := by
      simp only [hd₂]
      fun_prop
    have hpd : ∀ r t, d₂ r (t + T) = d₂ r t := fun r t => by
      simp only [hd₂, hcosP, hsinP]
    have hne : ∀ r ∈ Set.uIcc (1 : ℝ) 0, ∀ s t, c₁ r s ≠ d₂ r t := by
      intro r hr s t h
      rw [Set.uIcc_of_ge zero_le_one] at hr
      obtain ⟨hc', hc, hs', hs⟩ := hbd (2 * Real.pi * t / T)
      obtain ⟨hx, -, -⟩ := honly s _ _ (hsq _ _
        (abs_le.2 ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩)
        (abs_le.2 ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩)) h
      nlinarith [hr.1, hr.2]
    have e := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := c₁) (c₂ := d₂) h₁ hd hp₁ hpd hne
    have e1 : d₂ 1 = c₂ 1 := by
      funext t
      simp only [hd₂, hc₂]
      norm_num
    have e0 : gaussLinking T (c₁ 0) (d₂ 0) = 0 := by
      have h : d₂ 0 = fun _ => K s₀ + (1 / 2 : ℝ) • u := by
        funext t
        simp [hd₂]
      rw [h]
      exact gaussLinking_const_right T _ _
    rw [← e1, e, e0]
  -- the circle at `w = -1` is concentric with the boundary of the disc
  have hexp : gaussLinking T (c₁ (-1)) (c₂ (-1)) =
      gaussLinking T K (fun t => K s₀ + Real.cos (2 * Real.pi * t / T) • u +
        Real.sin (2 * Real.pi * t / T) • v) := by
    set e₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun r t =>
      K s₀ + (r * Real.cos (2 * Real.pi * t / T)) • u +
        (r * Real.sin (2 * Real.pi * t / T)) • v with he₂
    have hd : ContDiff ℝ 2 (fun p : ℝ × ℝ => e₂ p.1 p.2) := by
      simp only [he₂]
      fun_prop
    have hpd : ∀ r t, e₂ r (t + T) = e₂ r t := fun r t => by
      simp only [he₂, hcosP, hsinP]
    have hne : ∀ r ∈ Set.uIcc (1 / 4 : ℝ) 1, ∀ s t, c₁ r s ≠ e₂ r t := by
      intro r hr s t h
      rw [Set.uIcc_of_le (by norm_num)] at hr
      have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * t / T)
      have hle : (r * Real.cos (2 * Real.pi * t / T)) ^ 2 +
          (r * Real.sin (2 * Real.pi * t / T)) ^ 2 ≤ 1 := by
        have : (r * Real.cos (2 * Real.pi * t / T)) ^ 2 +
            (r * Real.sin (2 * Real.pi * t / T)) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * hcs
        rw [this]
        nlinarith [hr.1, hr.2]
      obtain ⟨hx, hy, -⟩ := honly s _ _ hle h
      have : r ^ 2 = 0 := by
        linear_combination (r * Real.cos (2 * Real.pi * t / T)) * hx +
          (r * Real.sin (2 * Real.pi * t / T)) * hy - r ^ 2 * hcs
      nlinarith [hr.1]
    have e := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := c₁) (c₂ := e₂) h₁ hd hp₁ hpd hne
    have e1 : e₂ (1 / 4) = c₂ (-1) := by
      funext t
      simp only [he₂, hc₂]
      norm_num
    have e0 : e₂ 1 = fun t => K s₀ + Real.cos (2 * Real.pi * t / T) • u +
        Real.sin (2 * Real.pi * t / T) • v := by
      funext t
      simp only [he₂, one_mul]
    rw [← e1, e, e0]
  rw [hone, hexp] at hjump
  linarith

end GaussLinking

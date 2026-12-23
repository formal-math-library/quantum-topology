/-
Signature defects are read at roots of unity.
-/
import Canon.Lemmas.CassonGordon.Twisted.Specialisation
import Canon.Lemmas.Knot.AveragedSignature

/-!
# Signature defects are read at roots of unity

The roots of unity are dense on both sides of every unit complex number, so two averaged defects
agree once they agree at all roots of unity other than `±1` and the zeros of a nonzero Laurent
polynomial.

## Main results

* `Knot.CassonGordon.eq_of_isDefect`.
-/

open scoped LaurentPolynomial Topology
open Filter Set

noncomputable section

namespace Knot.CassonGordon

open IsCassonGordonSignature

/-- Every interval holds the argument of a root of unity. -/
theorem exists_pow_exp_eq_one {u v : ℝ} (h : u < v) :
    ∃ x ∈ Ioo u v, ∃ L : ℕ, 0 < L ∧ Circle.exp x ^ L = 1 := by
  obtain ⟨q, hq⟩ := exists_rat_btwn
    (div_lt_div_of_pos_right h Real.two_pi_pos : u / (2 * Real.pi) < v / (2 * Real.pi))
  rw [div_lt_iff₀ Real.two_pi_pos, lt_div_iff₀ Real.two_pi_pos] at hq
  refine ⟨(q : ℝ) * (2 * Real.pi), hq, q.den, q.den_pos, ?_⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul, ← mul_assoc, mul_comm (q.den : ℝ) (q : ℝ),
    show (q : ℝ) * (q.den : ℝ) = ((q.num : ℤ) : ℝ) by exact_mod_cast Rat.mul_den_eq_num q]
  exact Circle.exp_int_mul_two_pi q.num

/-- The Laurent polynomial `t ^ 2 - 1` is not zero. -/
theorem T_two_sub_one_ne_zero : (LaurentPolynomial.T 2 - 1 : ℂ[T;T⁻¹]) ≠ 0 := fun h => by
  have := congrArg (evalUnit (Units.mk0 (2 : ℂ) two_ne_zero)) h
  simp only [evalUnit, map_sub, map_one, map_zero, LaurentPolynomial.eval₂_T] at this
  norm_num at this

/-- **Averaged defects which agree at roots of unity are equal.** -/
theorem eq_of_isDefect {k k' : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    {A' : Matrix (Fin k') (Fin k') ℂ[T;T⁻¹]} {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {sW sW' : ℤ}
    {s : ℂ[T;T⁻¹]} (hs : s ≠ 0)
    (h : ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 → ζ ^ 2 ≠ 1 →
      evalUnit (Circle.toUnits ζ) s ≠ 0 →
        (r' : ℤ) * (hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) - sW) =
          r * (hermitianSignature (A'.map (evalUnit (Circle.toUnits ζ))) - sW'))
    {ζ₀ : Circle} {σ σ' : ℚ} (hσ : IsDefect A ζ₀ r sW σ) (hσ' : IsDefect A' ζ₀ r' sW' σ') :
    σ = σ' := by
  obtain ⟨_, ⟨θ, s₁, s₂, hθ, h₁, h₂, rfl⟩, rfl⟩ := hσ
  obtain ⟨_, ⟨θ', t₁, t₂, hθ', h₁', h₂', rfl⟩, rfl⟩ := hσ'
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hθ'.trans hθ.symm)
  have hper : ∀ x, Circle.exp (x + j * (2 * Real.pi)) = Circle.exp x := fun x =>
    Circle.exp_eq_exp.2 ⟨j, rfl⟩
  rw [hj, ← map_add_right_nhdsGT, eventually_map] at h₁'
  rw [hj, ← map_add_right_nhdsLT, eventually_map] at h₂'
  simp only [hper] at h₁' h₂'
  have hne := eventually_eval_exp_ne_zero (mul_ne_zero hs T_two_sub_one_ne_zero) θ
  have key : ∀ {x : ℝ} {L : ℕ}, 0 < L → Circle.exp x ^ L = 1 →
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x))
        (s * (LaurentPolynomial.T 2 - 1)) ≠ 0 →
      (r' : ℤ) * (hermitianSignature (A.map (evalUnit (Circle.toUnits (Circle.exp x)))) - sW) =
        r * (hermitianSignature (A'.map (evalUnit (Circle.toUnits (Circle.exp x)))) - sW') := by
    intro x L hL hx h0
    rw [map_mul, mul_ne_zero_iff, map_sub, map_one, LaurentPolynomial.eval₂_T, sub_ne_zero] at h0
    refine h L _ hL hx (fun h2 => h0.2 ?_) h0.1
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← map_pow, h2, map_one,
      Units.val_one]
  have e₁ : (r' : ℤ) * (s₁ - sW) = r * (t₁ - sW') := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h₁.and (h₁'.and (nhdsWithin_mono θ (fun x (hx : θ < x) => hx.ne') hne)))
    obtain ⟨x, hx, L, hL, hxL⟩ := exists_pow_exp_eq_one (show θ < u from hu)
    obtain ⟨ha, hb, hc⟩ := hsub hx
    have := key hL hxL hc
    rwa [ha, hb] at this
  have e₂ : (r' : ℤ) * (s₂ - sW) = r * (t₂ - sW') := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (h₂.and (h₂'.and (nhdsWithin_mono θ (fun x (hx : x < θ) => hx.ne) hne)))
    obtain ⟨x, hx, L, hL, hxL⟩ := exists_pow_exp_eq_one (show u < θ from hu)
    obtain ⟨ha, hb, hc⟩ := hsub hx
    have := key hL hxL hc
    rwa [ha, hb] at this
  have q₁ : (r' : ℚ) * (s₁ - sW) = r * (t₁ - sW') := by exact_mod_cast e₁
  have q₂ : (r' : ℚ) * (s₂ - sW) = r * (t₂ - sW') := by exact_mod_cast e₂
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 hr.ne') (Nat.cast_ne_zero.2 hr'.ne')]
  linear_combination (q₁ + q₂) / 2

end Knot.CassonGordon

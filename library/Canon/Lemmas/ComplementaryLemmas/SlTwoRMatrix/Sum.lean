import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.QBinomial

/-!
# A sum over the weights of a module of quantum `sl₂`

For both values `e = 1` and `e = -1` the alternating sum over `t` of the products of the
`q`-binomial `[n, t]` with the falling `q`-factorial `{m}_t`, weighted by powers of `v`, is a power
of `v`. These are the two sums that occur when the right strand of a positive or negative crossing
of `sl₂` is closed.

## Main results

* `ComplementaryLemmas.sum_qBinom_mul_qFalling`: the value of the sum.
-/

noncomputable section

namespace ComplementaryLemmas

open QuantumSlTwo QBinomial

/-- The two forms of the `q`-Pascal rule, for `e = 1` and `e = -1`. -/
theorem qBinom_succ_of_sign {e : ℤ} (he : e = 1 ∨ e = -1) (n k : ℤ) :
    qBinom (n + 1) k =
      RatFunc.X ^ (-(2 * e * k)) * qBinom n k +
        RatFunc.X ^ (2 * e * (n + 1 - k)) * qBinom n (k - 1) := by
  rcases he with rfl | rfl
  · simpa using qBinom_add_one' n k
  · simpa using qBinom_add_one n k

/-- The bracket `{m - s}` as a difference of two powers with equal exponents on one side. -/
theorem mul_qBracket_of_sign {e : ℤ} (he : e = 1 ∨ e = -1) (m s : ℤ) :
    (e : RatFunc ℚ) * (RatFunc.X ^ (-(2 * e * (m + s))) * qBracket (m - s)) =
      RatFunc.X ^ (-(4 * e * s)) - RatFunc.X ^ (-(4 * e * m)) := by
  rw [qBracket, mul_sub, ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero]
  rcases he with rfl | rfl
  · push_cast
    rw [one_mul]
    congr 2 <;> ring
  · push_cast
    rw [neg_one_mul, neg_sub]
    congr 2 <;> ring

/-- The coefficient of the sum `sum_qBinom_mul_qFalling`. -/
private def coeff (e n m : ℤ) (t : ℕ) : RatFunc ℚ :=
  (-(e : RatFunc ℚ)) ^ t * RatFunc.X ^ (e * (t * (t + 1) - 2 * (n + m) * t))

private theorem coeff_succ_left (e n m : ℤ) (t : ℕ) :
    coeff e (n + 1) m t = coeff e n m t * RatFunc.X ^ (-(2 * e * t)) := by
  rw [coeff, coeff, mul_assoc ((-(e : RatFunc ℚ)) ^ t), ← zpow_add₀ RatFunc.X_ne_zero]
  congr 2
  ring

private theorem coeff_succ (e n m : ℤ) (t : ℕ) :
    coeff e (n + 1) m (t + 1) =
      -((e : RatFunc ℚ) * (coeff e n m t * RatFunc.X ^ (-(2 * e * (n + m))))) := by
  rw [coeff, coeff, mul_assoc ((-(e : RatFunc ℚ)) ^ t), ← zpow_add₀ RatFunc.X_ne_zero, pow_succ,
    show e * (((t + 1 : ℕ) : ℤ) * ((t + 1 : ℕ) + 1) - 2 * (n + 1 + m) * (t + 1 : ℕ)) =
    e * (t * (t + 1) - 2 * (n + m) * t) + -(2 * e * (n + m)) by push_cast; ring]
  ring

/-- **The sum over the weights.** For `e = 1` and `e = -1`, the sum over `t` of the products of
the `q`-binomial `[n, t]` and the falling `q`-factorial `{m}_t`, with the weights
`(-e) ^ t * X ^ (e * (t * (t + 1) - 2 * (n + m) * t))`, is the power `X ^ (-4 * e * m * n)`. -/
theorem sum_qBinom_mul_qFalling {e : ℤ} (he : e = 1 ∨ e = -1) (n : ℕ) (m : ℤ) :
    ∑ t ∈ Finset.range (n + 1), (-(e : RatFunc ℚ)) ^ t *
      RatFunc.X ^ (e * (t * (t + 1) - 2 * (n + m) * t)) * (qBinom n t * qFalling m t) =
        RatFunc.X ^ (-(4 * e * m * n)) := by
  change ∑ t ∈ Finset.range (n + 1), coeff e n m t * (qBinom n t * qFalling m t) = _
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have hsum : ∀ t : ℕ, coeff e (n + 1 : ℕ) m t * (qBinom (n + 1 : ℕ) t * qFalling m t) =
        coeff e (n + 1) m t * RatFunc.X ^ (-(2 * e * t)) * qBinom n t * qFalling m t +
          coeff e (n + 1) m t * RatFunc.X ^ (2 * e * (n + 1 - t)) * qBinom n (t - 1) *
            qFalling m t := by
      intro t
      rw [Nat.cast_succ, qBinom_succ_of_sign he]
      ring
    rw [Finset.sum_congr rfl fun t _ => hsum t, Finset.sum_add_distrib, Finset.sum_range_succ,
      Finset.sum_range_succ' (fun t : ℕ => coeff e (n + 1) m t *
        RatFunc.X ^ (2 * e * (n + 1 - t)) * qBinom n (t - 1) * qFalling m t),
      qBinom_eq_zero_of_lt (by positivity) (show (n : ℤ) < (n + 1 : ℕ) by push_cast; omega),
      qBinom_of_neg (show ((0 : ℕ) : ℤ) - 1 < 0 by norm_num)]
    simp only [mul_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ s : ℕ,
        coeff e (n + 1) m s * RatFunc.X ^ (-(2 * e * s)) * qBinom n s * qFalling m s +
          coeff e (n + 1) m (s + 1) * RatFunc.X ^ (2 * e * (n + 1 - (s + 1 : ℕ))) *
            qBinom n ((s + 1 : ℕ) - 1) * qFalling m (s + 1 : ℕ) =
        RatFunc.X ^ (-(4 * e * m)) * (coeff e n m s * (qBinom n s * qFalling m s)) := by
      intro s
      have h1 : (RatFunc.X : RatFunc ℚ) ^ (-(2 * e * s)) * RatFunc.X ^ (-(2 * e * s)) =
          RatFunc.X ^ (-(4 * e * s)) := by
        rw [← zpow_add₀ RatFunc.X_ne_zero]
        congr 1
        ring
      have h2 : (RatFunc.X : RatFunc ℚ) ^ (-(2 * e * (n + m))) *
          RatFunc.X ^ (2 * e * (n + 1 - (s + 1 : ℕ))) = RatFunc.X ^ (-(2 * e * (m + s))) := by
        rw [← zpow_add₀ RatFunc.X_ne_zero]
        congr 1
        push_cast
        ring
      have h3 := mul_qBracket_of_sign he m s
      have h4 : qFalling m (s + 1 : ℕ) = qFalling m s * qBracket (m - s) := by
        rw [Nat.cast_succ, qFalling_succ]
      rw [coeff_succ_left, coeff_succ, h4, Nat.cast_succ, add_sub_cancel_right]
      rw [Nat.cast_succ] at h2
      linear_combination (coeff e n m s * qBinom n s * qFalling m s) * h1 -
        (e * coeff e n m s * qBinom n s * qFalling m s * qBracket (m - s)) * h2 -
        (coeff e n m s * qBinom n s * qFalling m s) * h3
    rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum, ih,
      ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    push_cast
    ring

end ComplementaryLemmas

import Canon.Homfly.SymmetricColoured

/-!
# The coloured invariants of the unknot and their quiver

The unreduced invariants of the unknot coloured by symmetric powers are
`a ^ (-r) q ^ r (a²; q²)_r / (q²; q²)_r`. Kucharski, Reineke, Stošić and Sułkowski rewrite their
generating series as that of a quiver with two disconnected vertices, one of them with a loop.
The product that the library uses has this expansion.

* `Checks.UnknotQuiver.symmetricUnknotValue_eq_sum`: the coefficients of the quiver series.
* `Checks.UnknotQuiver.one_sub_mul_symmetricUnknotValue_succ`: the recursion in the colour, which is
  the difference equation of the quotient of two quantum dilogarithms.
-/

open Finset Homfly

namespace Checks.UnknotQuiver

/-- No positive power of `q²` is one. -/
theorem one_sub_q_pow_ne_zero (k : ℕ) : 1 - (AQField.q : AQField) ^ (2 * (k + 1)) ≠ 0 := by
  intro h
  have h' := AQField.aeval_q_injective (a₁ := 1 - Polynomial.X ^ (2 * (k + 1))) (a₂ := 0)
    (by simpa using h)
  have := congrArg (Polynomial.eval 0) h'
  simp at this

/-- The recursion in the colour `r`:
`(1 - q ^ (2 (r + 1))) P (r + 1) = (q / a - a q ^ (2 r + 1)) P r`. -/
theorem one_sub_mul_symmetricUnknotValue_succ (r : ℕ) :
    (1 - (AQField.q : AQField) ^ (2 * (r + 1))) * symmetricUnknotValue (r + 1) =
      ((AQField.q : AQField) / AQField.a - AQField.a * (AQField.q : AQField) ^ (2 * r + 1)) *
        symmetricUnknotValue r := by
  have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  have h := one_sub_q_pow_ne_zero r
  have h' : (AQField.q : AQField) ^ (r + 1) - ((AQField.q : AQField) ^ (r + 1))⁻¹ ≠ 0 := by
    refine fun h0 => h ?_
    have h1 := congrArg ((AQField.q : AQField) ^ (r + 1) * ·) (sub_eq_zero.1 h0)
    simp only [mul_inv_cancel₀ (pow_ne_zero (r + 1) hq)] at h1
    rw [← h1]
    ring
  rw [symmetricUnknotValue, symmetricUnknotValue, prod_range_succ, mul_left_comm, mul_comm]
  congr 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  rw [mul_div_assoc', div_eq_iff h']
  field_simp
  ring

/-- The invariant of the unknot coloured by `S^r` is the coefficient of `x ^ r` in the series of the
quiver with two disconnected vertices and one loop at the first of them: the sum over `d + e = r`
of `(-1) ^ d a ^ (d - e) q ^ (d ^ 2 + e) / ((q²; q²)_d (q²; q²)_e)`. -/
theorem symmetricUnknotValue_eq_sum (r : ℕ) :
    symmetricUnknotValue r = ∑ d ∈ antidiagonal r,
      (-1) ^ d.1 * (AQField.a : AQField) ^ ((d.1 : ℤ) - d.2) *
          (AQField.q : AQField) ^ (d.1 ^ 2 + d.2) /
        ((∏ k ∈ range d.1, (1 - (AQField.q : AQField) ^ (2 * (k + 1)))) *
          ∏ k ∈ range d.2, (1 - (AQField.q : AQField) ^ (2 * (k + 1)))) := by
  have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
  set a : AQField := ((AQField.a : AQFieldˣ) : AQField)
  set q : AQField := ((AQField.q : AQFieldˣ) : AQField)
  set f : ℕ × ℕ → AQField := fun d => (-1) ^ d.1 * a ^ ((d.1 : ℤ) - d.2) * q ^ (d.1 ^ 2 + d.2) /
    ((∏ k ∈ range d.1, (1 - q ^ (2 * (k + 1)))) * ∏ k ∈ range d.2, (1 - q ^ (2 * (k + 1))))
  have hne : ∀ k, 1 - q ^ (2 * (k + 1)) ≠ 0 := one_sub_q_pow_ne_zero
  have hprod : ∀ n, ∏ k ∈ range n, (1 - q ^ (2 * (k + 1))) ≠ 0 := fun n =>
    prod_ne_zero_iff.2 fun k _ => hne k
  have hl : ∀ d e, (1 - q ^ (2 * (e + 1))) * f (d, e + 1) = q / a * f (d, e) := fun d e => by
    have h1 := hprod d
    have h2 := hprod e
    have h3 := hne e
    simp only [f, prod_range_succ]
    rw [show ((d : ℤ) - ((e + 1 : ℕ) : ℤ)) = (d : ℤ) - e - 1 by push_cast; ring,
      zpow_sub_one₀ ha]
    field_simp
    ring
  have hu : ∀ d e, (1 - q ^ (2 * (d + 1))) * f (d + 1, e) = -(a * q ^ (2 * d + 1)) * f (d, e) :=
      fun d e => by
    have h1 := hprod d
    have h2 := hprod e
    have h3 := hne d
    simp only [f, prod_range_succ]
    rw [show (((d + 1 : ℕ) : ℤ) - (e : ℤ)) = (d : ℤ) - e + 1 by push_cast; ring,
      zpow_add_one₀ ha]
    field_simp
    ring
  induction r with
  | zero => simp [symmetricUnknotValue, f]
  | succ r ih =>
    refine mul_left_cancel₀ (hne r) ?_
    rw [one_sub_mul_symmetricUnknotValue_succ, ih]
    have hsplit : ∀ d ∈ antidiagonal (r + 1), (1 - q ^ (2 * (r + 1))) * f d =
        (1 - q ^ (2 * d.2)) * f d + q ^ (2 * d.2) * ((1 - q ^ (2 * d.1)) * f d) := fun d hd => by
      rw [← mem_antidiagonal.1 hd]
      ring
    rw [mul_sum, mul_sum, sum_congr rfl hsplit, sum_add_distrib,
      Nat.sum_antidiagonal_succ' (f := fun d => (1 - q ^ (2 * d.2)) * f d),
      Nat.sum_antidiagonal_succ (f := fun d => q ^ (2 * d.2) * ((1 - q ^ (2 * d.1)) * f d))]
    simp only [hl, hu, mul_zero, pow_zero, sub_self, zero_mul, zero_add]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [← mem_antidiagonal.1 hd]
    ring

end Checks.UnknotQuiver

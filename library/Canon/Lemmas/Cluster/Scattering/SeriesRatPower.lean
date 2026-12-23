/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.PushDegree
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Rational powers of power series with constant term one

Over a field of characteristic zero a power series `f` with constant term one has the powers
`f ^ r`, `r ∈ ℚ`, given by the binomial series. They add exponents, extend the natural powers,
and are the unique roots with constant term one.

## Main definitions

* `Cluster.ratPower`: the power `f ^ r`.

## Main statements

* `Cluster.ratPower_add`, `Cluster.ratPower_natCast`, `Cluster.ratPower_mul_natCast`;
* `Cluster.ratPower_mul_left`, `Cluster.ratPower_ratPower`, `Cluster.ratPower_injective`;
* `Cluster.coeff_ratPower_eq_zero_iff`.
-/

noncomputable section

namespace Cluster

open PowerSeries

variable {k : Type*} [Field k] [CharZero k] {f g : PowerSeries k}

/-- The power `f ^ r` of a series with constant term one. -/
def ratPower (f : PowerSeries k) (r : ℚ) : PowerSeries k :=
  (binomialSeries k r).subst (f - 1)

omit [CharZero k] in
/-- The series `f - 1` can be substituted when `f` has constant term one. -/
theorem hasSubst_sub_one (hf : constantCoeff f = 1) : HasSubst (f - 1) :=
  HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])

/-- The exponents add. -/
theorem ratPower_add (hf : constantCoeff f = 1) (r s : ℚ) :
    ratPower f (r + s) = ratPower f r * ratPower f s := by
  rw [ratPower, ratPower, ratPower, binomialSeries_add, subst_mul (hasSubst_sub_one hf)]

/-- The natural powers are the ordinary ones. -/
theorem ratPower_natCast (hf : constantCoeff f = 1) (d : ℕ) : ratPower f (d : ℚ) = f ^ d := by
  have hs := hasSubst_sub_one hf
  rw [ratPower, binomialSeries_nat, ← coe_substAlgHom hs, map_pow, map_add, map_one,
    substAlgHom_X hs, add_sub_cancel]

/-- The power zero is one. -/
theorem ratPower_zero (hf : constantCoeff f = 1) : ratPower f 0 = 1 := by
  simpa using ratPower_natCast hf 0

/-- A natural multiple of the exponent is a power. -/
theorem ratPower_mul_natCast (hf : constantCoeff f = 1) (r : ℚ) (d : ℕ) :
    ratPower f (r * d) = ratPower f r ^ d := by
  induction d with
  | zero => simpa using ratPower_zero hf
  | succ d ih => rw [Nat.cast_succ, mul_add_one, ratPower_add hf, ih, pow_succ]

/-- A power has constant term one. -/
theorem constantCoeff_ratPower (hf : constantCoeff f = 1) (r : ℚ) :
    constantCoeff (ratPower f r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ratPower, coeff_subst' (hasSubst_sub_one hf),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, map_sub, hf, map_one, sub_self,
      zero_pow hd, smul_zero]

/-- The coefficients up to a degree of a power vanish when those of the series do. -/
theorem coeff_ratPower_eq_zero (hf : constantCoeff f = 1) {J : ℕ}
    (h : ∀ j, 0 < j → j ≤ J → coeff j f = 0) (r : ℚ) {j : ℕ} (hj : 0 < j) (hjJ : j ≤ J) :
    coeff j (ratPower f r) = 0 := by
  have hdvd : X ^ (J + 1) ∣ f - 1 := X_pow_dvd_iff.2 fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [coeff_zero_eq_constantCoeff_apply, map_sub, hf, map_one, sub_self]
    · rw [map_sub, coeff_one, if_neg hi0.ne', h i hi0 (Nat.lt_succ_iff.1 hi), sub_zero]
  rw [ratPower, coeff_subst' (hasSubst_sub_one hf)]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rcases d with - | d
  · simp [coeff_one, hj.ne']
  · have hd : X ^ (J + 1) ∣ (f - 1) ^ (d + 1) := hdvd.trans (dvd_pow_self _ (Nat.succ_ne_zero d))
    rw [X_pow_dvd_iff.1 hd j (Nat.lt_succ_iff.2 hjJ), smul_zero]

/-- Two series with constant term one and equal positive powers are equal. -/
theorem eq_of_seriesPow_eq (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) {d : ℕ}
    (hd : d ≠ 0) (h : f ^ d = g ^ d) : f = g :=
  Positivity.eq_of_pow_eq_pow (σ := Unit) hf hg hd h

/-- The power of a power. -/
theorem ratPower_mul_denominator (hf : constantCoeff f = 1) (a b : ℕ) (hb : b ≠ 0) :
    ratPower f ((a : ℚ) / b) ^ b = f ^ a := by
  rw [← ratPower_mul_natCast hf, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hb), ratPower_natCast hf]

/-- The power of a product is the product of the powers. -/
theorem ratPower_mul_left (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (a b : ℕ)
    (hb : b ≠ 0) :
    ratPower (f * g) ((a : ℚ) / b) = ratPower f ((a : ℚ) / b) * ratPower g ((a : ℚ) / b) := by
  have hfg : constantCoeff (f * g) = 1 := by rw [map_mul, hf, hg, mul_one]
  refine eq_of_seriesPow_eq (constantCoeff_ratPower hfg _)
    (by rw [map_mul, constantCoeff_ratPower hf, constantCoeff_ratPower hg, mul_one]) hb ?_
  rw [mul_pow, ratPower_mul_denominator hfg a b hb, ratPower_mul_denominator hf a b hb,
    ratPower_mul_denominator hg a b hb, mul_pow]

/-- The power of `1` is `1`. -/
theorem one_ratPower (r : ℚ) : ratPower (1 : PowerSeries k) r = 1 := by
  ext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_ratPower (by simp)]
    simp
  · rw [coeff_ratPower_eq_zero (by simp) (J := j) (fun i hi _ => by simp [coeff_one, hi.ne']) r hj
      le_rfl, coeff_one, if_neg hj.ne']

/-- A power with a positive exponent determines the series. -/
theorem ratPower_injective {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (h : ratPower f ((a : ℚ) / b) = ratPower g ((a : ℚ) / b)) :
    f = g := by
  refine eq_of_seriesPow_eq hf hg ha ?_
  rw [← ratPower_mul_denominator hf a b hb, h, ratPower_mul_denominator hg a b hb]

/-- With a positive exponent the coefficients up to a degree vanish exactly when those of the
series do. -/
theorem coeff_ratPower_eq_zero_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : constantCoeff f = 1) (J : ℕ) :
    (∀ j, 0 < j → j ≤ J → coeff j (ratPower f ((a : ℚ) / b)) = 0) ↔
      ∀ j, 0 < j → j ≤ J → coeff j f = 0 := by
  refine ⟨fun h => ?_, fun h j hj hjJ => coeff_ratPower_eq_zero hf h _ hj hjJ⟩
  set u := ratPower f ((a : ℚ) / b)
  have hu : constantCoeff u = 1 := constantCoeff_ratPower hf _
  have hpow : ratPower u ((b : ℚ) / a) = f := by
    refine eq_of_seriesPow_eq (constantCoeff_ratPower hu _) hf ha ?_
    rw [ratPower_mul_denominator hu b a ha, ratPower_mul_denominator hf a b hb]
  intro j hj hjJ
  rw [← hpow]
  exact coeff_ratPower_eq_zero hu h _ hj hjJ

/-- A power of a power multiplies the exponents. -/
theorem ratPower_ratPower (hf : constantCoeff f = 1) (r s : ℚ) :
    ratPower (ratPower f r) s = ratPower f (r * s) := by
  have hu := constantCoeff_ratPower hf r
  have key : ∀ a : ℕ, ∀ b : ℕ, b ≠ 0 →
      ratPower (ratPower f r) ((a : ℚ) / b) = ratPower f (r * ((a : ℚ) / b)) := fun a b hb => by
    refine eq_of_seriesPow_eq (constantCoeff_ratPower hu _) (constantCoeff_ratPower hf _) hb ?_
    rw [ratPower_mul_denominator hu a b hb, ← ratPower_mul_natCast hf, ← ratPower_mul_natCast hf]
    congr 1
    field_simp
  obtain ⟨a, b, hb, rfl⟩ : ∃ a : ℤ, ∃ b : ℕ, b ≠ 0 ∧ s = (a : ℚ) / b :=
    ⟨s.num, s.den, s.den_nz, (Rat.num_div_den s).symm⟩
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · simpa using key n b hb
  · have h1 : ratPower (ratPower f r) ((n : ℚ) / b) * ratPower (ratPower f r) (-((n : ℚ) / b)) = 1 := by
      rw [← ratPower_add hu, add_neg_cancel, ratPower_zero hu]
    have h2 : ratPower f (r * ((n : ℚ) / b)) * ratPower f (r * -((n : ℚ) / b)) = 1 := by
      rw [← ratPower_add hf, ← mul_add, add_neg_cancel, mul_zero, ratPower_zero hf]
    rw [key n b hb] at h1
    push_cast
    rw [neg_div]
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact h1) h2

end Cluster

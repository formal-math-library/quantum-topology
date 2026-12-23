import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The valuation of the fraction field of a discrete valuation ring
-/

noncomputable section

namespace ComplementaryLemmas.Kottwitz

variable {A L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field L] [Algebra A L]
  [IsFractionRing A L]

open IsDiscreteValuationRing

/-- The exponent of an element of the fraction field does not depend on the uniformizer. -/
theorem exponent_unique {ϖ ϖ' : A} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') {n m : ℤ}
    {u w : Aˣ} (h : u • algebraMap A L ϖ ^ n = w • algebraMap A L ϖ' ^ m) : n = m := by
  obtain ⟨a, rfl⟩ := associated_of_irreducible A hϖ hϖ'
  have hinj := IsFractionRing.injective A L
  have h0 : algebraMap A L ϖ ≠ 0 := fun e => hϖ.ne_zero (hinj (e.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 ≤ n + k ∧ 0 ≤ m + k := ⟨n.natAbs + m.natAbs, by omega, by omega⟩
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hk.1
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk.2
  have key : (u : A) * ϖ ^ i = ((w * a ^ m : Aˣ) : A) * ϖ ^ j := hinj <| by
    have h1 : algebraMap A L ((a ^ m : Aˣ) : A) = algebraMap A L (a : A) ^ m := by
      have := map_zpow (Units.map (algebraMap A L : A →* L)) a m
      exact (congrArg Units.val this).trans (Units.val_zpow_eq_zpow_val _ _)
    rw [Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul,
      mul_zpow] at h
    have h2 := congrArg (· * algebraMap A L ϖ ^ (k : ℤ)) h
    simp only [mul_assoc, ← zpow_add₀ h0] at h2
    rw [mul_comm (algebraMap A L ϖ ^ m), mul_assoc, ← zpow_add₀ h0, hi, add_comm, hj, ← h1] at h2
    simpa only [map_mul, map_pow, Units.val_mul, mul_assoc, zpow_natCast] using h2
  have := unit_mul_pow_congr_pow hϖ hϖ _ _ _ _ key
  omega

theorem exists_exponent (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L] (z : Lˣ) : ∃ n : ℤ, ∃ (ϖ : A) (u : Aˣ), Irreducible ϖ ∧
      (z : L) = u • algebraMap A L ϖ ^ n := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  obtain ⟨n, u, h⟩ := exists_units_eq_smul_zpow_of_irreducible (K := L) hϖ z.ne_zero
  exact ⟨n, ϖ, u, hϖ, h⟩

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem exponent_mul {z w : Lˣ} {ϖ : A} {n m : ℤ} {u v : Aˣ} (hϖ : Irreducible ϖ)
    (hz : (z : L) = u • algebraMap A L ϖ ^ n) (hw : (w : L) = v • algebraMap A L ϖ ^ m) :
    ((z * w : Lˣ) : L) = (u * v) • algebraMap A L ϖ ^ (n + m) := by
  have h0 : algebraMap A L ϖ ≠ 0 := fun e =>
    hϖ.ne_zero (IsFractionRing.injective A L (e.trans (map_zero _).symm))
  rw [Units.val_mul, hz, hw, smul_mul_smul_comm, zpow_add₀ h0]

theorem choose_exponent {z : Lˣ} {ϖ : A} {n : ℤ} {u : Aˣ} (hϖ : Irreducible ϖ)
    (h : (z : L) = u • algebraMap A L ϖ ^ n) : (exists_exponent A z).choose = n := by
  obtain ⟨ϖ', u', hϖ', h'⟩ := (exists_exponent A z).choose_spec
  exact exponent_unique hϖ' hϖ (h'.symm.trans h)

/-- An element of odd valuation is no square. -/
theorem sq_ne_of_odd {a : L} {ϖ : A} {n : ℤ} {u : Aˣ} (hϖ : Irreducible ϖ) (hn : Odd n)
    (ha : a = u • algebraMap A L ϖ ^ n) (r : L) : r ^ 2 ≠ a := by
  intro h
  rw [ha] at h
  have h0 : algebraMap A L ϖ ≠ 0 := fun e =>
    hϖ.ne_zero (IsFractionRing.injective A L (e.trans (map_zero _).symm))
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact zpow_ne_zero n h0 ((smul_eq_zero_iff_eq u).1 h.symm)
  obtain ⟨m, w, hz⟩ := exists_units_eq_smul_zpow_of_irreducible (K := L) hϖ hr
  have h3 := exponent_mul (z := Units.mk0 r hr) (w := Units.mk0 r hr) hϖ hz hz
  rw [Units.val_mul, Units.val_mk0, ← sq, h] at h3
  exact Int.not_even_iff_odd.2 hn ⟨m, exponent_unique hϖ hϖ h3⟩

variable (A L) in
/-- The valuation of the fraction field of a discrete valuation ring. -/
def valuation : Lˣ →* Multiplicative ℤ where
  toFun z := .ofAdd (exists_exponent A z).choose
  map_one' := by
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
    rw [choose_exponent (n := 0) (u := 1) hϖ (by rw [zpow_zero, one_smul, Units.val_one])]
    rfl
  map_mul' z w := by
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
    obtain ⟨n, u, hz⟩ := exists_units_eq_smul_zpow_of_irreducible (K := L) hϖ z.ne_zero
    obtain ⟨m, v, hw⟩ := exists_units_eq_smul_zpow_of_irreducible (K := L) hϖ w.ne_zero
    rw [choose_exponent hϖ hz, choose_exponent hϖ hw, choose_exponent hϖ (exponent_mul hϖ hz hw)]
    rfl

theorem valuation_eq {z : Lˣ} {ϖ : A} {n : ℤ} {u : Aˣ} (hϖ : Irreducible ϖ)
    (h : (z : L) = u • algebraMap A L ϖ ^ n) : valuation A L z = .ofAdd n :=
  congrArg Multiplicative.ofAdd (choose_exponent hϖ h)

end ComplementaryLemmas.Kottwitz

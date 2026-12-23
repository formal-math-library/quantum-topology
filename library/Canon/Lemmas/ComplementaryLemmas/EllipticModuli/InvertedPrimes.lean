import Canon.Lemmas.GroupRing.ResidualFinite
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# Rings of finite type in which all primes but one are invertible

A non-zero ring of finite type over `ℤ` has a non-zero finite quotient, so some prime number is not
invertible in it.  So if every prime different from `p` is invertible in a ring of finite type over
`ℤ`, then `p` is nilpotent.  In particular an algebra over `ℤ_(p)` that is not killed by a power of
`p` is never of finite type over `ℤ`.

## Main results

* `ComplementaryLemmas.EllipticModuli.isNilpotent_of_finiteType`: the statement above.
-/

namespace ComplementaryLemmas.EllipticModuli

/-- If all primes are invertible in a ring, then so are all positive integers. -/
theorem isUnit_natCast_of_primes {R : Type*} [CommRing R]
    (h : ∀ ℓ : ℕ, ℓ.Prime → IsUnit (ℓ : R)) {n : ℕ} (hn : n ≠ 0) : IsUnit (n : R) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simp
  | prime ℓ hℓ => exact h ℓ hℓ
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha (left_ne_zero_of_mul hn)).mul (hb (right_ne_zero_of_mul hn))

/-- A ring of finite type over the integers in which all primes are invertible is zero. -/
theorem subsingleton_of_finiteType (R : Type*) [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R]
    (h : ∀ ℓ : ℕ, ℓ.Prime → IsUnit (ℓ : R)) : Subsingleton R := by
  by_contra hR
  rw [not_subsingleton_iff_nontrivial] at hR
  obtain ⟨I, hI, h1⟩ := GroupRing.exists_finite_quotient_notMem R (one_ne_zero (α := R))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 h1)
  have hu : IsUnit ((Nat.card (R ⧸ I) : ℕ) : R ⧸ I) :=
    isUnit_natCast_of_primes (fun ℓ hℓ => by
      simpa using (h ℓ hℓ).map (Ideal.Quotient.mk I)) Nat.card_pos.ne'
  have h0 : ((Nat.card (R ⧸ I) : ℕ) : R ⧸ I) = 0 := by
    rw [← nsmul_one]
    exact card_nsmul_eq_zero'
  exact not_isUnit_zero (h0 ▸ hu)

/-- In a ring of finite type over the integers in which every prime different from `p` is
invertible, `p` is nilpotent. -/
theorem isNilpotent_of_finiteType (R : Type*) [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R]
    {p : ℕ} (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → IsUnit (ℓ : R)) : IsNilpotent (p : R) := by
  have hft : Algebra.FiniteType R (Localization.Away (p : R)) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (p : R)) _
  have : Algebra.FiniteType ℤ (Localization.Away (p : R)) := .trans ‹_› hft
  have hs : Subsingleton (Localization.Away (p : R)) := by
    refine subsingleton_of_finiteType _ fun ℓ hℓ => ?_
    rcases eq_or_ne ℓ p with rfl | hp
    · simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ℓ : R)) (ℓ : R)
    · simpa using (h ℓ hℓ hp).map (algebraMap R (Localization.Away (p : R)))
  rw [IsLocalization.subsingleton_iff (M := Submonoid.powers (p : R))] at hs
  exact hs

end ComplementaryLemmas.EllipticModuli

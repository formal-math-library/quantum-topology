/-
Tests for the removal of trivial factors.
-/
import Canon.KnotContact.FactorRemoval
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Tests for the removal of trivial factors

* In the integers, keeping the odd primes, `15` is the non-trivial part of `360`; `45`, `30`, `3`
  are none of it.
* Of `(μ - 1)² (λ - μ)` the part involving both variables is `λ - μ`.
* The part is unique up to a unit, and keeping everything gives Mathlib's radical.
* Of `2 (X + 1)` the part involving `X` is `X + 1`, neither the polynomial itself nor `1`; it is
  Mathlib's primitive part, and it keeps exactly the irreducible factors of positive degree.
-/

namespace KnotContact.FactorRemovalSanity

open Polynomial

/-- An irreducible divisor of `360` is `±2`, `±3` or `±5`. -/
theorem natAbs_of_dvd {p : ℤ} (hp : Irreducible p) (h : p ∣ 360) :
    p.natAbs = 2 ∨ p.natAbs = 3 ∨ p.natAbs = 5 := by
  have hq : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.1 hp.prime
  have hd : p.natAbs ∣ 2 ^ 3 * (3 ^ 2 * 5) := Int.natAbs_dvd_natAbs.2 h
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
  · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h)))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 h))

/-- Example. Keeping the odd factors, `360 = 2³ 3² 5` has the part `15`. -/
theorem isNontrivialPart_int : IsNontrivialPart (fun p : ℤ => Odd p) 360 15 := by
  refine ⟨Int.squarefree_natAbs.1
    ((Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).2
      ⟨Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩), fun p hp => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨h.trans ⟨24, by norm_num⟩, Int.natAbs_odd.1 ?_⟩
    exact Odd.of_dvd_nat (by decide : Odd 15) (Int.natAbs_dvd_natAbs.2 h)
  · rintro ⟨h, hodd⟩
    rcases natAbs_of_dvd hp h with e | e | e
    · exact absurd (Int.natAbs_odd.2 hodd) (by rw [e]; decide)
    · exact Int.natAbs_dvd_natAbs.1 (by rw [e]; decide)
    · exact Int.natAbs_dvd_natAbs.1 (by rw [e]; decide)

/-- Non-example. A repeated factor is not allowed. -/
theorem not_isNontrivialPart_square : ¬ IsNontrivialPart (fun p : ℤ => Odd p) 360 45 :=
  fun h => absurd (h.1 3 ⟨5, by norm_num⟩) (by rw [Int.isUnit_iff]; norm_num)

/-- Non-example. A discarded factor may not stay, and a kept one may not go. -/
theorem not_isNontrivialPart_discarded :
    ¬ IsNontrivialPart (fun p : ℤ => Odd p) 360 30 ∧
      ¬ IsNontrivialPart (fun p : ℤ => Odd p) 360 3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd ((h.2 2 Int.prime_two.irreducible).1 (by norm_num)).2 (by decide)
  · have h5 : Irreducible (5 : ℤ) := (Nat.prime_iff_prime_int.1 Nat.prime_five).irreducible
    exact absurd ((h.2 5 h5).2 ⟨by norm_num, ⟨2, by norm_num⟩⟩) (by norm_num)

/-- A square-free element divides whatever all its irreducible factors divide. -/
theorem dvd_of_squarefree {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R] {b b' : R}
    (hb : Squarefree b) (hb0 : b ≠ 0) (h : ∀ p, Irreducible p → p ∣ b → p ∣ b') : b ∣ b' := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb0
  | h₂ x hx => exact hx.dvd
  | h₃ x p hx hp ih =>
    obtain ⟨k, rfl⟩ := ih hb.of_mul_right hx fun q hq hd => h q hq (hd.mul_left p)
    rcases hp.dvd_or_dvd (h p hp.irreducible (dvd_mul_right p x)) with hd | hd
    · obtain ⟨y, rfl⟩ := hd
      exact absurd (hb p (by rw [← mul_assoc]; exact dvd_mul_right _ _)) hp.not_isUnit
    · obtain ⟨y, rfl⟩ := hd
      exact ⟨y, by rw [mul_comm p x, mul_assoc]⟩

/-- Property. The part is unique up to a unit. -/
theorem IsNontrivialPart.associated {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    [Nontrivial R] {keep : R → Prop} {a b b' : R} (h : IsNontrivialPart keep a b)
    (h' : IsNontrivialPart keep a b') : Associated b b' :=
  associated_of_dvd_dvd
    (dvd_of_squarefree h.1 h.1.ne_zero fun p hp hd => (h'.2 p hp).2 ((h.2 p hp).1 hd))
    (dvd_of_squarefree h'.1 h'.1.ne_zero fun p hp hd => (h.2 p hp).2 ((h'.2 p hp).1 hd))

/-- Link. Keeping every factor gives the radical. -/
theorem isNontrivialPart_radical {a : ℤ} (ha : a ≠ 0) :
    IsNontrivialPart (fun _ => True) a (UniqueFactorizationMonoid.radical a) := by
  refine ⟨UniqueFactorizationMonoid.squarefree_radical, fun p hp => ?_⟩
  rw [and_true]
  exact UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp ha

/-- Example. The source's trivial pieces: of `(μ - 1)² (λ - μ)`, with `λ` the outer variable, the
part involving both variables is `λ - μ`. -/
theorem isNontrivialPart_bivariate :
    IsNontrivialPart (fun p : ℤ[X][X] => 0 < p.natDegree ∧ ∃ j, 0 < (p.coeff j).natDegree)
      (C (X - 1) ^ 2 * (X - C X)) (X - C X) := by
  have hir : Irreducible (X - C X : ℤ[X][X]) := irreducible_X_sub_C _
  refine ⟨hir.squarefree, fun p hp => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨h.mul_left _, ?_⟩
    obtain ⟨u, hu⟩ := (hp.associated_of_dvd hir h).symm
    obtain ⟨r, hr, hr'⟩ := Polynomial.isUnit_iff.1 u.isUnit
    obtain ⟨s, hs, hs'⟩ := Polynomial.isUnit_iff.1 hr
    rw [← hu, ← hr', ← hs']
    refine ⟨?_, 0, ?_⟩
    · rw [natDegree_mul_C (by simpa using hs.ne_zero), natDegree_X_sub_C]
      exact one_pos
    · rw [coeff_mul_C, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
        natDegree_mul_C hs.ne_zero, natDegree_neg, natDegree_X]
      exact one_pos
  · rintro ⟨h, hdeg, -⟩
    rcases hp.prime.dvd_or_dvd h with h | h
    · have := natDegree_le_of_dvd (hp.prime.dvd_of_dvd_pow h)
        (C_ne_zero.2 (by simpa using X_sub_C_ne_zero (1 : ℤ)))
      rw [natDegree_C] at this
      omega
    · exact h

/-- Non-example. `(μ - 1) (λ - μ)` keeps a factor without `λ`. -/
theorem not_isNontrivialPart_bivariate :
    ¬ IsNontrivialPart (fun p : ℤ[X][X] => 0 < p.natDegree ∧ ∃ j, 0 < (p.coeff j).natDegree)
      (C (X - 1) ^ 2 * (X - C X)) (C (X - 1) * (X - C X)) := fun h => by
  have hir : Irreducible (C (X - 1) : ℤ[X][X]) :=
    (prime_C_iff.2 (by simpa using prime_X_sub_C (1 : ℤ))).irreducible
  have := ((h.2 _ hir).1 (dvd_mul_right _ _)).2.1
  simp only [natDegree_C, lt_self_iff_false] at this

/-- Example. Of `2 (X + 1)` the part involving `X` is `X + 1`. -/
theorem isPartInvolvingVariable_example :
    IsPartInvolvingVariable (C 2 * (X + 1) : ℤ[X]) (X + 1) :=
  ⟨(monic_X_add_C (1 : ℤ)).isPrimitive, 2, rfl⟩

/-- Non-examples. Neither the polynomial itself, with its coefficient factor, nor `1` is it. -/
theorem not_isPartInvolvingVariable_example :
    ¬ IsPartInvolvingVariable (C 2 * (X + 1) : ℤ[X]) (C 2 * (X + 1)) ∧
      ¬ IsPartInvolvingVariable (C 2 * (X + 1) : ℤ[X]) 1 := by
  refine ⟨fun h => ?_, fun ⟨_, c, hc⟩ => ?_⟩
  · exact absurd (h.1 2 (dvd_mul_right _ _)) (by rw [Int.isUnit_iff]; norm_num)
  · have := congrArg natDegree hc
    rw [mul_one, natDegree_C, natDegree_C_mul (by norm_num), ← C_1, natDegree_X_add_C] at this
    exact one_ne_zero this

/-- Link. It is Mathlib's primitive part. -/
theorem isPartInvolvingVariable_primPart {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] (a : R[X]) : IsPartInvolvingVariable a a.primPart :=
  ⟨isPrimitive_primPart a, a.content, eq_C_content_mul_primPart a⟩

/-- Property. It keeps exactly the irreducible factors of positive degree. -/
theorem IsPartInvolvingVariable.dvd_iff {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a b p : R[X]} (h : IsPartInvolvingVariable a b) (ha : a ≠ 0)
    (hp : Irreducible p) : p ∣ b ↔ p ∣ a ∧ 0 < p.natDegree := by
  obtain ⟨hb, c, rfl⟩ := h
  refine ⟨fun hd => ⟨hd.mul_left _, Nat.pos_of_ne_zero fun h0 => ?_⟩, fun ⟨hd, hdeg⟩ => ?_⟩
  · rw [eq_C_of_natDegree_eq_zero h0] at hd hp
    exact hp.not_isUnit (isUnit_C.2 (hb _ hd))
  · refine (hp.prime.dvd_or_dvd hd).resolve_left fun hc => ?_
    have := natDegree_le_of_dvd hc (left_ne_zero_of_mul ha)
    rw [natDegree_C] at this
    omega

end KnotContact.FactorRemovalSanity

import Canon.Algebra.Ring.Elementary.Domain
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Canon.Aliases.AlgebraD

universe u

namespace RingDomainSanity

/-- In `ℤ/6ℤ`, `[2]` and `[3]` are zero divisors, since both are
non-zero and `[2][3] = [0]`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
Catalogue: nt-def-zero-divisor. -/
theorem isZeroDivisor_two_three_zmod_six :
    IsZeroDivisor (2 : ZMod 6) ∧ IsZeroDivisor (3 : ZMod 6) :=
  ⟨⟨by decide, 3, by decide, by decide⟩, ⟨by decide, 2, by decide, by decide⟩⟩

/-- `nt-def-zero-divisor`, the complete table in `ℤ/6ℤ`: the zero divisors are exactly `[2]`,
`[3]`, `[4]`. In particular `[0]` is not one (Shoup's zero divisors are non-zero) and the units
`[1]`, `[5]` are not (Shoup's remark that a unit is never a zero divisor).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
Catalogue: nt-def-zero-divisor. -/
theorem isZeroDivisor_zmod_six_iff (a : ZMod 6) :
    IsZeroDivisor a ↔ a = 2 ∨ a = 3 ∨ a = 4 := by
  unfold IsZeroDivisor
  revert a
  decide

/-- Non-instance for `nt-def-zero-divisor`: `ℤ` has no zero divisors; not even `0` (for which
`0 · 1 = 0`) nor `1` (for which `1 · 0 = 0`) is one.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
Catalogue: nt-def-zero-divisor. -/
theorem not_isZeroDivisor_int (a : ℤ) : ¬ IsZeroDivisor a := by
  rintro ⟨ha, b, hb, h⟩
  exact hb ((mul_eq_zero.mp h).resolve_left ha)

/-- `ℤ` is an integral domain, and `ℤ/nℤ` is not one for any
composite `n` (`n ≥ 2` not prime): writing `n = m k` with `m` the least prime factor, `[m][k] = 0`
with `[m] ≠ 0 ≠ [k]`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
See more: Frohman–Kania-Bartoszynska–Lê, *Unicity for representations of the Kauffman bracket skein
algebra*, §2.1, unnumbered.
Catalogue: nt-def-integral-domain. -/
theorem isDomain_int_not_zmod_composite :
    IsDomain ℤ ∧ ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → ¬ IsDomain (ZMod n) := by
  refine ⟨inferInstance, fun n hn hnp hdom => ?_⟩
  have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp hnp
  have hpos : 0 < n.minFac := Nat.minFac_pos n
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hk; omega)
  have hk_lt : k < n := by nlinarith
  have h0 : ((n.minFac : ℕ) : ZMod n) * ((k : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_self]
  rcases mul_eq_zero.mp h0 with h | h
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hpos h) (by omega)
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk_pos h) (by omega)

/-- Degenerate case of `nt-def-integral-domain`: the zero ring `ℤ/1ℤ` is not an integral domain
(it is trivial), although it has no zero divisors; so `IsDomain` is not the weaker
`NoZeroDivisors` (the `qt` variant `qt-def-ring-with-no-zero-divisors`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
Catalogue: nt-def-integral-domain. -/
theorem not_isDomain_and_noZeroDivisors_zmod_one :
    ¬ IsDomain (ZMod 1) ∧ NoZeroDivisors (ZMod 1) :=
  ⟨fun h => not_nontrivial (ZMod 1) h.toNontrivial,
    ⟨fun {a _} _ => Or.inl (Subsingleton.elim a 0)⟩⟩

/-- Characterisation of `nt-def-integral-domain`, Shoup's definition through this module's
predicate: a commutative ring is an integral domain exactly when it is nontrivial and none of
its elements is a zero divisor.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
Catalogue: nt-def-integral-domain. -/
theorem isDomain_iff_nontrivial_forall_not_isZeroDivisor (R : Type u) [CommRing R] :
    IsDomain R ↔ Nontrivial R ∧ ∀ a : R, ¬ IsZeroDivisor a := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial, and_comm]
  refine and_congr_right fun _ => ⟨fun _ a ⟨ha, b, hb, h⟩ => ?_, fun h => ⟨fun {a b} hab => ?_⟩⟩
  · exact hb ((mul_eq_zero.mp h).resolve_left ha)
  · by_contra hne
    rw [not_or] at hne
    exact h a ⟨hne.1, b, hne.2, hab⟩

/-- `ℚ`, `ℝ`, `ℂ` are fields, `ℤ` is not (`2` has no inverse), and
`ℤ/pℤ` is a field for every prime `p`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1,
unnumbered, p. 170.
See more: Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, Definition 2.1.7.
Catalogue: nt-def-field. -/
theorem isField_test :
    IsField ℚ ∧ IsField ℝ ∧ IsField ℂ ∧ ¬ IsField ℤ ∧ ∀ p : ℕ, p.Prime → IsField (ZMod p) :=
  ⟨Field.toIsField ℚ, Field.toIsField ℝ, Field.toIsField ℂ, Int.not_isField,
    fun p hp => haveI : Fact p.Prime := ⟨hp⟩; Field.toIsField (ZMod p)⟩

/-- Degenerate case of `nt-def-field`: the zero ring `ℤ/1ℤ` is not a field, as the sources'
non-triviality requirement demands.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1,
unnumbered, p. 170.
Catalogue: nt-def-field. -/
theorem not_isField_zmod_one : ¬ IsField (ZMod 1) :=
  not_isField_of_subsingleton (ZMod 1)

/-- Characterisation of `nt-def-field`, Shoup's definition: a commutative ring is a field
exactly when it is nontrivial and every nonzero element is a unit.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1,
unnumbered, p. 170.
Catalogue: nt-def-field. -/
theorem isField_iff_nontrivial_forall_isUnit (R : Type u) [CommRing R] :
    IsField R ↔ Nontrivial R ∧ ∀ a : R, a ≠ 0 → IsUnit a := by
  refine ⟨fun h => ⟨⟨h.exists_pair_ne⟩, fun a ha => ?_⟩, fun ⟨hnt, h⟩ => ⟨?_, mul_comm, ?_⟩⟩
  · obtain ⟨b, hb⟩ := h.mul_inv_cancel ha
    exact IsUnit.of_mul_eq_one b hb
  · exact hnt.exists_pair_ne
  · intro a ha
    exact (h a ha).exists_right_inv

/-- `ℤ` (the image of `ℤ → ℚ`) is a subring of `ℚ` (Shoup, Example
7.22), and the subset `{0}` of a non-trivial ring is not a subring, since it does not contain `1`
(Shoup, Example 7.27).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Definition 7.8.
Catalogue: nt-def-subring. -/
theorem subring_test :
    (∃ A : Subring ℚ, (A : Set ℚ) = Set.range (Int.cast : ℤ → ℚ)) ∧
      ∀ (R : Type u) [Ring R] [Nontrivial R], ¬ ∃ S : Subring R, (S : Set R) = {0} := by
  constructor
  · exact ⟨(Int.castRingHom ℚ).range, by simp only [RingHom.coe_range, Int.coe_castRingHom]⟩
  rintro R _ _ ⟨S, hS⟩
  have hmem : (1 : R) ∈ ({0} : Set R) := by
    rw [← hS]
    exact S.one_mem
  exact absurd (Set.eq_of_mem_singleton hmem) one_ne_zero

/-- Characterisation of `nt-def-subring`, both halves of Shoup's Example 7.27: the subset `{0}`
of a ring `R` is a subring if and only if `R` is the zero ring.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Definition 7.8.
Catalogue: nt-def-subring. -/
theorem exists_subring_coe_eq_zero_iff_subsingleton (R : Type u) [Ring R] :
    (∃ S : Subring R, (S : Set R) = {0}) ↔ Subsingleton R := by
  refine ⟨fun ⟨S, hS⟩ => ?_, fun _ => ⟨⊤, ?_⟩⟩
  · have h1 : (1 : R) ∈ ({0} : Set R) := by
      rw [← hS]
      exact S.one_mem
    exact subsingleton_of_zero_eq_one (Set.mem_singleton_iff.mp h1).symm
  · ext x
    exact ⟨fun _ => Subsingleton.elim x 0, fun _ => Subring.mem_top x⟩

/-- Both factors of a vanishing product of non-zero elements are zero divisors; this is the
wording of the source, and the commutativity of the ring is what makes the left factor and the
right factor play the same role. -/
theorem isZeroDivisor_of_mul_eq_zero {R : Type u} [CommRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a * b = 0) : IsZeroDivisor a ∧ IsZeroDivisor b :=
  ⟨⟨ha, b, hb, hab⟩, hb, a, ha, (mul_comm b a).trans hab⟩

/-- The two-sided form: `x` is a zero divisor exactly when `x ≠ 0` and `x` is the left or the
right factor of a vanishing product whose other factor is non-zero. -/
theorem isZeroDivisor_iff_left_or_right {R : Type u} [CommRing R] (x : R) :
    IsZeroDivisor x ↔ x ≠ 0 ∧ ((∃ y : R, y ≠ 0 ∧ x * y = 0) ∨ ∃ y : R, y ≠ 0 ∧ y * x = 0) := by
  refine ⟨fun ⟨hx, y, hy, h⟩ => ⟨hx, Or.inl ⟨y, hy, h⟩⟩, fun ⟨hx, h⟩ => ?_⟩
  rcases h with ⟨y, hy, h⟩ | ⟨y, hy, h⟩
  · exact ⟨hx, y, hy, h⟩
  · exact ⟨hx, y, hy, (mul_comm x y).trans h⟩

/-- A unit is never a zero divisor: if `a * b = 0` with `a` a unit then `b = 0`. -/
theorem not_isZeroDivisor_of_isUnit {R : Type u} [CommRing R] {a : R} (ha : IsUnit a) :
    ¬ IsZeroDivisor a := by
  rintro ⟨-, b, hb, h⟩
  exact hb (ha.mul_right_eq_zero.mp h)

/-- Comparison with Mathlib: the zero divisors of a commutative ring are the non-zero elements
outside the submonoid `nonZeroDivisors R`. -/
theorem isZeroDivisor_iff_ne_zero_and_notMem_nonZeroDivisors {R : Type u} [CommRing R] (a : R) :
    IsZeroDivisor a ↔ a ≠ 0 ∧ a ∉ nonZeroDivisors R := by
  refine and_congr_right fun _ => ?_
  rw [mem_nonZeroDivisors_iff_right]
  constructor
  · rintro ⟨b, hb, h⟩ hall
    exact hb (hall b ((mul_comm b a).trans h))
  · intro h
    by_contra hne
    exact h fun b hab => by_contra fun hb => hne ⟨b, hb, (mul_comm a b).trans hab⟩

/-- The cancellation law for an element that is neither zero nor a zero divisor. -/
theorem mul_left_cancel_of_not_isZeroDivisor {R : Type u} [CommRing R] {a b c : R} (ha : a ≠ 0)
    (hza : ¬ IsZeroDivisor a) (h : a * b = a * c) : b = c := by
  by_contra hbc
  exact hza ⟨ha, b - c, sub_ne_zero.mpr hbc, by rw [mul_sub, h, sub_self]⟩

/-- The classes of the two factors of a proper factorisation `n = a * b` are zero divisors
modulo `n`. -/
theorem isZeroDivisor_natCast_zmod_of_mul_eq {n a b : ℕ} (hn : n = a * b) (ha : 1 < a)
    (han : a < n) (hb : 1 < b) (hbn : b < n) :
    IsZeroDivisor (a : ZMod n) ∧ IsZeroDivisor (b : ZMod n) := by
  have hane : (a : ZMod n) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a n).mp h)) (by omega)
  have hbne : (b : ZMod n) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff b n).mp h)) (by omega)
  have hab : (a : ZMod n) * (b : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ← hn, ZMod.natCast_self]
  exact ⟨⟨hane, b, hbne, hab⟩, hbne, a, hane, (mul_comm _ _).trans hab⟩

/-- Zero divisors of a product of two non-trivial rings: a pair is a zero divisor exactly when
one of its entries is a zero divisor or exactly one of its entries is zero. -/
theorem isZeroDivisor_prod_iff {R S : Type u} [CommRing R] [CommRing S] [Nontrivial R]
    [Nontrivial S] (a : R) (b : S) :
    IsZeroDivisor ((a, b) : R × S) ↔
      IsZeroDivisor a ∨ IsZeroDivisor b ∨ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by
  constructor
  · rintro ⟨hne, ⟨c, d⟩, hcd, h⟩
    have h1 : a * c = 0 := congrArg Prod.fst h
    have h2 : b * d = 0 := congrArg Prod.snd h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact absurd (Prod.ext ha hb) hne
      · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
    · by_cases hb : b = 0
      · exact Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))
      · by_cases hc : c = 0
        · have hd : d ≠ 0 := fun hd => hcd (Prod.ext hc hd)
          exact Or.inr (Or.inl ⟨hb, d, hd, h2⟩)
        · exact Or.inl ⟨ha, c, hc, h1⟩
  · rintro (⟨ha, c, hc, h⟩ | ⟨hb, d, hd, h⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨fun h0 => ha (congrArg Prod.fst h0), (c, 0), fun h0 => hc (congrArg Prod.fst h0),
        Prod.ext h (mul_zero b)⟩
    · exact ⟨fun h0 => hb (congrArg Prod.snd h0), (0, d), fun h0 => hd (congrArg Prod.snd h0),
        Prod.ext (mul_zero a) h⟩
    · exact ⟨fun h0 => hb (congrArg Prod.snd h0), (1, 0), fun h0 => one_ne_zero (congrArg Prod.fst h0),
        Prod.ext (by rw [ha]; exact zero_mul 1) (mul_zero b)⟩
    · exact ⟨fun h0 => ha (congrArg Prod.fst h0), (0, 1), fun h0 => one_ne_zero (congrArg Prod.snd h0),
        Prod.ext (mul_zero a) (by rw [hb]; exact zero_mul 1)⟩

end RingDomainSanity

namespace AliasAgreement.AlgebraD
open Bundle TensorProduct Coalgebra

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-integral-domain. -/
theorem isDomain_agreement (R : Type*) [CommRing R] :
    (IsDomain R ↔ Nontrivial R ∧ ¬ ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) ∧
      ∀ (K : Type*) [Field K], IsDomain K := by
  first
  | exact Aliases.AlgebraD.isDomain_agreement
      (R := R)
  | exact Aliases.AlgebraD.isDomain_agreement
      (R := R) ..
  | (apply Aliases.AlgebraD.isDomain_agreement <;> assumption)

end AliasAgreement.AlgebraD

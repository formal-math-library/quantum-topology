import Canon.Algebra.Ring.Elementary.Units
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.ZMod.Basic
import Canon.Aliases.AlgebraD
import Canon.Aliases.AlgebraI

universe u

namespace RingUnitsSanity

/-- A commutative ring is trivial (Mathlib's `Subsingleton`) iff
it consists of `0` alone, iff `1 = 0`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered.
Catalogue: nt-def-trivial-ring. -/
theorem subsingleton_iff_test (R : Type u) [CommRing R] :
    (Subsingleton R ↔ ∀ a : R, a = 0) ∧ (Subsingleton R ↔ (1 : R) = 0) :=
  ⟨⟨fun _ a => Subsingleton.elim a 0, fun h => ⟨fun a b => (h a).trans (h b).symm⟩⟩,
    ⟨fun _ => Subsingleton.elim _ _, fun h => subsingleton_iff_zero_eq_one.mp h.symm⟩⟩

/-- The zero ring `PUnit` is trivial and `ℤ` is not.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered.
Catalogue: nt-def-trivial-ring. -/
theorem subsingleton_punit_not_int : Subsingleton PUnit.{u + 1} ∧ ¬ Subsingleton ℤ :=
  ⟨inferInstance, fun _ => one_ne_zero (Subsingleton.elim (1 : ℤ) 0)⟩

/-- `nt-not-product-and-power-notation-in-a-ring`: the empty product (`k = 0`) is `1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered.
Catalogue: nt-not-product-and-power-notation-in-a-ring. -/
theorem prod_fin_zero (R : Type u) [CommRing R] (a : Fin 0 → R) : ∏ i, a i = 1 :=
  Finset.prod_of_isEmpty _

/-- `nt-not-product-and-power-notation-in-a-ring`: the product of `k` factors all equal to `a` is
`a ^ k`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered.
Catalogue: nt-not-product-and-power-notation-in-a-ring. -/
theorem prod_fin_const (R : Type u) [CommRing R] (a : R) (k : ℕ) : ∏ _i : Fin k, a = a ^ k := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `nt-not-abbreviated-0-1-and-integer-scalar-multiple-notation-in-a-ri`: Shoup's `m_R = m · 1_R`
is the cast `(m : R)`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered.
Catalogue: nt-not-abbreviated-0-1-and-integer-scalar-multiple-notation-in-a-ri. -/
theorem zsmul_one_eq_intCast (R : Type u) [CommRing R] (m : ℤ) : m • (1 : R) = (m : R) :=
  zsmul_one m

/-- `nt-not-abbreviated-0-1-and-integer-scalar-multiple-notation-in-a-ri`: `m_R` can vanish for
`m ≠ 0`; the integer `3` read in `ℤ/3ℤ` is `0`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered.
Catalogue: nt-not-abbreviated-0-1-and-integer-scalar-multiple-notation-in-a-ri. -/
theorem intCast_three_zmod_three : ((3 : ℤ) : ZMod 3) = 0 := by
  decide

/-- `nt-con-direct-product-of-rings`: zero and one of a direct product are componentwise, for two
factors and for `k` factors.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 7.7.
Catalogue: nt-con-direct-product-of-rings. -/
theorem prod_pi_zero_one (R S : Type u) [CommRing R] [CommRing S] (k : ℕ)
    (T : Fin k → Type u) [∀ i, CommRing (T i)] (i : Fin k) :
    (0 : R × S) = (0, 0) ∧ (1 : R × S) = (1, 1) ∧
      (0 : (j : Fin k) → T j) i = 0 ∧ (1 : (j : Fin k) → T j) i = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `nt-con-direct-product-of-rings`: the product of no rings (`k = 0`) is the zero ring.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 7.7.
Catalogue: nt-con-direct-product-of-rings. -/
theorem subsingleton_fin_zero_pi (R : Type u) [CommRing R] : Subsingleton (Fin 0 → R) :=
  inferInstance

/-- `nt-con-ring-of-functions-into-a-ring`: addition, multiplication and one of `Map(I, R)` are
pointwise.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 7.8.
Catalogue: nt-con-ring-of-functions-into-a-ring. -/
theorem pi_add_mul_one_apply (I R : Type u) [CommRing R] (f g : I → R) (i : I) :
    (f + g) i = f i + g i ∧ (f * g) i = f i * g i ∧ (1 : I → R) i = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- `nt-con-ring-of-functions-into-a-ring`: for `I` empty, `Map(I, R)` is the zero ring.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 7.8.
Catalogue: nt-con-ring-of-functions-into-a-ring. -/
theorem subsingleton_pi_of_isEmpty (I R : Type u) [CommRing R] [IsEmpty I] :
    Subsingleton (I → R) :=
  inferInstance

/-- `nt-con-the-a-multiplication-map-on-a-ring`: the map sends `b` to `a * b`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered,
following Definition 7.1.
Catalogue: nt-con-the-a-multiplication-map-on-a-ring. -/
theorem mulLeft_apply (R : Type u) [CommRing R] (a b : R) :
    AddMonoidHom.mulLeft a b = a * b :=
  rfl

/-- `nt-con-the-a-multiplication-map-on-a-ring`: the `0`-multiplication map is the zero map, and
in `ℤ` the `2`-multiplication map sends `3` to `6`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1, unnumbered,
following Definition 7.1.
Catalogue: nt-con-the-a-multiplication-map-on-a-ring. -/
theorem mulLeft_zero_and_int (R : Type u) [CommRing R] :
    AddMonoidHom.mulLeft (0 : R) = 0 ∧ AddMonoidHom.mulLeft (2 : ℤ) 3 = 6 :=
  ⟨AddMonoidHom.ext fun b => zero_mul b, rfl⟩

/-- In a commutative ring `a ∣ b` iff `a r = b` for
some `r` (Shoup's form of the definition); every `a` divides `0` and `1` divides every `b`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-divisibility-in-a-ring. -/
theorem dvd_test (R : Type u) [CommRing R] :
    (∀ a b : R, a ∣ b ↔ ∃ r, a * r = b) ∧ (∀ a : R, a ∣ 0) ∧ (∀ b : R, 1 ∣ b) :=
  ⟨fun _ _ => ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩, dvd_zero, one_dvd⟩

/-- `nt-def-divisibility-in-a-ring`: in `ℤ`, `0` does not divide `1`, so the relation is not its
own converse.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-divisibility-in-a-ring. -/
theorem not_zero_dvd_one_int : ¬ (0 : ℤ) ∣ 1 :=
  fun h => one_ne_zero (zero_dvd_iff.mp h)

/-- `nt-def-divisibility-in-a-ring`, degenerate case: `0` divides `b` iff `b = 0` (so `0 ∣ 0`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-divisibility-in-a-ring. -/
theorem zero_dvd_iff_eq_zero (R : Type u) [CommRing R] (b : R) : 0 ∣ b ↔ b = 0 :=
  zero_dvd_iff

/-- `nt-def-divisibility-in-a-ring`, degenerate case: in the zero ring every element divides every
element.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-divisibility-in-a-ring. -/
theorem dvd_of_subsingleton (R : Type u) [CommRing R] [Subsingleton R] (a b : R) : a ∣ b :=
  ⟨0, Subsingleton.elim _ _⟩

/-- In a commutative ring `a` is a unit (Mathlib's `IsUnit`) iff
`a r = 1` for some `r` (Shoup's `a ∣ 1`); `1` is a unit.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem isUnit_test (R : Type u) [CommRing R] :
    (∀ a : R, IsUnit a ↔ ∃ r, a * r = 1) ∧ IsUnit (1 : R) :=
  ⟨fun _ => isUnit_iff_dvd_one.trans ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩,
    isUnit_one⟩

/-- The units of `ℤ` are exactly `1` and `-1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem isUnit_int_iff (n : ℤ) : IsUnit n ↔ n = 1 ∨ n = -1 :=
  Int.isUnit_iff

/-- `nt-def-unit-of-a-ring`, degenerate case: in the zero ring `0` is a unit.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem isUnit_zero_of_subsingleton (R : Type u) [CommRing R] [Subsingleton R] :
    IsUnit (0 : R) :=
  ⟨1, Subsingleton.elim _ _⟩

/-- `nt-def-unit-of-a-ring`: in a nontrivial ring `0` is not a unit.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-unit-of-a-ring. -/
theorem not_isUnit_zero_of_nontrivial (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsUnit (0 : R) :=
  not_isUnit_zero

/-- The unit group `ℤˣ` is `{1, -1}` and has exactly
two elements (`GL₁(ℤ)` is the two-element group).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
See more: Lenstra, *Algorithms in algebraic number theory*, §2.7, unnumbered.
Original citation: Poonen, Rational Points on Varieties.
See more: Wikipedia, Unit (ring theory); Sharifi, Abstract Algebra, Examples 3.3.2(c).
Original citation: Milne, Abelian Varieties.
See more: Sharifi, Abstract Algebra, Examples 3.3.2(c); Wikipedia, Unit (ring theory).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, *Units of ring spectra and Thom spectra*, §1.1.
Catalogue: nt-def-group-of-units-of-a-ring. -/
theorem units_int_test :
    (∀ v : ℤˣ, v = 1 ∨ v = -1) ∧ (1 : ℤˣ) ≠ -1 ∧ Fintype.card ℤˣ = 2 :=
  ⟨Int.units_eq_one_or, by decide, Fintype.card_units_int⟩

/-- For every `n` and every integer `a`, the class of
`a` in `ℤ/nℤ` is in `(ℤ/nℤ)ˣ` iff `gcd(a, n) = 1` (for `n = 0`, `ℤ/0ℤ = ℤ`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-group-of-units-of-a-ring. -/
theorem units_zmod_test (n : ℕ) (a : ℤ) :
    (∃ v : (ZMod n)ˣ, (v : ZMod n) = a) ↔ Int.gcd a n = 1 := by
  change IsUnit (a : ZMod n) ↔ _
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, a = m ∨ a = -m := ⟨a.natAbs, Int.natAbs_eq a⟩
  · rw [Int.cast_natCast, ZMod.isUnit_iff_coprime, Int.gcd_natCast_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff, ZMod.isUnit_iff_coprime, Int.gcd_comm,
      Int.gcd_neg, Int.gcd_natCast_natCast, Nat.gcd_comm]

/-- `nt-def-group-of-units-of-a-ring`, degenerate case: the zero ring has the trivial unit group,
and `(ℤ/1ℤ)ˣ` has exactly one element.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.1, unnumbered.
Catalogue: nt-def-group-of-units-of-a-ring. -/
theorem units_subsingleton (R : Type u) [CommRing R] [Subsingleton R] :
    Subsingleton Rˣ ∧ Fintype.card (ZMod 1)ˣ = 1 :=
  ⟨inferInstance, by decide⟩

end RingUnitsSanity

namespace AliasAgreement.AlgebraD
open Bundle TensorProduct Coalgebra

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-unit-of-a-ring. -/
theorem isUnit_agreement {R : Type*} [CommRing R] (a : R) :
    (IsUnit a ↔ ∃ r, a * r = 1) ∧
      ∀ h : IsUnit a, (∀ r, a * r = 1 → r = ↑h.unit⁻¹) ∧
        (∀ b : R, b /ₚ h.unit = b * ↑h.unit⁻¹) ∧ ∀ b : R, a ∣ b := by
  first
  | exact Aliases.AlgebraD.isUnit_agreement
      (a := a)
  | exact Aliases.AlgebraD.isUnit_agreement
      (a := a) ..
  | (apply Aliases.AlgebraD.isUnit_agreement <;> assumption)

end AliasAgreement.AlgebraD

namespace AliasAgreement.AlgebraI
open scoped TensorProduct

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-trivial-ring. -/
theorem subsingleton_iff_trivial_ring (R : Type*) [Ring R] :
    (Subsingleton R ↔ ∀ a : R, a = 0) ∧ (Subsingleton R ↔ (1 : R) = 0) := by
  first
  | exact Aliases.AlgebraI.subsingleton_iff_trivial_ring
      (R := R)
  | exact Aliases.AlgebraI.subsingleton_iff_trivial_ring
      (R := R) ..
  | (apply Aliases.AlgebraI.subsingleton_iff_trivial_ring <;> assumption)

end AliasAgreement.AlgebraI

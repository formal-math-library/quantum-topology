import Canon.Algebra.Ring.UnitElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for units of a commutative ring

The notion agrees with Mathlib's `IsUnit` and with divisibility of `1`; the inverse is unique;
a unit divides every element; the units of `ℤ` are `1` and `-1`, those of a field are its
non-zero elements; `3` is a unit of `ZMod 10` and `2` is not; `X` is no unit of `ℚ[X]`.
-/

namespace Ring

/-- Agreement with Mathlib's predicate. -/
theorem isUnitElement_iff_isUnit {R : Type*} [CommRing R] (a : R) :
    IsUnitElement a ↔ IsUnit a :=
  ⟨fun ⟨r, hr⟩ => IsUnit.of_mul_eq_one r hr, fun h => h.exists_right_inv⟩

/-- A unit is an element dividing `1`. -/
theorem isUnitElement_iff_dvd_one {R : Type*} [CommRing R] (a : R) :
    IsUnitElement a ↔ a ∣ 1 :=
  ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- The inverse of a unit is unique. -/
theorem inverse_unique {R : Type*} [CommRing R] (a r s : R) (hr : a * r = 1) (hs : a * s = 1) :
    r = s := by
  calc r = r * (a * s) := by rw [hs, mul_one]
    _ = a * r * s := by rw [← mul_assoc, mul_comm r a]
    _ = s := by rw [hr, one_mul]

/-- A unit divides every element of the ring. -/
theorem IsUnitElement.dvd {R : Type*} [CommRing R] {a : R} (h : IsUnitElement a) (b : R) :
    a ∣ b := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r * b, by rw [← mul_assoc, hr, one_mul]⟩

/-- The identity is a unit. -/
theorem isUnitElement_one (R : Type*) [CommRing R] : IsUnitElement (1 : R) :=
  ⟨1, mul_one 1⟩

/-- Zero is a unit only in the ring with one element. -/
theorem isUnitElement_zero_iff (R : Type*) [CommRing R] :
    IsUnitElement (0 : R) ↔ ∀ x : R, x = 0 := by
  constructor
  · rintro ⟨r, hr⟩ x
    rw [zero_mul] at hr
    rw [← mul_one x, ← hr, mul_zero]
  · intro h
    exact ⟨0, by rw [h 1, mul_zero]⟩

/-- A product is a unit exactly when both factors are. -/
theorem isUnitElement_mul_iff {R : Type*} [CommRing R] (a b : R) :
    IsUnitElement (a * b) ↔ IsUnitElement a ∧ IsUnitElement b := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨⟨b * r, by rw [← mul_assoc, hr]⟩, ⟨a * r, by rw [← mul_assoc, mul_comm b a, hr]⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨r * s, by rw [mul_mul_mul_comm, hr, hs, mul_one]⟩

/-- The units of `ℤ` are `1` and `-1`. -/
theorem isUnitElement_int_iff (n : ℤ) : IsUnitElement n ↔ n = 1 ∨ n = -1 := by
  rw [isUnitElement_iff_isUnit, Int.isUnit_iff]

/-- `2` is not a unit of `ℤ`. -/
theorem not_isUnitElement_two_int : ¬ IsUnitElement (2 : ℤ) := by
  rw [isUnitElement_int_iff]
  decide

/-- In a field the units are the non-zero elements. -/
theorem isUnitElement_iff_ne_zero {K : Type*} [Field K] (a : K) : IsUnitElement a ↔ a ≠ 0 := by
  rw [isUnitElement_iff_isUnit, isUnit_iff_ne_zero]

/-- `2` is a unit of `ℚ`, with inverse `1 / 2`. -/
theorem isUnitElement_two_rat : IsUnitElement (2 : ℚ) :=
  ⟨1 / 2, by norm_num⟩

/-- `3` is a unit of `ZMod 10`, with inverse `7`. -/
theorem isUnitElement_three_zmod_ten : IsUnitElement (3 : ZMod 10) :=
  ⟨7, by decide⟩

/-- `2` is not a unit of `ZMod 10`. -/
theorem not_isUnitElement_two_zmod_ten : ¬ IsUnitElement (2 : ZMod 10) := by
  rintro ⟨r, hr⟩
  revert r
  decide

/-- The indeterminate is not a unit of `ℚ[X]`. -/
theorem not_isUnitElement_X : ¬ IsUnitElement (Polynomial.X : Polynomial ℚ) := by
  rw [isUnitElement_iff_isUnit]
  exact Polynomial.not_isUnit_X

end Ring

/-
Tests for slopes in `ℚ ∪ {∞}`.
-/
import Canon.Algebra.Slope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for `Slope.ofPair` and `Slope.ofSegment`

Values (the longitude class `(0, 1)` has slope `0`, the meridian class `(1, 0)` has slope `∞`, the
class `(6, 1)` has slope `6`), the characterisation of the slope of a pair by proportionality, the
fact that every slope is the slope of a coprime pair that is unique up to sign, and the slopes of
segments: horizontal `0`, vertical `∞`, independent of the order of the end points and of
translation; every slope is the slope of the segment from the origin to a primitive lattice
vector, unique up to sign.
-/

namespace Slope

open scoped OnePoint

/-- Value. The pair `(0, 1)`, the class of the longitude, has slope `0`. -/
theorem ofPair_zero_one : ofPair 0 1 = ((0 : ℚ) : OnePoint ℚ) := by
  norm_num [ofPair]

/-- Value. The pair `(1, 0)`, the class of the meridian, has slope `∞`. -/
theorem ofPair_one_zero : ofPair 1 0 = ∞ := by
  norm_num [ofPair]

/-- Value. The pair `(6, 1)` has slope `6`. -/
theorem ofPair_six_one : ofPair 6 1 = ((6 : ℚ) : OnePoint ℚ) := by
  norm_num [ofPair]

/-- Value. The pair `(1, 6)` has slope `1 / 6`, which is not `6`: the order of the entries
matters. -/
theorem ofPair_one_six : ofPair 1 6 = ((1 / 6 : ℚ) : OnePoint ℚ) ∧ ofPair 1 6 ≠ ofPair 6 1 := by
  constructor
  · norm_num [ofPair]
  · norm_num [ofPair]

/-- Value. The pair `(-4, 1)` has slope `-4`. -/
theorem ofPair_neg_four_one : ofPair (-4) 1 = ((-4 : ℚ) : OnePoint ℚ) := by
  norm_num [ofPair]

/-- Value. The pair `(2, 4)` has slope `1 / 2`. -/
theorem ofPair_two_four : ofPair 2 4 = ((1 / 2 : ℚ) : OnePoint ℚ) := by
  norm_num [ofPair]

/-- Value. The pair `(0, 0)` gets the default value `∞`. -/
theorem ofPair_zero_zero : ofPair 0 0 = ∞ := by
  norm_num [ofPair]

/-- Property. The slope of a pair is `∞` exactly when the second entry vanishes. -/
theorem ofPair_eq_infty_iff (a b : ℤ) : ofPair a b = ∞ ↔ b = 0 := by
  unfold ofPair
  split_ifs with h <;> simp [h]

/-- Property. When the second entry is not zero the slope is the quotient of the two entries. -/
theorem ofPair_of_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    ofPair a b = (((a : ℚ) / (b : ℚ) : ℚ) : OnePoint ℚ) := by
  simp [ofPair, hb]

/-- Property. The slope is `0` exactly when the first entry vanishes and the second does not. -/
theorem ofPair_eq_zero_iff (a b : ℤ) : ofPair a b = ((0 : ℚ) : OnePoint ℚ) ↔ a = 0 ∧ b ≠ 0 := by
  unfold ofPair
  by_cases hb : b = 0
  · simp [hb]
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    simp [hb, hb']

/-- Property. A pair and its negative have the same slope. -/
theorem ofPair_neg_neg (a b : ℤ) : ofPair (-a) (-b) = ofPair a b := by
  unfold ofPair
  by_cases hb : b = 0
  · simp [hb]
  · simp [hb, neg_div_neg_eq]

/-- Property. Multiplying both entries by a non-zero integer does not change the slope. -/
theorem ofPair_mul_left (a b c : ℤ) (hc : c ≠ 0) : ofPair (c * a) (c * b) = ofPair a b := by
  unfold ofPair
  by_cases hb : b = 0
  · simp [hb]
  · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    simp [hb, hc, mul_div_mul_left _ _ hc']

/-- Property. Two pairs with non-zero second entries have the same slope exactly when they are
proportional. -/
theorem ofPair_eq_ofPair_iff (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    ofPair a b = ofPair c d ↔ a * d = c * b := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  simp only [ofPair, hb, hd, if_false, OnePoint.coe_eq_coe]
  rw [div_eq_div_iff hb' hd']
  exact_mod_cast Iff.rfl

/-- Property. Every point of `ℚ ∪ {∞}` is the slope of a pair of coprime integers. -/
theorem exists_isCoprime_ofPair_eq (s : OnePoint ℚ) :
    ∃ a b : ℤ, IsCoprime a b ∧ ofPair a b = s := by
  induction s using OnePoint.rec with
  | infty => exact ⟨1, 0, isCoprime_one_left, by simp [ofPair]⟩
  | coe q =>
    refine ⟨q.num, q.den, ?_, ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.2 q.reduced
    · have : ((q.den : ℤ)) ≠ 0 := by exact_mod_cast q.den_ne_zero
      simp [ofPair, Rat.num_div_den]

/-- Property. Two coprime pairs have the same slope exactly when they agree up to a common sign:
a slope is the same thing as a primitive class of `ℤ × ℤ` up to sign. -/
theorem ofPair_eq_ofPair_iff_of_isCoprime (a b c d : ℤ) (hab : IsCoprime a b)
    (hcd : IsCoprime c d) :
    ofPair a b = ofPair c d ↔ (a = c ∧ b = d) ∨ (a = -c ∧ b = -d) := by
  constructor
  · intro h
    by_cases hb : b = 0
    · have hd : d = 0 := by
        rw [← ofPair_eq_infty_iff c d, ← h, ofPair_eq_infty_iff]
        exact hb
      subst hb hd
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have hc : IsUnit c := isCoprime_zero_right.1 hcd
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> rcases Int.isUnit_iff.1 hc with rfl | rfl <;>
        simp
    · have hd : d ≠ 0 := by
        intro hd
        apply hb
        rw [← ofPair_eq_infty_iff a b, h, ofPair_eq_infty_iff]
        exact hd
      have hprop : a * d = c * b := (ofPair_eq_ofPair_iff a b c d hb hd).1 h
      have h1 : b ∣ d := by
        have : b ∣ a * d := ⟨c, by rw [hprop]; ring⟩
        exact hab.symm.dvd_of_dvd_mul_left this
      have h2 : d ∣ b := by
        have : d ∣ c * b := ⟨a, by rw [← hprop]; ring⟩
        exact hcd.symm.dvd_of_dvd_mul_left this
      rcases Int.natAbs_eq_natAbs_iff.1 (Int.natAbs_eq_of_dvd_dvd h1 h2) with hbd | hbd
      · left
        subst hbd
        exact ⟨mul_right_cancel₀ hb hprop, rfl⟩
      · right
        refine ⟨?_, hbd⟩
        have : a * d = (-c) * d := by rw [hprop, hbd]; ring
        exact mul_right_cancel₀ hd this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ofPair_neg_neg c d

/-- Value. The segment from `(0, 0)` to `(1, 6)` has slope `6`. -/
theorem ofSegment_zero_one_six : ofSegment (0, 0) (1, 6) = ((6 : ℚ) : OnePoint ℚ) := by
  norm_num [ofSegment, ofPair]

/-- Value. The segment from `(0, 4)` to `(1, 8)` has slope `4`. -/
theorem ofSegment_rising : ofSegment (0, 4) (1, 8) = ((4 : ℚ) : OnePoint ℚ) := by
  norm_num [ofSegment, ofPair]

/-- Value. The segment from `(0, 4)` to `(1, 0)` has slope `-4`. -/
theorem ofSegment_falling : ofSegment (0, 4) (1, 0) = ((-4 : ℚ) : OnePoint ℚ) := by
  norm_num [ofSegment, ofPair]

/-- Value. A horizontal segment has slope `0`. -/
theorem ofSegment_horizontal : ofSegment (0, 0) (1, 0) = ((0 : ℚ) : OnePoint ℚ) := by
  norm_num [ofSegment, ofPair]

/-- Value. A vertical segment has slope `∞`. -/
theorem ofSegment_vertical : ofSegment (0, 0) (0, 1) = ∞ := by
  norm_num [ofSegment, ofPair]

/-- Property. The slope of a segment is `∞` exactly when its end points have the same first
coordinate. -/
theorem ofSegment_eq_infty_iff (u v : ℤ × ℤ) : ofSegment u v = ∞ ↔ u.1 = v.1 := by
  unfold ofSegment
  rw [ofPair_eq_infty_iff, sub_eq_zero]
  exact eq_comm

/-- Property. For end points with different first coordinates the slope is the quotient of the
increments of the second and of the first coordinate. -/
theorem ofSegment_of_ne (u v : ℤ × ℤ) (h : u.1 ≠ v.1) :
    ofSegment u v = ((((v.2 - u.2 : ℤ) : ℚ) / ((v.1 - u.1 : ℤ) : ℚ) : ℚ) : OnePoint ℚ) := by
  unfold ofSegment
  exact ofPair_of_ne_zero _ _ (sub_ne_zero.2 (Ne.symm h))

/-- Property. The slope of a segment does not depend on the order of its end points. -/
theorem ofSegment_comm (u v : ℤ × ℤ) : ofSegment u v = ofSegment v u := by
  unfold ofSegment
  rw [← ofPair_neg_neg]
  congr 1 <;> ring

/-- Property. Translating a segment does not change its slope. -/
theorem ofSegment_add_right (u v w : ℤ × ℤ) : ofSegment (u + w) (v + w) = ofSegment u v := by
  unfold ofSegment
  congr 1 <;> simp

/-- Property. The segment from the origin to a lattice point `(b, a)` has the slope of the pair
`(a, b)`: the first entry of a pair is the vertical increment. -/
theorem ofSegment_zero (a b : ℤ) : ofSegment (0, 0) (b, a) = ofPair a b := by
  simp [ofSegment]

/-- Property. Every point of `ℚ ∪ {∞}` is the slope of the segment from the origin to a lattice
point with coprime coordinates. -/
theorem exists_isCoprime_ofSegment_zero_eq (s : OnePoint ℚ) :
    ∃ a b : ℤ, IsCoprime a b ∧ ofSegment (0, 0) (b, a) = s := by
  obtain ⟨a, b, hab, h⟩ := exists_isCoprime_ofPair_eq s
  exact ⟨a, b, hab, (ofSegment_zero a b).trans h⟩

/-- Property. The segments from the origin to two lattice points with coprime coordinates have
the same slope exactly when the points agree up to sign: a slope is the same thing as a primitive
lattice vector up to sign, the vector `(b, a)` standing for the slope `a / b`. -/
theorem ofSegment_zero_eq_ofSegment_zero_iff_of_isCoprime (a b c d : ℤ) (hab : IsCoprime a b)
    (hcd : IsCoprime c d) :
    ofSegment (0, 0) (b, a) = ofSegment (0, 0) (d, c) ↔ (a = c ∧ b = d) ∨ (a = -c ∧ b = -d) := by
  rw [ofSegment_zero, ofSegment_zero]
  exact ofPair_eq_ofPair_iff_of_isCoprime a b c d hab hcd

/-- Property. A segment has the slope of the segment from the origin to the difference of its end
points. -/
theorem ofSegment_eq_ofSegment_zero (u v : ℤ × ℤ) :
    ofSegment u v = ofSegment (0, 0) (v.1 - u.1, v.2 - u.2) := by
  simp [ofSegment]

end Slope

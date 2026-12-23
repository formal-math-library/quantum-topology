import Canon.ChordDiagram.UnitCounit
import Canon.Lemmas.ChordDiagram.UnitCounit
import Mathlib.Data.Real.Basic

/-!
# Tests for the unit and the counit of the algebra of chord diagrams

The pair `ChordDiagram.Space.unitCounit R = (ι, ε)` is tested against what Chmutov, Duzhin and
Mostovoy say of the unit and the counit of the bialgebra of chord diagrams (p. 109):

* `ι x` is `x` times the diagram without chords, which is the unit element of the algebra whose
  product is the connected sum, so `ι` is the structure map of this algebra; its range is the part
  of degree zero, and the diagram with one chord is not in it;
* `ε` returns the coefficient of the diagram without chords (`counit_mk`), is `1` at the unit
  element and `0` at the diagram with one chord and at the diagram with two crossing chords,
  vanishes on the parts of positive degree, which span its kernel, and is the only functional with
  these values (`counit_unique`);
* `ε (ι x) = x`, the space is the direct sum of the range of `ι` and the kernel of `ε`, and `ε`
  is multiplicative, as a counit of a bialgebra has to be.
-/

namespace ChordDiagram
namespace UnitCounitSanity

/-- The chord diagram without chords, given by the empty word. -/
abbrev empty : OnCircles 1 := OnCircles.mk ![[]] (by decide)

/-- The chord diagram with one chord. -/
abbrev theta : OnCircles 1 := OnCircles.mk ![[0, 0]] (by decide)

/-- The chord diagram with two crossing chords. -/
abbrev cross : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 1]] (by decide)

/-- The class of the diagram without chords is the unit element of the algebra of chord
diagrams. -/
theorem of_empty (R : Type*) [CommRing R] : Space.of R empty = 1 := by
  rw [Space.one_eq_of, ← (OnCircles.order_eq_zero_iff_eq_mk_empty empty).mp (by decide)]

/-! ### The unit -/

/-- The unit sends `x` to `x` times the class of the diagram without chords. -/
theorem unit_apply (R : Type*) [CommRing R] (x : R) :
    (Space.unitCounit R).1 x = x • Space.of R empty := by
  rw [of_empty]
  exact Space.unitCounit_fst_apply_eq_smul_one R x

/-- Value: the unit sends `3` to three times the class of the diagram without chords. -/
theorem unit_three : (Space.unitCounit ℝ).1 3 = (3 : ℝ) • Space.of ℝ empty :=
  unit_apply ℝ 3

/-- Link: the unit is the structure map of the algebra of chord diagrams, whose product is the
connected sum. -/
theorem unit_eq_algebraMap (R : Type*) [CommRing R] (x : R) :
    (Space.unitCounit R).1 x = algebraMap R (Space R 1) x :=
  Space.unitCounit_fst_eq_algebraMap R x

/-- The unit sends `1` to the unit element of the algebra. -/
theorem unit_one (R : Type*) [CommRing R] : (Space.unitCounit R).1 1 = 1 :=
  Space.unitCounit_fst_one R

/-- Unit law: the connected sum with `ι x` is the multiplication by `x`. -/
theorem unit_connectedSum (R : Type*) [CommRing R] (x : R) (a : Space R 1) :
    Space.connectedSum 0 ((Space.unitCounit R).1 x) a = x • a :=
  Space.unitCounit_fst_mul R x a

/-- The range of the unit is the part of degree zero of the space of chord diagrams: the part of
degree zero is spanned by the diagram without chords. -/
theorem range_unit (R : Type*) [CommRing R] :
    LinearMap.range (Space.unitCounit R).1 = Space.degree R 1 0 :=
  Space.range_unitCounit_fst R

/-- The unit is injective. -/
theorem unit_injective (R : Type*) [CommRing R] : Function.Injective (Space.unitCounit R).1 :=
  Function.LeftInverse.injective (Space.unitCounit_snd_fst R)

/-- The unit is not surjective: the class of the diagram with one chord is not a multiple of the
diagram without chords. -/
theorem of_theta_not_mem_range_unit :
    Space.of ℝ theta ∉ LinearMap.range (Space.unitCounit ℝ).1 := by
  rintro ⟨x, hx⟩
  have h := congrArg (Space.orderCount ℝ 1 1) hx
  rw [Space.unitCounit_fst_apply, map_smul, Space.orderCount_of, Space.orderCount_of,
    if_neg (by rw [OnCircles.order_mk_empty]; decide), if_pos (by decide), smul_zero] at h
  exact zero_ne_one h

/-! ### The counit -/

/-- The counit is `1` at the class of a diagram without chords and `0` at the class of a diagram
with at least one chord. -/
theorem counit_of (R : Type*) [CommRing R] (D : OnCircles 1) :
    (Space.unitCounit R).2 (Space.of R D) = if D.order = 0 then 1 else 0 :=
  Space.unitCounit_snd_of R D

/-- The counit returns the coefficient of the diagram without chords of a combination of
diagrams. -/
theorem counit_mk (R : Type*) [CommRing R] (x : OnCircles 1 →₀ R) :
    (Space.unitCounit R).2 (Submodule.Quotient.mk x) = x empty := by
  rw [Space.unitCounit_snd_mk, ← (OnCircles.order_eq_zero_iff_eq_mk_empty empty).mp (by decide)]

/-- Value: the counit is `1` at the diagram without chords. -/
theorem counit_of_empty : (Space.unitCounit ℝ).2 (Space.of ℝ empty) = 1 := by
  rw [Space.unitCounit_snd_of, if_pos (by decide)]

/-- Value: the counit is `0` at the diagram with one chord. -/
theorem counit_of_theta : (Space.unitCounit ℝ).2 (Space.of ℝ theta) = 0 := by
  rw [Space.unitCounit_snd_of, if_neg (by decide)]

/-- Value: the counit is `0` at the diagram with two crossing chords. -/
theorem counit_of_cross : (Space.unitCounit ℝ).2 (Space.of ℝ cross) = 0 := by
  rw [Space.unitCounit_snd_of, if_neg (by decide)]

/-- Value: the counit of `3` times the diagram without chords plus `5` times the diagram with one
chord plus `7` times the diagram with two crossing chords is `3`. -/
theorem counit_value :
    (Space.unitCounit ℝ).2
      ((3 : ℝ) • Space.of ℝ empty + (5 : ℝ) • Space.of ℝ theta + (7 : ℝ) • Space.of ℝ cross)
      = 3 := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, counit_of_empty, counit_of_theta,
    counit_of_cross]
  norm_num

/-- The counit is `1` at the unit element of the algebra. -/
theorem counit_one (R : Type*) [CommRing R] : (Space.unitCounit R).2 1 = 1 :=
  Space.unitCounit_snd_one R

/-- The counit is a left inverse of the unit. -/
theorem counit_unit (R : Type*) [CommRing R] (x : R) :
    (Space.unitCounit R).2 ((Space.unitCounit R).1 x) = x :=
  Space.unitCounit_snd_fst R x

/-- Value: the counit of the image of `2` under the unit is `2`. -/
theorem counit_unit_two : (Space.unitCounit ℝ).2 ((Space.unitCounit ℝ).1 2) = 2 :=
  Space.unitCounit_snd_fst ℝ 2

/-- The counit vanishes on the part of degree `n` for every `n ≥ 1`. -/
theorem counit_eq_zero_of_mem_degree (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {a : Space R 1} (ha : a ∈ Space.degree R 1 n) : (Space.unitCounit R).2 a = 0 :=
  Space.unitCounit_snd_eq_zero_of_mem_degree R (Nat.one_le_iff_ne_zero.mp hn) ha

/-- The formula of the source: the counit sends `x` times the diagram without chords plus a
combination of elements of positive degrees to `x`. -/
theorem counit_unit_add (R : Type*) [CommRing R] (x : R) {a : Space R 1}
    (ha : a ∈ ⨆ (n : ℕ) (_ : n ≠ 0), Space.degree R 1 n) :
    (Space.unitCounit R).2 (x • Space.of R empty + a) = x := by
  rw [← unit_apply]
  exact Space.unitCounit_snd_fst_add R x ha

/-- The kernel of the counit is spanned by the parts of positive degree. -/
theorem ker_counit (R : Type*) [CommRing R] :
    LinearMap.ker (Space.unitCounit R).2 = ⨆ (n : ℕ) (_ : n ≠ 0), Space.degree R 1 n :=
  Space.ker_unitCounit_snd R

/-- The space of chord diagrams is the direct sum of the multiples of the diagram without chords
and the kernel of the counit. -/
theorem isCompl_range_unit_ker_counit (R : Type*) [CommRing R] :
    IsCompl (LinearMap.range (Space.unitCounit R).1) (LinearMap.ker (Space.unitCounit R).2) :=
  Space.isCompl_range_fst_ker_snd R

/-- The counit is multiplicative for the connected sum, the product of the algebra of chord
diagrams. -/
theorem counit_connectedSum (R : Type*) [CommRing R] (a b : Space R 1) :
    (Space.unitCounit R).2 (Space.connectedSum 0 a b)
      = (Space.unitCounit R).2 a * (Space.unitCounit R).2 b :=
  Space.unitCounit_snd_mul R a b

/-- The counit is not zero. -/
theorem counit_ne_zero : (Space.unitCounit ℝ).2 ≠ 0 := by
  intro h
  have h1 := counit_of_empty
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The counit is the only linear functional that is `1` at the unit element and `0` at the
diagrams with at least one chord. -/
theorem counit_unique (R : Type*) [CommRing R] (φ : Space R 1 →ₗ[R] R) (h1 : φ 1 = 1)
    (h0 : ∀ D : OnCircles 1, D.order ≠ 0 → φ (Space.of R D) = 0) :
    φ = (Space.unitCounit R).2 :=
  Space.eq_unitCounit_snd R h1 h0

/-- Link: the counit is the functional of the lemma library that counts the diagrams without
chords. -/
theorem counit_eq_orderCount (R : Type*) [CommRing R] :
    (Space.unitCounit R).2 = Space.orderCount R 1 0 :=
  Space.unitCounit_snd_eq_orderCount R

end UnitCounitSanity
end ChordDiagram

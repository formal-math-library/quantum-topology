import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Cross ratios of vectors of the plane

The cross ratio of four points of the projective line, given by nonzero vectors of `F × F`, its
behaviour under permutations of the points, and the five-term relation for a function of it.

## Main definitions and results

* `CrossRatioCocycle.ratio`, `CrossRatioCocycle.Distinct`, `CrossRatioCocycle.FiveTermZero`
* `CrossRatioCocycle.one_sub_ratio`
-/

noncomputable section

namespace CrossRatioCocycle

variable {F : Type*} [Field F] {A : Type*} [AddCommGroup A]

/-- The determinant of two vectors of the plane. -/
def area (u v : F × F) : F :=
  u.1 * v.2 - u.2 * v.1

/-- The determinant is antisymmetric. -/
theorem area_swap (u v : F × F) : area u v = -area v u := by
  simp only [area]; ring

/-- The cross ratio `(d - a) (c - b) / ((d - b) (c - a))` of four points. -/
def ratio (a b c d : F × F) : F :=
  area a d * area b c / (area b d * area a c)

/-- The cross ratio of four points does not change when they are rescaled. -/
theorem ratio_smul (a b c d : F × F) {r s t u : F} (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : u ≠ 0) : ratio (r • a) (s • b) (t • c) (u • d) = ratio a b c d := by
  have h : ∀ (r s : F) (x y : F × F), area (r • x) (s • y) = r * s * area x y := fun r s x y => by
    simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp only [ratio, h]
  rw [show r * u * area a d * (s * t * area b c) = r * s * t * u * (area a d * area b c) by ring,
    show s * u * area b d * (r * t * area a c) = r * s * t * u * (area b d * area a c) by ring,
    mul_div_mul_left _ _ (by simp [hr, hs, ht, hu])]

/-- Four points that are pairwise distinct. -/
def Distinct (a b c d : F × F) : Prop :=
  area a b ≠ 0 ∧ area a c ≠ 0 ∧ area a d ≠ 0 ∧ area b c ≠ 0 ∧ area b d ≠ 0 ∧ area c d ≠ 0

/-- Exchanging the first two points inverts the cross ratio. -/
theorem ratio_swap01 (a b c d : F × F) : ratio b a c d = (ratio a b c d)⁻¹ := by
  simp only [ratio, inv_div]

/-- Exchanging the last two points inverts the cross ratio. -/
theorem ratio_swap23 (a b c d : F × F) : ratio a b d c = (ratio a b c d)⁻¹ := by
  simp only [ratio, inv_div]
  ring

/-- One minus the cross ratio. -/
theorem one_sub_ratio {a b c d : F × F} (h : Distinct a b c d) :
    1 - ratio a b c d = area a b * area c d / (area b d * area a c) := by
  obtain ⟨-, h02, -, -, h13, -⟩ := h
  rw [ratio, one_sub_div (mul_ne_zero h13 h02)]
  congr 1
  simp only [area]
  ring

/-- The cross ratio of distinct points is not zero. -/
theorem ratio_ne_zero {a b c d : F × F} (h : Distinct a b c d) : ratio a b c d ≠ 0 :=
  div_ne_zero (mul_ne_zero h.2.2.1 h.2.2.2.1) (mul_ne_zero h.2.2.2.2.1 h.2.1)

/-- The cross ratio of distinct points is not one. -/
theorem ratio_ne_one {a b c d : F × F} (h : Distinct a b c d) : ratio a b c d ≠ 1 := by
  intro h1
  have := one_sub_ratio h
  rw [h1, sub_self] at this
  exact div_ne_zero (mul_ne_zero h.1 h.2.2.2.2.2) (mul_ne_zero h.2.2.2.2.1 h.2.1) this.symm

/-- Exchanging the middle points sends the cross ratio `z` to `z / (z - 1)`. -/
theorem ratio_swap12 {a b c d : F × F} (h : Distinct a b c d) :
    ratio a c b d = ratio a b c d / (ratio a b c d - 1) := by
  rw [← neg_sub (1 : F), one_sub_ratio h, ratio, ratio, area_swap c b, mul_comm (area c d),
    div_neg, div_div_div_cancel_right₀ (mul_ne_zero h.2.2.2.2.1 h.2.1)]
  ring

/-- The vanishing of the alternating sum over five distinct points. -/
def FiveTermZero (f : F → A) : Prop :=
  ∀ a b c d e : F × F, Distinct a b c d → Distinct a b c e → area d e ≠ 0 →
    f (ratio b c d e) - f (ratio a c d e) + f (ratio a b d e) - f (ratio a b c e) +
      f (ratio a b c d) = 0

end CrossRatioCocycle

end

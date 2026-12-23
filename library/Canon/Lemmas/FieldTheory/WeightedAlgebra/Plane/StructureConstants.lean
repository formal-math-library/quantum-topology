/-
A graded commutative algebra of dimension twelve over the complex numbers.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# The structure constants of the algebra with inner translations

The algebra has twelve basis elements over the complex numbers, written by their 24 real
components: component `2 * b + ε` is the basis element `b` times the power `ε` of the imaginary
unit.  Each basis element has a degree and a weight.

## Main definitions

* `BVTheory.InnerTranslations.structConst`: the structure constants of the algebra.
* `BVTheory.InnerTranslations.linearConst`: the products with the elements of the coordinates.

## Main results

* `BVTheory.InnerTranslations.structConst_comm`: the product is graded commutative.
* `BVTheory.InnerTranslations.sum_structConst_assoc`: it is associative.
-/

namespace BVTheory.InnerTranslations

/-- The products of the basis elements: `0`, or `k + 1` for the element `k` and `-(k + 1)` for its
negative. -/
def table : Fin 12 → Fin 12 → ℤ :=
  ![![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], ![2, 0, 4, 0, 0, 0, 0, 0, 10, 0, 12, 0],
    ![3, -4, 0, 0, 6, 0, 8, 0, 11, -12, 0, 0], ![4, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0],
    ![5, 0, -6, 0, 0, 0, 10, 12, 0, 0, 0, 0], ![6, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0],
    ![7, 0, -8, 0, -10, -12, 0, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0],
    ![9, -10, -11, 12, 0, 0, 0, 0, 0, 0, 0, 0], ![10, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![11, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The basis element of a component. -/
def element (b : Fin 24) : Fin 12 := ⟨b / 2, by omega⟩

/-- The degree of a component. -/
def degree (b : Fin 24) : ℤ := ![0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 3] (element b)

/-- The weight of a component. -/
def weight (b : Fin 24) : ℤ := ![-1, -1, -1, -1, 0, 0, 1, 1, 2, 2, 2, 2] (element b)

/-- The sign of the product of two components, or zero. -/
def mulSign (b c : Fin 24) : ℤ :=
  (table (element b) (element c)).sign * if b.val % 2 = 1 ∧ c.val % 2 = 1 then -1 else 1

/-- The component that is the product of two components up to sign. -/
def mulIndex (b c : Fin 24) : Fin 24 :=
  Fin.ofNat 24 (2 * ((table (element b) (element c)).natAbs - 1) + (b.val + c.val) % 2)

/-- The coefficient of the component `a` in the product of `b` and `c`. -/
def structConst (b c a : Fin 24) : ℤ := if mulIndex b c = a then mulSign b c else 0

/-- The coefficient of the component `a` in the product of `b` with the element of the coordinate
`i`: `t - i s` or `s` for the first elements `t`, `s` of degree one. -/
def linearConst (i : Fin 2) (b a : Fin 24) : ℤ :=
  ![structConst 2 b a - structConst 5 b a, structConst 4 b a] i

/-- The sum over the components of a product. -/
theorem sum_structConst (b c : Fin 24) (f : Fin 24 → ℤ) :
    ∑ g, structConst b c g * f g = mulSign b c * f (mulIndex b c) := by
  rw [Finset.sum_eq_single (mulIndex b c)]
  · simp [structConst]
  · intro g _ hg
    simp [structConst, hg.symm]
  · simp

/-- The product of two components is graded commutative. -/
theorem mulSign_comm : ∀ b c,
    mulSign c b = (if Even (degree b * degree c) then 1 else -1) * mulSign b c ∧
      mulIndex c b = mulIndex b c := by
  decide +kernel

/-- **The product is graded commutative.** -/
theorem structConst_comm (b c a : Fin 24) :
    structConst c b a = (if Even (degree b * degree c) then 1 else -1) * structConst b c a := by
  obtain ⟨h1, h2⟩ := mulSign_comm b c
  rw [structConst, structConst, h1, h2, mul_ite_zero]

/-- The product of two basis elements, up to sign. -/
def mulElement (e f : Fin 12) : Fin 12 := Fin.ofNat 12 ((table e f).natAbs - 1)

/-- The products of three basis elements. -/
theorem table_assoc : ∀ e f g, (table e f).sign * table (mulElement e f) g =
    (table f g).sign * table e (mulElement f g) := by
  decide +kernel

/-- The basis element of a product, and the power of the imaginary unit. -/
theorem element_mulIndex : ∀ b c, element (mulIndex b c) = mulElement (element b) (element c) ∧
    (mulIndex b c).val % 2 = (b.val + c.val) % 2 := by
  decide +kernel

/-- The product of three components, associated in two ways. -/
theorem structConst_assoc (b c d a : Fin 24) : mulSign b c * structConst (mulIndex b c) d a =
    mulSign c d * structConst b (mulIndex c d) a := by
  obtain ⟨h1, h2⟩ := element_mulIndex b c
  obtain ⟨h3, h4⟩ := element_mulIndex c d
  have h := table_assoc (element b) (element c) (element d)
  rw [← h1, ← h3] at h
  have hu : (if b.val % 2 = 1 ∧ c.val % 2 = 1 then -1 else 1 : ℤ) *
      (if (mulIndex b c).val % 2 = 1 ∧ d.val % 2 = 1 then -1 else 1) =
        (if c.val % 2 = 1 ∧ d.val % 2 = 1 then -1 else 1) *
          if b.val % 2 = 1 ∧ (mulIndex c d).val % 2 = 1 then -1 else 1 := by
    rw [h2, h4, Nat.add_mod, Nat.add_mod c.val]
    rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;>
        rcases Nat.mod_two_eq_zero_or_one d.val with hd | hd <;> simp [hb, hc, hd]
  have hs := congrArg Int.sign h
  have hi : mulSign b c * mulSign (mulIndex b c) d =
      mulSign c d * mulSign b (mulIndex c d) := by
    rw [Int.sign_mul, Int.sign_mul, Int.sign_sign, Int.sign_sign] at hs
    simp only [mulSign]
    linear_combination hs * ((if b.val % 2 = 1 ∧ c.val % 2 = 1 then -1 else 1 : ℤ) *
      (if (mulIndex b c).val % 2 = 1 ∧ d.val % 2 = 1 then -1 else 1)) +
        (table (element c) (element d)).sign *
          (table (element b) (element (mulIndex c d))).sign * hu
  simp only [structConst, mul_ite, mul_zero, ← hi]
  by_cases h0 : mulSign b c * mulSign (mulIndex b c) d = 0
  · simp only [h0, ite_self]
  have hn {x y : Fin 24} (hxy : mulSign x y ≠ 0) :
      (table (element x) (element y)).sign.natAbs = 1 :=
    Int.natAbs_sign_of_ne_zero fun h => hxy (by simp [mulSign, h])
  have ht := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, hn (left_ne_zero_of_mul h0),
    hn (left_ne_zero_of_mul (hi ▸ h0)), one_mul, one_mul] at ht
  have : mulIndex (mulIndex b c) d = mulIndex b (mulIndex c d) := by
    unfold mulIndex at ht h2 h4 ⊢
    rw [ht]
    exact congrArg _ (congrArg _ (by omega))
  rw [this]

/-- **The product is associative.** -/
theorem sum_structConst_assoc (b c d a : Fin 24) : ∑ g, structConst b c g * structConst g d a =
    ∑ g, structConst c d g * structConst b g a :=
  (sum_structConst b c fun g => structConst g d a).trans
    ((structConst_assoc b c d a).trans (sum_structConst c d fun g => structConst b g a).symm)

end BVTheory.InnerTranslations

/-
Tensor products without an associator or without unitors, for the tests and counter-proofs of
associators and unitors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.Bicategory.OrdDeloopCells

/-!
# A tensor product that is associative only laxly

The natural numbers with the sum `a ⊕ b = a + 2 * b` form a preordered magma whose sum is
monotone and satisfies `(a ⊕ b) ⊕ c ≤ a ⊕ (b ⊕ c)`, with equality only for `c = 0`. On the
bicategory `OrdDeloop SkewNat A` the two threefold tensor products are therefore related by a
strong transformation from the left bracketing to the right one, and by none in the other
direction.

For this sum `0` is a right unit and not a left unit: `a ⊕ 0 = a` and `0 ⊕ a = 2 * a`. For the
sum `a ⊕ b = a / 2 + b` of `HalfNat`, `0` is a left unit, `0 ⊕ b = b`, and a right unit only
laxly, `a ⊕ 0 = a / 2 ≤ a`.

* `SkewNat`: the natural numbers with the sum `a + 2 * b`.
* `OrdDeloop.skewAssocTrans A`: the transformation `(a ⊕ b) ⊕ c ⟶ a ⊕ (b ⊕ c)`.
* `OrdDeloop.not_skew_le`: there is no 1-cell `0 ⊕ (0 ⊕ 1) ⟶ (0 ⊕ 0) ⊕ 1`.
* `OrdDeloop.skewRightUnitor A`, `OrdDeloop.not_skew_unit_le`: `0` is a right unit of
  `SkewNat` and not a left unit.
* `HalfNat`: the natural numbers with the sum `a / 2 + b`.
* `OrdDeloop.halfLeftUnitor A`, `OrdDeloop.halfRightTrans A`, `OrdDeloop.not_half_unit_le`: `0` is
  a left unit of `HalfNat` and a right unit only laxly.
-/

universe w

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The natural numbers with the sum `a + 2 * b`, which is monotone and not associative. -/
@[ext] structure SkewNat : Type where
  /-- The natural number. -/
  n : ℕ

namespace SkewNat

/-- The order of `SkewNat` is the order of the natural numbers. -/
instance : Preorder SkewNat := Preorder.lift n

/-- The sum of `SkewNat` is `a + 2 * b`. -/
instance : Add SkewNat := ⟨fun a b => ⟨a.n + 2 * b.n⟩⟩

/-- The natural number of a sum in `SkewNat` is `a.n + 2 * b.n`. -/
@[simp] theorem add_n (a b : SkewNat) : (a + b).n = a.n + 2 * b.n := rfl

/-- Two elements of `SkewNat` are compared by their natural numbers. -/
theorem le_iff {a b : SkewNat} : a ≤ b ↔ a.n ≤ b.n := Iff.rfl

/-- The sum of `SkewNat` is monotone in its second argument. -/
instance : AddLeftMono SkewNat :=
  ⟨fun a b c h => le_iff.mpr (by have := le_iff.mp h; simp only [add_n]; omega)⟩

/-- The sum of `SkewNat` is monotone in its first argument. -/
instance : AddRightMono SkewNat :=
  ⟨fun a b c h => le_iff.mpr (by
    have := le_iff.mp h; show b.n + 2 * a.n ≤ c.n + 2 * a.n; omega)⟩

end SkewNat

/-- The natural numbers with the sum `a / 2 + b`, which is monotone; `0` is a left unit for it
and not a right unit. -/
@[ext] structure HalfNat : Type where
  /-- The natural number. -/
  n : ℕ

namespace HalfNat

/-- The order of `HalfNat` is the order of the natural numbers. -/
instance : Preorder HalfNat := Preorder.lift n

/-- The sum of `HalfNat` is `a / 2 + b`. -/
instance : Add HalfNat := ⟨fun a b => ⟨a.n / 2 + b.n⟩⟩

/-- The natural number of a sum in `HalfNat` is `a.n / 2 + b.n`. -/
@[simp] theorem add_n (a b : HalfNat) : (a + b).n = a.n / 2 + b.n := rfl

/-- Two elements of `HalfNat` are compared by their natural numbers. -/
theorem le_iff {a b : HalfNat} : a ≤ b ↔ a.n ≤ b.n := Iff.rfl

/-- The sum of `HalfNat` is monotone in its second argument. -/
instance : AddLeftMono HalfNat :=
  ⟨fun a b c h => le_iff.mpr (by have := le_iff.mp h; simp only [add_n]; omega)⟩

/-- The sum of `HalfNat` is monotone in its first argument. -/
instance : AddRightMono HalfNat :=
  ⟨fun a b c h => le_iff.mpr (by
    have := le_iff.mp h; show b.n / 2 + a.n ≤ c.n / 2 + a.n; omega)⟩

end HalfNat

namespace OrdDeloop

variable (A : Type w) [AddCommGroup A]

/-- The strong transformation from `(a ⊕ b) ⊕ c` to `a ⊕ (b ⊕ c)` for the sum `a + 2 * b` of
`SkewNat`: its components are the 1-cells of the inequalities
`a + 2 * b + 2 * c ≤ a + 2 * (b + 2 * c)` and its naturality 2-cells are `0`. -/
def skewAssocTrans :
    tensorLeftAssoc (tensor SkewNat A) ⟶ tensorRightAssoc (tensor SkewNat A) :=
  transOfLE
    (fun X => SkewNat.le_iff.mpr (by
      show X.1.1.pt.n + 2 * X.1.2.pt.n + 2 * X.2.pt.n ≤
        X.1.1.pt.n + 2 * (X.1.2.pt.n + 2 * X.2.pt.n)
      omega))
    (fun η => add_assoc (val A η.1.1) (val A η.1.2) (val A η.2))
    (fun _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp)
    fun _ _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp

/-- For the sum `a + 2 * b` of `SkewNat`, the object `0 ⊕ (0 ⊕ 1) = 4` is not below
`(0 ⊕ 0) ⊕ 1 = 2`: no 1-cell goes from the right bracketing to the left one. -/
theorem not_skew_le :
    ¬ ((tensorRightAssoc (tensor SkewNat A)).obj ((⟨⟨0⟩⟩, ⟨⟨0⟩⟩), ⟨⟨1⟩⟩)).pt ≤
      ((tensorLeftAssoc (tensor SkewNat A)).obj ((⟨⟨0⟩⟩, ⟨⟨0⟩⟩), ⟨⟨1⟩⟩)).pt := by
  intro h
  have h' : (0 + 2 * (0 + 2 * 1) : ℕ) ≤ 0 + 2 * 0 + 2 * 1 := SkewNat.le_iff.mp h
  omega

/-- For the sum `a + 2 * b` of `SkewNat` the object `0` is a right unit: the adjoint equivalence
from `a ⊕ 0` to `a`, with naturality 2-cells `0`. -/
def skewRightUnitor :
    Bicategory.Equivalence
      ((Prod.sectL (OrdDeloop SkewNat A) (⟨⟨0⟩⟩ : OrdDeloop SkewNat A)).toPseudofunctor.comp
        (tensor SkewNat A))
      (Pseudofunctor.id (OrdDeloop SkewNat A)) :=
  equivOfEq _ _ (fun X => OrdDeloop.ext (SkewNat.ext (by
      show X.pt.n + 2 * 0 = X.pt.n
      omega)))
    (fun η => add_zero (val A η))
    (fun _ => by
      show ((0 : A) + 0) + 0 = 0
      simp)
    fun _ _ => by
      show ((0 : A) + 0) + 0 = 0
      simp

/-- For the sum `a + 2 * b` of `SkewNat` the object `0` is not a left unit: `0 ⊕ 1 = 2` is not
below `1`. -/
theorem not_skew_unit_le :
    ¬ (((Prod.sectR (⟨⟨0⟩⟩ : OrdDeloop SkewNat A) (OrdDeloop SkewNat A)).toPseudofunctor.comp
        (tensor SkewNat A)).obj ⟨⟨1⟩⟩).pt ≤ (⟨⟨1⟩⟩ : OrdDeloop SkewNat A).pt := by
  intro h
  have h' : (0 + 2 * 1 : ℕ) ≤ 1 := SkewNat.le_iff.mp h
  omega

/-- For the sum `a / 2 + b` of `HalfNat` the object `0` is a left unit: the adjoint equivalence
from `0 ⊕ a` to `a`, with naturality 2-cells `0`. -/
def halfLeftUnitor :
    Bicategory.Equivalence
      ((Prod.sectR (⟨⟨0⟩⟩ : OrdDeloop HalfNat A) (OrdDeloop HalfNat A)).toPseudofunctor.comp
        (tensor HalfNat A))
      (Pseudofunctor.id (OrdDeloop HalfNat A)) :=
  equivOfEq _ _ (fun X => OrdDeloop.ext (HalfNat.ext (by
      show 0 / 2 + X.pt.n = X.pt.n
      omega)))
    (fun η => zero_add (val A η))
    (fun _ => by
      show ((0 : A) + 0) + 0 = 0
      simp)
    fun _ _ => by
      show ((0 : A) + 0) + 0 = 0
      simp

/-- For the sum `a / 2 + b` of `HalfNat` the object `0` is a right unit laxly: the strong
transformation from `a ⊕ 0` to `a` whose components are the 1-cells of the inequalities
`a / 2 ≤ a`, with naturality 2-cells `0`. -/
def halfRightTrans :
    (Prod.sectL (OrdDeloop HalfNat A) (⟨⟨0⟩⟩ : OrdDeloop HalfNat A)).toPseudofunctor.comp
        (tensor HalfNat A) ⟶
      Pseudofunctor.id (OrdDeloop HalfNat A) :=
  transOfLE
    (fun X => HalfNat.le_iff.mpr (by
      show X.pt.n / 2 + 0 ≤ X.pt.n
      omega))
    (fun η => add_zero (val A η))
    (fun _ => by
      show ((0 : A) + 0) + 0 = 0
      simp)
    fun _ _ => by
      show ((0 : A) + 0) + 0 = 0
      simp

/-- For the sum `a / 2 + b` of `HalfNat` the object `0` is not a right unit: `1` is not below
`1 ⊕ 0 = 0`. -/
theorem not_half_unit_le :
    ¬ (⟨⟨1⟩⟩ : OrdDeloop HalfNat A).pt ≤
      (((Prod.sectL (OrdDeloop HalfNat A) (⟨⟨0⟩⟩ : OrdDeloop HalfNat A)).toPseudofunctor.comp
        (tensor HalfNat A)).obj ⟨⟨1⟩⟩).pt := by
  intro h
  have h' : (1 : ℕ) ≤ 1 / 2 + 0 := HalfNat.le_iff.mp h
  omega

end OrdDeloop

end CategoryTheory.Bicategory

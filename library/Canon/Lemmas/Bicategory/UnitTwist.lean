/-
A bicategory with one object whose left and right unit constraints differ.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.Ring

/-!
# A bicategory with unit constraints of different values

There is one object, the 1-cells are the integers under addition, and a 2-cell between equal
1-cells is an integer, its value, under addition. The associativity constraint at `(f, g, h)` has
the value `f`, the right unit constraint at `f` the value `f` and the left one the value `0`: the
pentagon and the triangle hold, and a coherence 2-cell built from the two unit constraints shows
which of them it contains and in which direction.

## Main definitions

* `CategoryTheory.Bicategory.UnitTwist`: the bicategory; `UnitTwist.val` reads the value of a
  2-cell and `UnitTwist.cell` is the 1-cell of an integer.
-/

namespace CategoryTheory.Bicategory

/-- The objects: a single one. -/
structure UnitTwist : Type where

namespace UnitTwist

/-- A 1-cell: an integer. -/
structure Cell₁ : Type where
  /-- The integer. -/
  k : ℤ

/-- A 2-cell between equal integers: its value. -/
@[ext] structure Cell₂ (f g : Cell₁) : Type where
  /-- The integers agree. -/
  eq : f.k = g.k
  /-- The value. -/
  v : ℤ

/-- Values add under vertical composition. -/
instance : Category.{0} Cell₁ where
  Hom := Cell₂
  id _ := ⟨rfl, 0⟩
  comp x y := ⟨x.eq.trans y.eq, x.v + y.v⟩
  id_comp x := Cell₂.ext (zero_add x.v)
  comp_id x := Cell₂.ext (add_zero x.v)
  assoc x y z := Cell₂.ext (add_assoc x.v y.v z.v)

/-- The invertible 2-cell of value `n` between equal 1-cells. -/
def isoOf {f g : Cell₁} (h : f.k = g.k) (n : ℤ) : f ≅ g :=
  ⟨⟨h, n⟩, ⟨h.symm, -n⟩, Cell₂.ext (add_neg_cancel n), Cell₂.ext (neg_add_cancel n)⟩

/-- The bicategory: the associativity constraint has the value of its first 1-cell, the right unit
constraint the value of the 1-cell and the left unit constraint the value `0`. -/
instance : Bicategory.{0, 0} UnitTwist where
  Hom _ _ := Cell₁
  id _ := ⟨0⟩
  comp f g := ⟨f.k + g.k⟩
  homCategory _ _ := inferInstanceAs (Category Cell₁)
  whiskerLeft f _ _ η := ⟨congrArg (f.k + ·) (Cell₂.eq η), Cell₂.v η⟩
  whiskerRight η g := ⟨congrArg (· + g.k) (Cell₂.eq η), Cell₂.v η⟩
  associator f g h := isoOf (add_assoc f.k g.k h.k) f.k
  leftUnitor f := isoOf (zero_add f.k) 0
  rightUnitor f := isoOf (add_zero f.k) f.k
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell₂.ext (show Cell₂.v η = 0 + (Cell₂.v η + -0) by ring)
  comp_whiskerLeft f _ _ _ η :=
    Cell₂.ext (show Cell₂.v η = f.k + (Cell₂.v η + -f.k) by ring)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id {_ _ f g} η := Cell₂.ext (show Cell₂.v η = f.k + (Cell₂.v η + -g.k) by
    rw [← Cell₂.eq η]; ring)
  whiskerRight_comp {_ _ _ _ f f'} η _ _ :=
    Cell₂.ext (show Cell₂.v η = -f.k + (Cell₂.v η + f'.k) by rw [← Cell₂.eq η]; ring)
  whisker_assoc f _ _ η _ := Cell₂.ext (show Cell₂.v η = f.k + (Cell₂.v η + -f.k) by ring)
  whisker_exchange η θ := Cell₂.ext (add_comm (Cell₂.v θ) (Cell₂.v η))
  pentagon f g _ _ := Cell₂.ext (show f.k + (f.k + g.k) = (f.k + g.k) + f.k by ring)
  triangle f _ := Cell₂.ext (show f.k + 0 = f.k by ring)

/-- The 1-cell of an integer. -/
def cell (n : ℤ) : (⟨⟩ : UnitTwist) ⟶ ⟨⟩ := Cell₁.mk n

/-- The value of a 2-cell. -/
def val {a b : UnitTwist} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := Cell₂.v x

end UnitTwist

end CategoryTheory.Bicategory

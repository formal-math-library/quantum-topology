import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic

/-!
# Monoidal structures on a preorder

A monotone associative operation with a two-sided unit on a preorder `P` gives the category of
`P` (one morphism `a ⟶ b` when `a ≤ b`) a monoidal structure; a commutative operation gives a
symmetric one.  The structures are plain terms, so that two of them can stand on one preorder.

The file also holds a small model for tests: the three levels `0 < 1 < 2` with the minimum
(unit `2`) and the truncated sum `min (a + b) 2` (unit `0`).  The minimum is subdistributive
over the truncated sum, `a ⊓ (b + c) ≤ a ⊓ b + a ⊓ c`, but not distributive: `1 ⊓ (1 + 1) = 1`
and `1 ⊓ 1 + 1 ⊓ 1 = 2`.
-/

universe u

open CategoryTheory

namespace CategoryTheory

namespace ThinMonoidal

variable {P : Type u} [Preorder P] (op : P → P → P) (e : P)

/-- The monoidal structure on the category of a preorder given by a monotone associative
operation `op` with unit `e`. -/
@[instance_reducible]
def monoidal (mono : ∀ {a b c d : P}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (unit_op : ∀ a, op e a = a)
    (op_unit : ∀ a, op a e = a) : MonoidalCategory P where
  tensorObj := op
  tensorUnit := e
  tensorHom f g := homOfLE (mono (leOfHom f) (leOfHom g))
  whiskerLeft _ _ _ g := homOfLE (mono le_rfl (leOfHom g))
  whiskerRight f _ := homOfLE (mono (leOfHom f) le_rfl)
  associator a b c := eqToIso (assoc a b c)
  leftUnitor a := eqToIso (unit_op a)
  rightUnitor a := eqToIso (op_unit a)
  tensorHom_def := by intros; exact Subsingleton.elim _ _
  id_tensorHom_id := by intros; exact Subsingleton.elim _ _
  tensorHom_comp_tensorHom := by intros; exact Subsingleton.elim _ _
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  associator_naturality := by intros; exact Subsingleton.elim _ _
  leftUnitor_naturality := by intros; exact Subsingleton.elim _ _
  rightUnitor_naturality := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- The symmetry of the monoidal structure of a commutative operation on a preorder. -/
@[instance_reducible]
def symmetric (mono : ∀ {a b c d : P}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (unit_op : ∀ a, op e a = a)
    (op_unit : ∀ a, op a e = a) (comm : ∀ a b, op a b = op b a) :
    @SymmetricCategory P _ (monoidal op e mono assoc unit_op op_unit) :=
  @SymmetricCategory.mk P _ (monoidal op e mono assoc unit_op op_unit)
    (@BraidedCategory.mk P _ (monoidal op e mono assoc unit_op op_unit)
      (fun a b => eqToIso (comm a b))
      (by intros; exact Subsingleton.elim _ _) (by intros; exact Subsingleton.elim _ _)
      (by intros; exact Subsingleton.elim _ _) (by intros; exact Subsingleton.elim _ _))
    (by intros; exact Subsingleton.elim _ _)

end ThinMonoidal

/-- The three levels `0 < 1 < 2`. -/
def Level : Type := Fin 3

namespace Level

/-- Equality of levels is decidable. -/
instance : DecidableEq Level := inferInstanceAs (DecidableEq (Fin 3))

/-- The type `Level` is finite, with three elements. -/
instance : Fintype Level := inferInstanceAs (Fintype (Fin 3))

/-- The linear order `0 < 1 < 2` on the levels. -/
instance : LinearOrder Level := inferInstanceAs (LinearOrder (Fin 3))

/-- The level with a given index. -/
def of (i : Fin 3) : Level := i

/-- The smaller of two levels. -/
def inf (a b : Level) : Level := of (min (α := Fin 3) a b)

/-- The truncated sum of two levels, `min (a + b) 2`. -/
def sum (a b : Level) : Level :=
  of ⟨min (Fin.val (n := 3) a + Fin.val (n := 3) b) 2, by omega⟩

/-- The minimum of levels is monotone in both arguments. -/
theorem inf_mono : ∀ {a b c d : Level}, a ≤ b → c ≤ d → inf a c ≤ inf b d := by decide

/-- The minimum of levels is associative. -/
theorem inf_assoc : ∀ a b c : Level, inf (inf a b) c = inf a (inf b c) := by decide

/-- The level `of 2` is a left unit of the minimum. -/
theorem top_inf : ∀ a : Level, inf (of 2) a = a := by decide

/-- The level `of 2` is a right unit of the minimum. -/
theorem inf_top : ∀ a : Level, inf a (of 2) = a := by decide

/-- The truncated sum of levels is monotone in both arguments. -/
theorem sum_mono : ∀ {a b c d : Level}, a ≤ b → c ≤ d → sum a c ≤ sum b d := by decide

/-- The truncated sum of levels is associative. -/
theorem sum_assoc : ∀ a b c : Level, sum (sum a b) c = sum a (sum b c) := by decide

/-- The level `of 0` is a left unit of the truncated sum. -/
theorem zero_sum : ∀ a : Level, sum (of 0) a = a := by decide

/-- The level `of 0` is a right unit of the truncated sum. -/
theorem sum_zero : ∀ a : Level, sum a (of 0) = a := by decide

/-- The truncated sum of levels is commutative. -/
theorem sum_comm : ∀ a b : Level, sum a b = sum b a := by decide

/-- The minimum of levels is subdistributive over the truncated sum from the left: the minimum of
`a` and a sum is at most the sum of the minima. -/
theorem inf_sum_le : ∀ a b c : Level, inf a (sum b c) ≤ sum (inf a b) (inf a c) := by decide

/-- The minimum of levels is subdistributive over the truncated sum from the right: the minimum of a
sum and `c` is at most the sum of the minima. -/
theorem sum_inf_le : ∀ a b c : Level, inf (sum a b) c ≤ sum (inf a c) (inf b c) := by decide

/-- The level `of 0` is a left zero of the minimum. -/
theorem zero_inf : ∀ a : Level, inf (of 0) a = of 0 := by decide

/-- The level `of 0` is a right zero of the minimum. -/
theorem inf_zero : ∀ a : Level, inf a (of 0) = of 0 := by decide

/-- The minimum of levels is not distributive over the truncated sum: at the level `of 1` the sum of
the minima is not below the minimum with the sum. -/
theorem not_sum_inf_le :
    ¬ sum (inf (of 1) (of 1)) (inf (of 1) (of 1)) ≤ inf (of 1) (sum (of 1) (of 1)) := by
  decide

/-- The multiplicative monoidal structure on the levels: the minimum, with unit `2`. -/
instance : MonoidalCategory Level :=
  ThinMonoidal.monoidal inf (of 2) inf_mono inf_assoc top_inf inf_top

/-- The additive monoidal structure on the levels: the truncated sum, with unit `0`. -/
@[instance_reducible]
def addMonoidal : MonoidalCategory Level :=
  ThinMonoidal.monoidal sum (of 0) sum_mono sum_assoc zero_sum sum_zero

/-- The symmetry of the truncated sum of levels. -/
@[instance_reducible]
def addSymm : @SymmetricCategory Level _ addMonoidal :=
  ThinMonoidal.symmetric sum (of 0) sum_mono sum_assoc zero_sum sum_zero sum_comm

end Level

end CategoryTheory

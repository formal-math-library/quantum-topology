import Canon.Algebra.Group.Elementary.RightInverse
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Tests for `RightInverseGroup`

The structure is compared with Mathlib's `Group` in both directions.  The first consequences of
the three requirements are derived: a right inverse is a left inverse and is unique, the unit is
unique, cancellation holds and equations can be solved.  The integers under addition and the
permutations of three letters are examples.  Four operations, each of which breaks exactly one
requirement, are shown to carry no such structure.
-/

namespace RightInverseGroup

universe u

/-- A right inverse is also a left inverse. -/
theorem mul_eq_one_comm (G : RightInverseGroup) {a b : G.carrier} (h : G.mul a b = G.one) :
    G.mul b a = G.one := by
  obtain ⟨c, hc⟩ := G.exists_mul_eq_one b
  have hac : a = c := by
    calc a = G.mul a G.one := (G.mul_one a).symm
      _ = G.mul a (G.mul b c) := by rw [hc]
      _ = G.mul (G.mul a b) c := (G.mul_assoc a b c).symm
      _ = c := by rw [h, G.one_mul]
  rw [hac]
  exact hc

/-- The right inverse of an element is unique. -/
theorem right_inv_unique (G : RightInverseGroup) {a b c : G.carrier} (hb : G.mul a b = G.one)
    (hc : G.mul a c = G.one) : b = c := by
  calc b = G.mul b G.one := (G.mul_one b).symm
    _ = G.mul b (G.mul a c) := by rw [hc]
    _ = G.mul (G.mul b a) c := (G.mul_assoc b a c).symm
    _ = c := by rw [G.mul_eq_one_comm hb, G.one_mul]

/-- A left unit is the distinguished element. -/
theorem one_unique (G : RightInverseGroup) (e : G.carrier) (he : ∀ a, G.mul e a = a) :
    e = G.one :=
  (G.mul_one e).symm.trans (he G.one)

/-- Left cancellation: `a * b = a * c` implies `b = c`. -/
theorem mul_left_cancel (G : RightInverseGroup) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  obtain ⟨d, hd⟩ := G.exists_mul_eq_one a
  have hda := G.mul_eq_one_comm hd
  calc b = G.mul (G.mul d a) b := by rw [hda, G.one_mul]
    _ = G.mul d (G.mul a b) := G.mul_assoc d a b
    _ = G.mul d (G.mul a c) := by rw [h]
    _ = G.mul (G.mul d a) c := (G.mul_assoc d a c).symm
    _ = c := by rw [hda, G.one_mul]

/-- Every equation `a * x = b` has a solution. -/
theorem exists_mul_eq (G : RightInverseGroup) (a b : G.carrier) : ∃ x, G.mul a x = b := by
  obtain ⟨d, hd⟩ := G.exists_mul_eq_one a
  exact ⟨G.mul d b, by rw [← G.mul_assoc, hd, G.one_mul]⟩

/-- Mathlib's group structure on the underlying set, with the same product and unit; the inverse
of an element is its right inverse, which is unique. -/
noncomputable abbrev toGroup (G : RightInverseGroup) : Group G.carrier where
  mul := G.mul
  one := G.one
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv a := Classical.choose (G.exists_mul_eq_one a)
  inv_mul_cancel a := G.mul_eq_one_comm (Classical.choose_spec (G.exists_mul_eq_one a))

/-- A group of Mathlib, with its product and unit, is a group in the present sense. -/
def ofGroup (A : Type u) [Group A] : RightInverseGroup where
  carrier := A
  mul x y := x * y
  one := 1
  mul_assoc := _root_.mul_assoc
  one_mul := _root_.one_mul
  mul_one := _root_.mul_one
  exists_mul_eq_one a := ⟨a⁻¹, mul_inv_cancel a⟩

/-- Going to Mathlib's class and back returns the same structure. -/
theorem ofGroup_toGroup (G : RightInverseGroup) : @ofGroup G.carrier (toGroup G) = G :=
  rfl

/-- Coming from Mathlib's class and going back returns the same instance: the two descriptions
of a group structure on a set correspond bijectively. -/
theorem toGroup_ofGroup (A : Type u) [inst : Group A] : toGroup (ofGroup A) = inst :=
  Group.ext rfl

/-- The integers under addition, with unit `0`; the right inverse of `a` is `-a`. -/
def intAdd : RightInverseGroup where
  carrier := ℤ
  mul x y := x + y
  one := 0
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  exists_mul_eq_one a := ⟨-a, Int.add_right_neg a⟩

/-- In the additive group of integers the product of `2` and `3` is `5`. -/
theorem intAdd_mul_two_three : intAdd.mul (2 : ℤ) (3 : ℤ) = (5 : ℤ) :=
  rfl

/-- In the additive group of integers `-5` is a right inverse of `5`, and the only one. -/
theorem intAdd_right_inv_five (b : ℤ) : intAdd.mul (5 : ℤ) b = intAdd.one ↔ b = -5 :=
  ⟨fun h => right_inv_unique intAdd h rfl, fun h => h ▸ rfl⟩

/-- The permutations of three letters under composition. -/
def permThree : RightInverseGroup :=
  ofGroup (Equiv.Perm (Fin 3))

/-- The group of permutations of three letters is not commutative: the transpositions of `0`, `1`
and of `1`, `2` do not commute. -/
theorem permThree_not_comm :
    permThree.mul (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) ≠
      permThree.mul (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1) := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert h0
  decide

/-- Some group is not commutative. -/
theorem exists_mul_ne_mul : ∃ (G : RightInverseGroup.{0}) (a b : G.carrier),
    G.mul a b ≠ G.mul b a :=
  ⟨permThree, _, _, permThree_not_comm⟩

/-- Addition of natural numbers is associative with the two-sided unit `0`, but `1` has no right
inverse: no group is isomorphic to the natural numbers under addition. -/
theorem not_nat_add (G : RightInverseGroup) (e : G.carrier ≃ ℕ)
    (h : ∀ x y, e (G.mul x y) = e x + e y) : False := by
  obtain ⟨b, hb⟩ := G.exists_mul_eq_one (e.symm 1)
  have h1 := h G.one G.one
  rw [G.one_mul] at h1
  have h2 := h (e.symm 1) b
  rw [hb, e.apply_symm_apply] at h2
  omega

/-- The operation `(x, y) ↦ y` on a set with two elements is associative, the element `false` is
a left unit and every element has the right inverse `false`, but there is no right unit: no group
is isomorphic to it. -/
theorem not_bool_snd (G : RightInverseGroup) (e : G.carrier ≃ Bool)
    (h : ∀ x y, e (G.mul x y) = e y) : False := by
  have h1 := h (e.symm true) G.one
  have h2 := h (e.symm false) G.one
  rw [G.mul_one, e.apply_symm_apply] at h1 h2
  exact Bool.noConfusion (h1.trans h2.symm)

/-- The distance `(x, y) ↦ |x - y|` on natural numbers has the two-sided unit `0` and every
element is its own right inverse, but it is not associative: no group is isomorphic to it. -/
theorem not_nat_dist (G : RightInverseGroup) (e : G.carrier ≃ ℕ)
    (h : ∀ x y, e (G.mul x y) = Nat.dist (e x) (e y)) : False := by
  have h1 := h (e.symm 1) (G.mul (e.symm 2) (e.symm 3))
  have h2 := h (G.mul (e.symm 1) (e.symm 2)) (e.symm 3)
  rw [G.mul_assoc, h1, h, h] at h2
  simp [Nat.dist] at h2

end RightInverseGroup

/-
Tests for linear categories over a field.
-/
import Canon.CategoryTheory.Linear.LinearCategory
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for linear categories over a field

* In a `k`-linear category composition is linear in each variable and is the bilinear map
  `Linear.comp` of Mathlib; there is a morphism between any two objects; over `ℚ` a morphism `f`
  with `f + f = 0` is zero.
* Examples: the category of vector spaces over `k`, with the pointwise scalar multiplication of
  linear maps; a `k`-algebra as a category with one object.
* Non-examples: a linear category is never equivalent to the discrete category on two objects,
  and over `ℚ` no object has exactly two endomorphisms, so that the ring `ℤ/2`, a preadditive
  category with one object, is not `ℚ`-linear.
* Link: the `k`-linear categories are the objects of `LinearCat k`.
-/

namespace CategoryTheory.LinearCategorySanity

universe w v u

section Properties

variable {k : Type w} [Field k] (L : LinearCategory.{w, v, u} k)

/-- Composition is linear in the first morphism. -/
theorem smul_add_comp {x y z : L.carrier} (a : k) (f f' : x ⟶ y) (g : y ⟶ z) :
    (a • f + f') ≫ g = a • (f ≫ g) + f' ≫ g := by
  rw [Preadditive.add_comp, Linear.smul_comp]

/-- Composition is linear in the second morphism. -/
theorem comp_smul_add {x y z : L.carrier} (f : x ⟶ y) (a : k) (g g' : y ⟶ z) :
    f ≫ (a • g + g') = a • (f ≫ g) + f ≫ g' := by
  rw [Preadditive.comp_add, Linear.comp_smul]

/-- Composition is the bilinear map `Linear.comp` of Mathlib. -/
theorem linear_comp_apply {x y z : L.carrier} (f : x ⟶ y) (g : y ⟶ z) :
    (Linear.comp x y z : (x ⟶ y) →ₗ[k] (y ⟶ z) →ₗ[k] (x ⟶ z)) f g = f ≫ g :=
  rfl

/-- There is a morphism between any two objects of a linear category. -/
theorem nonempty_hom (x y : L.carrier) : Nonempty (x ⟶ y) :=
  ⟨0⟩

end Properties

/-- Over `ℚ`, a morphism of a linear category with `f + f = 0` is zero: it is a half of
`f + f`. -/
theorem eq_zero_of_add_self_eq_zero (L : LinearCategory.{0, v, u} ℚ) {x y : L.carrier}
    (f : x ⟶ y) (h : f + f = 0) : f = 0 := by
  have h2 : (2 : ℚ) • f = 0 := by rw [two_smul, h]
  calc f = ((2 : ℚ)⁻¹ * 2) • f := by rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = (2 : ℚ)⁻¹ • (2 : ℚ) • f := (smul_smul _ _ f).symm
    _ = 0 := by rw [h2, smul_zero]

section Examples

/-- The category of vector spaces over `k` is `k`-linear. -/
def moduleCat (k : Type u) [Field k] : LinearCategory.{u, v, max u (v + 1)} k where
  carrier := ModuleCat.{v} k

/-- In the category of vector spaces the scalar multiplication of morphisms is pointwise. -/
theorem moduleCat_smul_apply (k : Type u) [Field k] {M N : ModuleCat.{v} k} (a : k)
    (f : (M : (moduleCat.{v} k).carrier) ⟶ N) (m : M) :
    ModuleCat.Hom.hom (a • f) m = a • ModuleCat.Hom.hom f m :=
  rfl

/-- A `k`-algebra `A` is a `k`-linear category with one object, whose morphisms are the elements
of `A`. -/
def singleObj (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    LinearCategory.{w, u, 0} k where
  carrier := SingleObj A
  linear :=
    { homModule := fun _ _ => inferInstanceAs (Module k A)
      smul_comp := fun _ _ _ (r : k) (f g : A) => Algebra.mul_smul_comm r g f
      comp_smul := fun _ _ _ (f : A) (r : k) (g : A) => Algebra.smul_mul_assoc r g f }

/-- In the one-object category of an algebra, composition is the multiplication of the algebra in
the reverse order and the scalar multiplication is that of the algebra. -/
theorem singleObj_comp_smul (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A] (a : k)
    (f g : (SingleObj.star A : (singleObj k A).carrier) ⟶ SingleObj.star A) :
    (f ≫ (a • g) : A) = a • ((g : A) * (f : A)) :=
  Algebra.smul_mul_assoc a g f

end Examples

section NonExamples

/-- A linear category is not equivalent to the discrete category on two objects, which has no
morphism between its two objects. -/
theorem isEmpty_equivalence_discrete {k : Type w} [Field k] (L : LinearCategory.{w, v, u} k) :
    IsEmpty (L.carrier ≌ Discrete Bool) :=
  ⟨fun e => Bool.false_ne_true (Discrete.eq_of_hom
    (e.counitIso.inv.app (Discrete.mk false) ≫ e.functor.map 0 ≫
      e.counitIso.hom.app (Discrete.mk true)))⟩

/-- In a `ℚ`-linear category no object has exactly two endomorphisms: twice each of them would be
zero, and then each of them is zero.  So the ring `ℤ/2`, as a preadditive category with one
object, is not a `ℚ`-linear category. -/
theorem card_end_ne_two (L : LinearCategory.{0, v, u} ℚ) (x : L.carrier) :
    Nat.card (x ⟶ x) ≠ 2 := by
  intro hc
  have h0 : ∀ f : x ⟶ x, f = 0 := fun f => eq_zero_of_add_self_eq_zero L f (by
    have h := card_nsmul_eq_zero' (G := x ⟶ x) (x := f)
    rwa [hc, two_nsmul] at h)
  have hs : Subsingleton (x ⟶ x) := ⟨fun f g => (h0 f).trans (h0 g).symm⟩
  rw [Nat.card_unique] at hc
  exact absurd hc (by decide)

end NonExamples

section Link

variable (k : Type w) [Field k]

/-- Each `k`-linear category is an object of `LinearCat k`. -/
def toLinearCat (L : LinearCategory.{w, v, u} k) : LinearCat.{w, v, u} k where
  carrier := L.carrier

/-- Each object of `LinearCat k` is a `k`-linear category. -/
def ofLinearCat (L : LinearCat.{w, v, u} k) : LinearCategory.{w, v, u} k where
  carrier := L.carrier

/-- The two passages between `k`-linear categories and objects of `LinearCat k` undo each
other. -/
theorem toLinearCat_ofLinearCat (L : LinearCat.{w, v, u} k) :
    toLinearCat k (ofLinearCat k L) = L :=
  rfl

/-- The two passages between `k`-linear categories and objects of `LinearCat k` undo each
other. -/
theorem ofLinearCat_toLinearCat (L : LinearCategory.{w, v, u} k) :
    ofLinearCat k (toLinearCat k L) = L :=
  rfl

end Link

end CategoryTheory.LinearCategorySanity

import Canon.Lemmas.ComplementaryLemmas.TwistedExtension
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# The central extension by `ℤ` of a character with values in `ℤ/3`

A functor `χ` from a category `N` to the group `ℤ/3` gives a central extension of `N` by `ℤ`: a
morphism over `f` is an integer that reduces to `χ f` modulo `3`, and `3` is the central generator.

## Main definitions

* `ComplementaryLemmas.CharacterExtension χ`: this category.
-/

universe u v w u' v'

open CategoryTheory

namespace ComplementaryLemmas

variable {N : Type u'} [Category.{v'} N]

/-- The objects of the central extension of a character. -/
structure CharacterExtension (χ : N ⥤ SingleObj (Multiplicative (ZMod 3))) where
  /-- The object below. -/
  as : N

namespace CharacterExtension

variable (χ : N ⥤ SingleObj (Multiplicative (ZMod 3)))

/-- A morphism of the central extension of a character: a morphism and an integer that reduces to
its character modulo `3`. -/
@[ext]
structure Hom (A B : N) where
  /-- The morphism below. -/
  base : A ⟶ B
  /-- The integer. -/
  shift : ℤ
  /-- The integer reduces to the character. -/
  cast_shift : Multiplicative.ofAdd (shift : ZMod 3) = χ.map base

instance : Category (CharacterExtension χ) where
  Hom A B := Hom χ A.as B.as
  id A := ⟨𝟙 _, 0, by rw [χ.map_id]; simp [SingleObj.id_as_one]⟩
  comp f g := ⟨f.base ≫ g.base, f.shift + g.shift, by
    rw [χ.map_comp, ← f.cast_shift, ← g.cast_shift, SingleObj.comp_as_mul, ← ofAdd_add, add_comm]
    push_cast
    rfl⟩
  id_comp f := Hom.ext (Category.id_comp _) (zero_add _)
  comp_id f := Hom.ext (Category.comp_id _) (add_zero _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (add_assoc _ _ _)

/-- The projection of the central extension. -/
def proj : CharacterExtension χ ⥤ N where
  obj A := A.as
  map f := f.base

variable {χ}

/-- The endomorphism over the identity given by a multiple of `3`. -/
def loop (A : CharacterExtension χ) (n : ℤ) : A ⟶ A :=
  ⟨𝟙 A.as, 3 * n, by
    have h : ((3 : ℤ) : ZMod 3) = 0 := by decide
    rw [χ.map_id, Int.cast_mul, h, zero_mul, ofAdd_zero, SingleObj.id_as_one]⟩

/-- The multiples of `3` add up. -/
theorem loop_comp_loop (A : CharacterExtension χ) (m n : ℤ) :
    loop A m ≫ loop A n = loop A (m + n) :=
  Hom.ext (Category.id_comp _) (mul_add 3 m n).symm

/-- The multiple `0` is the identity. -/
theorem loop_zero (A : CharacterExtension χ) : loop A 0 = 𝟙 A :=
  Hom.ext rfl (mul_zero 3)

/-- The automorphisms over the identity. -/
def loopHom (A : CharacterExtension χ) : Multiplicative ℤ →* Aut A where
  toFun n := ⟨loop A n.toAdd, loop A (-n.toAdd),
    by rw [loop_comp_loop, add_neg_cancel, loop_zero],
    by rw [loop_comp_loop, neg_add_cancel, loop_zero]⟩
  map_one' := Iso.ext (loop_zero A)
  map_mul' m n := Iso.ext ((congrArg (loop A) (add_comm m.toAdd n.toAdd)).trans
    (loop_comp_loop A n.toAdd m.toAdd).symm)

/-- The powers of the central generator. -/
theorem loopHom_zpow_hom (A : CharacterExtension χ) (n : ℤ) :
    (loopHom A (.ofAdd 1) ^ n).hom = loop A n := by
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-- **The central extension** of a character. -/
def central (χ : N ⥤ SingleObj (Multiplicative (ZMod 3))) : (proj χ).CentralExtension where
  center A := loopHom A (.ofAdd 1)
  center_comm f := Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) (add_comm _ _)
  map_center _ := rfl
  bijective_obj := ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg mk h, fun A => ⟨⟨A⟩, rfl⟩⟩
  map_surjective f := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (χ.map f))
    exact ⟨⟨f, n, congrArg Multiplicative.ofAdd hn⟩, rfl⟩
  exists_zpow {A B} f g h := by
    have h1 : f.base = g.base := h
    have h2 : (f.shift : ZMod 3) = g.shift :=
      Multiplicative.ofAdd.injective (f.cast_shift.trans (h1 ▸ g.cast_shift.symm))
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub f.shift g.shift 3).1 h2
    refine ⟨n, ?_⟩
    rw [loopHom_zpow_hom]
    exact Hom.ext (h1.symm.trans (Category.id_comp _).symm) (by
      change g.shift = 3 * n + f.shift
      push_cast at hn
      omega)
  zpow_comp {A B} f n h := by
    rw [loopHom_zpow_hom] at h
    have h1 : 3 * n + f.shift = f.shift := congrArg Hom.shift h
    omega

end CharacterExtension

end ComplementaryLemmas

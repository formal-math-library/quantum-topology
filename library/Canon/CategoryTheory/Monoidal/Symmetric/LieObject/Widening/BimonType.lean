/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Internal/Types/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory

namespace BimonWidening

attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-- The group `ℤ`, written multiplicatively, as an object of `Type`. -/
abbrev G : Type := Multiplicative ℤ

/-- The group law of `G` as a monoid object of `Type`. -/
@[instance_reducible]
def monG : MonObj G where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by cat_disch
  mul_one := by cat_disch
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; simp [_root_.mul_assoc]

/-- The diagonal `x ↦ (x, x)` with the map to the point, the comonoid structure that every
object of a cartesian monoidal category carries. -/
@[instance_reducible]
def comonG : ComonObj G := ((cartesianComon Type).obj G).comon

/-- The group `G` as a bialgebra (bimonoid) object of `Type`: the group law is compatible with
the diagonal and the map to the point. -/
@[instance_reducible]
def bimonG : BimonObj G where
  toMonObj := monG
  toComonObj := comonG
  mul_comul := by ext ⟨x, y⟩ <;> rfl
  one_comul := by ext ⟨⟩ <;> rfl
  mul_counit := by ext
  one_counit := by ext

/-- The bundled bialgebra object of `Type` carried by `G`. -/
def bimonGBundled : Bimon Type := @Bimon.mk' Type _ _ _ G bimonG

/-- The multiplication of the bialgebra object `G` is the group law of `G` (a helper for
`bimonG_mul_ne_one`). -/
theorem bimonG_mul (x y : G) : (bimonG.toMonObj.mul : G ⊗ G ⟶ G) (x, y) = x * y :=
  rfl

/-- The comultiplication of the bialgebra object `G` is the diagonal. -/
theorem bimonG_comul (x : G) : (bimonG.toComonObj.comul : G ⟶ G ⊗ G) x = (x, x) :=
  rfl

/-- The multiplication of the bialgebra object `G` is not trivial: `x · x ≠ 1` for the
generator `x` of `ℤ`. -/
theorem bimonG_mul_ne_one :
    (bimonG.toMonObj.mul : G ⊗ G ⟶ G) (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) ≠ 1 := by
  rw [bimonG_mul]
  decide

/-- The source's standing assumption fails in `Type`: a symmetric tensor category is additive,
while `Type` carries no preadditive structure at all, since the zero map from a point to the
empty type would give an element of the empty type. -/
theorem type_not_preadditive : IsEmpty (Preadditive Type) :=
  ⟨fun _ => PEmpty.elim ((0 : PUnit.{1} ⟶ PEmpty.{1}) PUnit.unit)⟩

end BimonWidening

/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Internal/Types/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory

namespace HopfWidening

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

/-- The group `G` as a bialgebra (bimonoid) object of `Type`. -/
@[instance_reducible]
def bimonG : BimonObj G where
  toMonObj := monG
  toComonObj := comonG
  mul_comul := by ext ⟨x, y⟩ <;> rfl
  one_comul := by ext ⟨⟩ <;> rfl
  mul_counit := by ext
  one_counit := by ext

/-- The group `G` as a Hopf algebra object of `Type`, with the antipode `x ↦ x⁻¹`:
`x⁻¹ · x = 1 = x · x⁻¹`. -/
@[instance_reducible]
def hopfG : HopfObj G where
  toBimonObj := bimonG
  antipode := ↾fun x => x⁻¹
  antipode_left := by
    ext x
    exact inv_mul_cancel x
  antipode_right := by
    ext x
    exact mul_inv_cancel x

/-- The bundled Hopf algebra object of `Type` carried by `G`. -/
def hopfGBundled : Hopf Type := @Hopf.mk Type _ _ _ G hopfG

/-- The antipode of the Hopf algebra object `G` is the inverse of the group. -/
theorem hopfG_antipode (x : G) : (hopfG.antipode : G ⟶ G) x = x⁻¹ :=
  rfl

/-- The antipode of the Hopf algebra object `G` is not the identity: it moves the generator
`x` of `ℤ` to `x⁻¹ ≠ x`. -/
theorem hopfG_antipode_ne :
    (hopfG.antipode : G ⟶ G) (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
  rw [hopfG_antipode]
  decide

/-- The source's standing assumption fails in `Type`: a symmetric tensor category is additive,
while `Type` carries no preadditive structure at all, since the zero map from a point to the
empty type would give an element of the empty type. -/
theorem type_not_preadditive : IsEmpty (Preadditive Type) :=
  ⟨fun _ => PEmpty.elim ((0 : PUnit.{1} ⟶ PEmpty.{1}) PUnit.unit)⟩

end HopfWidening

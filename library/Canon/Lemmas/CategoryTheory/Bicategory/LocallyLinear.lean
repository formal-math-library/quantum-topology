/-
Locally linear and linear bicategories.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear

/-!
# Locally linear bicategories

A locally linear bicategory is a linear one whose spaces of 2-morphisms are finite-dimensional.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- A bicategory is locally linear exactly if it is linear and its spaces of 2-morphisms are
finite-dimensional. -/
theorem LocallyLinear.iff_bicategoryLinear :
    LocallyLinear k B ↔ BicategoryLinear k B ∧ ∀ a b : B, Linear.HomFinite k (a ⟶ b) :=
  ⟨fun h => ⟨⟨h.whiskerLeft_add, h.whiskerLeft_smul, h.add_whiskerRight, h.smul_whiskerRight⟩,
    h.homFinite⟩, fun ⟨h, hfin⟩ =>
    ⟨hfin, h.whiskerLeft_add, h.whiskerLeft_smul, h.add_whiskerRight, h.smul_whiskerRight⟩⟩

end CategoryTheory.Bicategory

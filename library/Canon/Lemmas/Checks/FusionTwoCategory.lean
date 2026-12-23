/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.Checks.FiniteSemisimpleTwoCategory

/-!
# The unit of a fusion 2-category

The monoidal unit of a fusion 2-category is a simple object: for Douglas and Reutter one whose
subobjects are zero objects or equivalences, for `CategoryTheory.Bicategory.IsFusionTwoCategory` one
whose identity is simple.

## Main results

* `Checks.FusionTwoCategory.isFusionTwoCategory_iff_isSimple`: the two definitions agree.
-/

namespace Checks.FusionTwoCategory

open CategoryTheory Bicategory

universe w w' v u

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- **Fusion 2-categories, with simple objects defined by their subobjects.**  Over an algebraically
closed field they are the finite semisimple linear monoidal 2-categories with left and right duals
of objects in which the subobjects of the unit are zero objects or equivalences. -/
theorem isFusionTwoCategory_iff_isSimple [IsAlgClosed k] {M : MonoidalBicategory B} :
    IsFusionTwoCategory k M ↔
      M.IsLinear k ∧ (∀ [LocallyLinear k B], IsFiniteSemisimpleTwoCategory B k) ∧
        (∀ A, (∃ P : M.DualPair, P.left = A) ∧ ∃ P : M.DualPair, P.right = A) ∧
          IsSimple M.tensorUnit.unit := by
  refine ⟨fun h => ?_, fun ⟨h, hs, hd, hu⟩ => ?_⟩
  · have := h.isLinear.toLocallyLinear
    exact ⟨h.isLinear, h.isFiniteSemisimpleTwoCategory,
      fun A => ⟨h.exists_rightDual A, h.exists_leftDual A⟩,
      (FiniteSemisimpleTwoCategory.isSimple_iff_simple_id h.isFiniteSemisimpleTwoCategory _).2
        h.simple_unit⟩
  · have := h.toLocallyLinear
    exact ⟨h, hs, fun A => (hd A).1, fun A => (hd A).2,
      (FiniteSemisimpleTwoCategory.isSimple_iff_simple_id hs _).1 hu⟩

end Checks.FusionTwoCategory

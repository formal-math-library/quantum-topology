/-
Morphisms out of a triple product read with the other bracketing.
-/
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Rebracketed morphisms

A morphism out of `(U ⊗ A) ⊗ V` is also one out of `U ⊗ (A ⊗ V)`; this reading respects equalities
of morphisms together with their objects, as bundled by `CategoryTheory.Arrow`.

## Main results

* `DefectTQFT.FRS.arrow_reassoc`
-/

open CategoryTheory MonoidalCategory

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

/-- Reading a morphism out of `(U ⊗ A) ⊗ V` as one out of `U ⊗ (A ⊗ V)` respects equalities of
morphisms with their objects. -/
theorem arrow_reassoc {U U' V V' : C} (hU : U' = U) (hV : V' = V) {φ : (U ⊗ A) ⊗ V ⟶ A}
    {φ' : (U' ⊗ A) ⊗ V' ⟶ A} (h : Arrow.mk φ' = Arrow.mk φ) :
    Arrow.mk ((α_ U' A V').inv ≫ φ') = Arrow.mk ((α_ U A V).inv ≫ φ) := by
  subst hU hV
  rw [Arrow.mk_injective _ _ h]

end DefectTQFT.FRS

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Dual extensions have no quotients off the open piece

If a duality of `C` keeps the objects with zero restriction and `B` receives no non-zero map from
one of them, then the dual of `B` has no non-zero map to one of them: what `j_! = D j_* D`
inherits from `j_*`.

## Main results

* `CategoryTheory.eq_zero_of_dual`
-/

open CategoryTheory Limits Opposite

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D]
  {res : C ⥤ D}

/-- The dual of an object without non-zero maps from objects with zero restriction has no
non-zero map to such an object. -/
theorem eq_zero_of_dual (E : Cᵒᵖ ≌ C)
    (hE : ∀ K : C, IsZero (res.obj K) → IsZero (res.obj (E.inverse.obj K).unop)) {B : C}
    (hB : ∀ (K : C) (f : K ⟶ B), IsZero (res.obj K) → f = 0) {K : C}
    (f : E.functor.obj (op B) ⟶ K) (hK : IsZero (res.obj K)) : f = 0 := by
  have h : E.unit.app (op B) ≫ E.inverse.map f = 0 := Quiver.Hom.unop_inj (hB _ _ (hE K hK))
  have h2 : E.inverse.map f = E.inverse.map 0 := by
    rw [← cancel_epi (E.unit.app (op B)), h]
    simp
  exact E.inverse.map_injective h2

end CategoryTheory

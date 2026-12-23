/-
The dicategory object in categories under a dicategory object.
-/
import Canon.FieldTheoryResults.Dicategory.Forget

/-!
# Forgetting the structure of a dicategory object, with its axioms

The axioms of a dicategory object only mention the underlying functors and the components, so the
underlying data in categories form a dicategory object in categories.

## Main definitions

* `FieldTheoryResults.Dicategory.forget`: the underlying dicategory object in categories.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.Dicategory

open CategoryTheory ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}}

/-- An invertible family stays invertible when the structure is forgotten. -/
theorem IsInvertibleFamily.forget {C : Transformations K} {w : C.C₁ ⟶ C.C₂}
    (h : IsInvertibleFamily C w) : IsInvertibleFamily C.forget (forgetHom w) := by
  obtain ⟨l, hs, ht, η, θ, a, b, hη, hθ, hη', hθ', tri⟩ := h
  exact ⟨forgetHom l, cat_hom_ext (congrArg Hom.toFunctor hs :),
    cat_hom_ext (congrArg Hom.toFunctor ht :), η, θ,
    a.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl,
    b.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl, hη, hθ, hη', hθ', tri⟩

set_option maxHeartbeats 1200000 in
/-- The dicategory object in categories under a dicategory object. -/
def forget (C : Dicategory K) : Dicategory cat.{u, v} where
  toTransformations := C.toTransformations.forget
  leftId_invertible := IsInvertibleFamily.forget C.leftId_invertible
  rightId_invertible := IsInvertibleFamily.forget C.rightId_invertible
  vertical :=
    { top_eq_bottom := C.vertical.top_eq_bottom
      vassoc_top := C.vertical.vassoc_top
      vassoc_bottom := C.vertical.vassoc_bottom
      vassoc_middle := C.vertical.vassoc_middle
      vassoc_pentagon := C.vertical.vassoc_pentagon
      dewhiskerR_top := C.vertical.dewhiskerR_top
      dewhiskerR_bottom := C.vertical.dewhiskerR_bottom
      dewhiskerL_top := C.vertical.dewhiskerL_top
      dewhiskerL_bottom := C.vertical.dewhiskerL_bottom
      switch_id_right := C.vertical.switch_id_right
      switch_id_left := C.vertical.switch_id_left }
  composition :=
    { dewhiskerR_vassoc := C.composition.dewhiskerR_vassoc
      dewhiskerL_vassoc := C.composition.dewhiskerL_vassoc
      switch_comp_left := C.composition.switch_comp_left
      switch_comp_right := C.composition.switch_comp_right }
  associator :=
    { expandR_assoc := C.associator.expandR_assoc
      expandL_assoc := C.associator.expandL_assoc
      expand_middle_assoc := C.associator.expand_middle_assoc
      dewhiskerR_assoc := C.associator.dewhiskerR_assoc
      dewhiskerL_assoc := C.associator.dewhiskerL_assoc
      dewhisker_middle_assoc := C.associator.dewhisker_middle_assoc
      switch_whiskerR := C.associator.switch_whiskerR
      switch_whiskerL := C.associator.switch_whiskerL }
  pentagon :=
    { switch_middle := C.pentagon.switch_middle
      whiskerAssocR_pentagon := C.pentagon.whiskerAssocR_pentagon
      whiskerAssocL_pentagon := C.pentagon.whiskerAssocL_pentagon
      whiskerAssocM_right := C.pentagon.whiskerAssocM_right
      whiskerAssocM_left := C.pentagon.whiskerAssocM_left
      hassoc_pentagon := C.pentagon.hassoc_pentagon }
  pass :=
    { passL_id := C.pass.passL_id
      passR_id := C.pass.passR_id
      passL_comp := C.pass.passL_comp
      passR_comp := C.pass.passR_comp }
  switchIdentity :=
    { switch_leftId := C.switchIdentity.switch_leftId
      switch_rightId := C.switchIdentity.switch_rightId
      switch_passR := C.switchIdentity.switch_passR
      switch_passL := C.switchIdentity.switch_passL
      passL_whiskerR := C.switchIdentity.passL_whiskerR
      passR_whiskerL := C.switchIdentity.passR_whiskerL }
  identityExpansion :=
    { passL_swap := C.identityExpansion.passL_swap
      passR_swap := C.identityExpansion.passR_swap
      passL_passR := C.identityExpansion.passL_passR
      idExpandL_assoc := C.identityExpansion.idExpandL_assoc
      idExpandR_assoc := C.identityExpansion.idExpandR_assoc
      flip_assoc_left := C.identityExpansion.flip_assoc_left
      flip_assoc_right := C.identityExpansion.flip_assoc_right }

/-- Its data are those of the dicategory object with the structure forgotten. -/
theorem forget_toTransformations (C : Dicategory K) :
    C.forget.toTransformations = C.toTransformations.forget := rfl

end FieldTheoryResults.Dicategory

end

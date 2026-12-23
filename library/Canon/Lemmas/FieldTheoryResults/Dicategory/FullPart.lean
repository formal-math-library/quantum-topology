/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart.Data

/-!
# Full parts of a dicategory object

A class of 1-cells of a dicategory object that contains the identities and is closed under
composition and isomorphism is, with all 2-cells between them, a dicategory object with the same
operations and the same structure isomorphisms: the coherence axioms restrict.

## Main definitions

* `FieldTheoryResults.Dicategory.FullPart.dicategory`: the dicategory object of a full part.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.Dicategory

open CategoryTheory ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}}

namespace FullPart

variable {X : K.Obj} {S : FullSubobject X} {a b c d : S.prop.FullSubcategory}

/-- The inclusion of a full subobject keeps composites along equalities of objects. -/
theorem mapIso_glue (e : b = c) (f : a ≅ b) (g : c ≅ d) :
    S.prop.ι.mapIso (glue e f g) = glue (congrArg ObjectProperty.FullSubcategory.obj e)
      (S.prop.ι.mapIso f) (S.prop.ι.mapIso g) := by
  subst e
  ext
  simp

/-- Isomorphisms of a full subobject agree when they agree in the ambient object. -/
theorem agree_of_ι {f : a ≅ b} {g : c ≅ d} {e : a = c} {e' : b = d}
    (h : Agree (S.prop.ι.mapIso f) (S.prop.ι.mapIso g)
      (congrArg ObjectProperty.FullSubcategory.obj e)
      (congrArg ObjectProperty.FullSubcategory.obj e')) : Agree f g e e' := by
  subst e e'
  exact S.prop.hom_ext (by simpa [Agree] using h)

attribute [local simp] Operations.id₁_source Operations.id₁_target Operations.hcomp_source
  Operations.hcomp_target Operations.id₂_source Operations.id₂_target Operations.vcomp_source
  Operations.vcomp_target Operations.leftId_target Operations.rightId_target Cells.rSource
  Cells.rTarget Cells.lSource Cells.lTarget Cells.leftUnitPair Cells.rightUnitPair pullback_square
  Operations.whiskerR_source Operations.whiskerR_target Operations.whiskerL_source
  Operations.whiskerL_target Operations.leftId_source Operations.rightId_source comp_lift
  comp_lift_assoc inclV

variable {C : Dicategory K} (P : FullPart C.toOperations)

/-- The inverse of a family of 2-cells of the part has values in the part. -/
theorem inverse_mem {u l : C.C₁ ⟶ C.C₂} (hs : l ≫ C.s₁ = u ≫ C.t₁) (ht : l ≫ C.t₁ = u ≫ C.s₁)
    (hu : ∀ D, P.two.prop (Hom.obj (P.one.incl ≫ u) D)) (D : P.one.obj.carrier) :
    P.two.prop (Hom.obj (P.one.incl ≫ l) D) :=
  (P.two_iff _).2 ⟨cast (congrArg P.one.prop (Hom.congr_obj hs D.obj).symm)
      ((P.two_iff _).1 (hu D)).2,
    cast (congrArg P.one.prop (Hom.congr_obj ht D.obj).symm) ((P.two_iff _).1 (hu D)).1⟩

/-- An invertible family of 2-cells restricts to an invertible one. -/
theorem isInvertibleFamily {u : C.C₁ ⟶ C.C₂} (h : IsInvertibleFamily C.toTransformations u)
    (hu) : IsInvertibleFamily P.transformations (P.two.factor (P.one.incl ≫ u) hu) := by
  obtain ⟨l, hs, ht, η, θ, a, b, hη, hθ, hη', hθ', tri⟩ := h
  refine ⟨P.two.factor (P.one.incl ≫ l) (P.inverse_mem hs ht hu),
    FullSubobject.hom_ext (by simp [hs]), FullSubobject.hom_ext (by simp [ht]),
    fun D => P.two.prop.isoMk (η D.obj), fun D => P.two.prop.isoMk (θ D.obj),
    isTwoIso_of_incl P.one.incl a (by simp) (by simp) fun _ => HEq.rfl,
    isTwoIso_of_incl P.one.incl b (by simp) (by simp) fun _ => HEq.rfl,
    fun D => isEqToHom_of_hom (hη D.obj), fun D => isEqToHom_of_hom (hθ D.obj),
    fun D => isEqToHom_of_hom (hη' D.obj), fun D => isEqToHom_of_hom (hθ' D.obj),
    fun D => ⟨agree_of_ι (S := P.two) ?_, agree_of_ι (S := P.two) ?_⟩⟩
  · simp only [mapIso_glue]
    exact (tri D.obj).1
  · simp only [mapIso_glue]
    exact (tri D.obj).2

set_option maxHeartbeats 1200000 in
/-- **A full part of a dicategory object** is a dicategory object. -/
def dicategory : Dicategory K where
  toTransformations := P.transformations
  leftId_invertible := P.isInvertibleFamily C.leftId_invertible P.leftId_mem
  rightId_invertible := P.isInvertibleFamily C.rightId_invertible P.rightId_mem
  vertical :=
    { top_eq_bottom := fun D => agree_of_ι (S := P.two) (C.vertical.top_eq_bottom D.obj)
      vassoc_top := fun h k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.vassoc_top h.obj k.obj (congrArg (·.obj) e)
      vassoc_bottom := fun h k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.vassoc_bottom h.obj k.obj (congrArg (·.obj) e)
      vassoc_middle := fun h k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.vassoc_middle h.obj k.obj (congrArg (·.obj) e)
      vassoc_pentagon := fun h k l m e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.vassoc_pentagon h.obj k.obj l.obj m.obj (congrArg (·.obj) e)
          (congrArg (·.obj) e') (congrArg (·.obj) e'')
      dewhiskerR_top := fun h E e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.dewhiskerR_top h.obj E.obj e
      dewhiskerR_bottom := fun h E e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.dewhiskerR_bottom h.obj E.obj e
      dewhiskerL_top := fun D k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.dewhiskerL_top D.obj k.obj e
      dewhiskerL_bottom := fun D k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.dewhiskerL_bottom D.obj k.obj e
      switch_id_right := fun h E e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.switch_id_right h.obj E.obj e
      switch_id_left := fun D k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.vertical.switch_id_left D.obj k.obj e }
  composition :=
    { dewhiskerR_vassoc := fun h k l E e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.composition.dewhiskerR_vassoc h.obj k.obj l.obj E.obj (congrArg (·.obj) e)
          (congrArg (·.obj) e') e''
      dewhiskerL_vassoc := fun D h k l e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.composition.dewhiskerL_vassoc D.obj h.obj k.obj l.obj (congrArg (·.obj) e)
          (congrArg (·.obj) e') e''
      switch_comp_left := fun h h' k e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.composition.switch_comp_left h.obj h'.obj k.obj (congrArg (·.obj) e) e'
      switch_comp_right := fun h k k' e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.composition.switch_comp_right h.obj k.obj k'.obj (congrArg (·.obj) e) e' }
  associator :=
    { expandR_assoc := fun D E F e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.expandR_assoc D.obj E.obj F.obj e e'
      expandL_assoc := fun D E F e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.expandL_assoc D.obj E.obj F.obj e e'
      expand_middle_assoc := fun D E F e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.expand_middle_assoc D.obj E.obj F.obj e e'
      dewhiskerR_assoc := fun h k E F e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.dewhiskerR_assoc h.obj k.obj E.obj F.obj (congrArg (·.obj) e) e' e''
      dewhiskerL_assoc := fun D E h k e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.dewhiskerL_assoc D.obj E.obj h.obj k.obj (congrArg (·.obj) e) e' e''
      dewhisker_middle_assoc := fun D h k F e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.dewhisker_middle_assoc D.obj h.obj k.obj F.obj
          (congrArg (·.obj) e) e' e''
      switch_whiskerR := fun h k F e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.switch_whiskerR h.obj k.obj F.obj e e'
      switch_whiskerL := fun B h k e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.associator.switch_whiskerL B.obj h.obj k.obj e e' }
  pentagon :=
    { switch_middle := fun h E k e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pentagon.switch_middle h.obj E.obj k.obj e e'
      whiskerAssocR_pentagon := fun h E F G e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pentagon.whiskerAssocR_pentagon h.obj E.obj F.obj G.obj e e' e''
      whiskerAssocL_pentagon := fun B D E k e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pentagon.whiskerAssocL_pentagon B.obj D.obj E.obj k.obj e e' e''
      whiskerAssocM_right := fun D h F G e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pentagon.whiskerAssocM_right D.obj h.obj F.obj G.obj e e' e''
      whiskerAssocM_left := fun B D h F e e' e'' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pentagon.whiskerAssocM_left B.obj D.obj h.obj F.obj e e' e''
      hassoc_pentagon := fun D E F G e e' e'' => agree_of_ι (S := P.one) <| by
        simp only [mapIso_glue]
        exact C.pentagon.hassoc_pentagon D.obj E.obj F.obj G.obj e e' e'' }
  pass :=
    { passL_id := fun D => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pass.passL_id D.obj
      passR_id := fun D => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pass.passR_id D.obj
      passL_comp := fun h k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pass.passL_comp h.obj k.obj (congrArg (·.obj) e)
      passR_comp := fun h k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.pass.passR_comp h.obj k.obj (congrArg (·.obj) e) }
  switchIdentity :=
    { switch_leftId := fun h E e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.switchIdentity.switch_leftId h.obj E.obj e
      switch_rightId := fun D k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.switchIdentity.switch_rightId D.obj k.obj e
      switch_passR := fun h E e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.switchIdentity.switch_passR h.obj E.obj e
      switch_passL := fun D k e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.switchIdentity.switch_passL D.obj k.obj e
      passL_whiskerR := fun h F e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.switchIdentity.passL_whiskerR h.obj F.obj e
      passR_whiskerL := fun B h e => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.switchIdentity.passR_whiskerL B.obj h.obj e }
  identityExpansion :=
    { passL_swap := fun D => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.identityExpansion.passL_swap D.obj
      passR_swap := fun D => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.identityExpansion.passR_swap D.obj
      passL_passR := fun D => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.identityExpansion.passL_passR D.obj
      idExpandL_assoc := fun D E F e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.identityExpansion.idExpandL_assoc D.obj E.obj F.obj e e'
      idExpandR_assoc := fun B D E e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.identityExpansion.idExpandR_assoc B.obj D.obj E.obj e e'
      flip_assoc_left := fun D E F e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.identityExpansion.flip_assoc_left D.obj E.obj F.obj e e'
      flip_assoc_right := fun D E F e e' => agree_of_ι (S := P.two) <| by
        simp only [mapIso_glue]
        exact C.identityExpansion.flip_assoc_right D.obj E.obj F.obj e e' }

end FullPart

end FieldTheoryResults.Dicategory

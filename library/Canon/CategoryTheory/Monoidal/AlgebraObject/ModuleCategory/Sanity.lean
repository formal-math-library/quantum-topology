import Canon.CategoryTheory.Monoidal.AlgebraObject.ModuleCategory

/-!
# Tests for categories of modules

The functor that forgets the module structure determines the associativity of the action: an action
whose associativity has been twisted is not that of a category of modules.
-/

section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet AdditionalLemmas

universe w u

namespace AdditionalLemmas.ModuleCategorySanity

variable {C : SSet.{u}} {μ : MonoidalData C} {A : μ.AlgebraObject}

/-- The class of an invertible edge is an isomorphism. -/
theorem isIso_edgeClass {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) (h : Nonempty e.InvStruct) :
    IsIso (edgeClass e) := by
  obtain ⟨i⟩ := h
  exact ⟨edgeClass i.inv,
    (edgeClass_comp i.homInvId).trans (Truncated.HomotopyCategory.homMk_id _),
    (edgeClass_comp i.invHomId).trans (Truncated.HomotopyCategory.homMk_id _)⟩

/-- Let `β` be another associativity homotopy for the action on a category of modules, with which the
functor that forgets the module structure is linear too. After forgetting, `β` is the given one, up
to homotopy. -/
theorem associator_unique (D : μ.ModuleCategory.{w} A)
    {β : Homotopy ((α_ C C D.cat.carrier).inv ≫ μ.tensor ▷ D.cat.carrier ≫ D.cat.action.act)
      (C ◁ D.cat.action.act ≫ D.cat.action.act)}
    {l : Homotopy (lift (const μ.unit) (𝟙 D.cat.carrier) ≫ D.cat.action.act) (𝟙 _)}
    (h : IsLinear β l μ.associator μ.leftUnitor D.forgetAct) (x y : C _⦋0⦌)
    (m : D.cat.carrier _⦋0⦌) :
    edgeClass ((β.component (x, y, m)).map D.forget) =
      edgeClass ((D.cat.action.associator.component (x, y, m)).map D.forget) := by
  let B := edgeClass (D.forgetAct.component (x, D.cat.action.act.app (op ⦋0⦌) (y, m)))
  let N := mapClass μ.tensor (.id x) (D.forgetAct.component (y, m))
  have hB : Mono B := by
    have : IsIso B := isIso_edgeClass _ (D.forgetAct_invertible _)
    infer_instance
  obtain ⟨i⟩ := D.forgetAct_invertible (y, m)
  have hN : Mono N := SplitMono.mono ⟨_, mapClass_comp_id_right μ.tensor x
    ((edgeClass_comp i.homInvId).trans (Truncated.HomotopyCategory.homMk_id _))⟩
  have e : (edgeClass ((β.component (x, y, m)).map D.forget) ≫ B) ≫ N =
      (edgeClass ((D.cat.action.associator.component (x, y, m)).map D.forget) ≫ B) ≫ N :=
    (Category.assoc _ _ _).trans (((h.associativity x y m).trans
      (D.forgetAct_isLinear.associativity x y m).symm).trans (Category.assoc _ _ _).symm)
  exact hB.right_cancellation _ _ (hN.right_cancellation _ _ e)

end AdditionalLemmas.ModuleCategorySanity

end

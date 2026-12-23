import Canon.CategoryTheory.Action.OrbitCategory.Widening.FurtherChecks

universe u

namespace OrbitCategoryCitations

open CategoryTheory CategoryTheory.OrbitCategory

#check @InducedCategory.full
#check @InducedCategory.faithful
#check @FurtherChecks.toAction_full
#check @FurtherChecks.toAction_faithful
#check @FurtherChecks.toActionDictionaryIso
#check @FurtherChecks.dictionary

/-- The natural isomorphism `toActionDictionaryIso` has the type that the docstring of `toAction`
describes: `toAction` followed by `leftToRight` is isomorphic to `dictionary` followed by the
inclusion of right `G`-sets. -/
example (G : Type u) [Group G] :
    OrbitCategory.toAction ⋙ (FurtherChecks.leftToRight G).functor ≅
      FurtherChecks.dictionary ⋙ FurtherChecks.RightOrbitCategory.toAction :=
  FurtherChecks.toActionDictionaryIso

/-- The components of `toActionDictionaryIso` are `gH ↦ Hg⁻¹`, as the docstring of `toAction`
says. -/
example (G : Type u) [Group G] (H : Subgroup G) (g : G) :
    ((FurtherChecks.toActionDictionaryIso (G := G)).hom.app (of H)).hom (QuotientGroup.mk g : G ⧸ H) =
      (_root_.Quotient.mk'' g⁻¹ : _root_.Quotient (QuotientGroup.rightRel H)) :=
  FurtherChecks.toActionDictionaryIso_hom_app_mk H g

/-- `toAction` is full and faithful by the instances that its docstring names. -/
example (G : Type u) [Group G] :
    (OrbitCategory.toAction (G := G)).Full ∧ (OrbitCategory.toAction (G := G)).Faithful :=
  ⟨FurtherChecks.toAction_full, FurtherChecks.toAction_faithful⟩

end OrbitCategoryCitations

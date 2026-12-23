import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Module categories: linear functors, full subcategories, coends over a point

## Main definitions

* `ComplementaryLemmas.leftLinearOfIso`: a functor isomorphic to a linear one is linear.
* `ComplementaryLemmas.fullSubcategoryAction`: the action on a full subcategory which it preserves.
* `ComplementaryLemmas.coendPointIso`: the coend over a point is the value there.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace ComplementaryLemmas

section Linear

variable {C D D' : Type*} [Category* C] [MonoidalCategory C] [Category* D] [Category* D']
  [MonoidalLeftAction C D] [MonoidalLeftAction C D']

/-- A functor is linear if it has an invertible lax linear structure. -/
abbrev leftLinearOfIsIso (F : D ⥤ D') [F.LaxLeftLinear C]
    (h : ∀ (c : C) (d : D), IsIso (Functor.LaxLeftLinear.μₗ F c d)) : F.LeftLinear C where
  δₗ c d := inv (Functor.LaxLeftLinear.μₗ F c d)
  δₗ_naturality_left f d := by
    rw [IsIso.comp_inv_eq, Category.assoc, Functor.LaxLeftLinear.μₗ_naturality_left,
      IsIso.inv_hom_id_assoc]
  δₗ_naturality_right c _ _ f := by
    rw [IsIso.comp_inv_eq, Category.assoc, Functor.LaxLeftLinear.μₗ_naturality_right,
      IsIso.inv_hom_id_assoc]
  δₗ_associativity c c' d := by
    rw [← cancel_epi (Functor.LaxLeftLinear.μₗ F (c ⊗ c') d), IsIso.hom_inv_id_assoc,
      Functor.LaxLeftLinear.μₗ_associativity_assoc, IsIso.hom_inv_id_assoc,
      ← actionHomRight_comp, IsIso.hom_inv_id, actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv d := by rw [IsIso.eq_comp_inv, Functor.LaxLeftLinear.μₗ_unitality_inv]
  μₗ_comp_δₗ c d := IsIso.hom_inv_id _
  δₗ_comp_μₗ c d := IsIso.inv_hom_id _

/-- A functor isomorphic to a linear one is linear. -/
abbrev leftLinearOfIso {F G : D ⥤ D'} (e : F ≅ G) [F.LeftLinear C] : G.LeftLinear C :=
  letI : G.LaxLeftLinear C :=
    { μₗ := fun c d ↦ c ⊴ₗ e.inv.app d ≫ Functor.LaxLeftLinear.μₗ F c d ≫ e.hom.app (c ⊙ₗ d)
      μₗ_naturality_left := fun f d ↦ by
        rw [Category.assoc, Category.assoc, ← e.hom.naturality, ← action_exchange_assoc,
          Functor.LaxLeftLinear.μₗ_naturality_left_assoc]
      μₗ_naturality_right := fun c _ _ f ↦ by
        rw [Category.assoc, Category.assoc, ← e.hom.naturality, ← actionHomRight_comp_assoc,
          e.inv.naturality, actionHomRight_comp_assoc,
          Functor.LaxLeftLinear.μₗ_naturality_right_assoc]
      μₗ_associativity := fun c c' d ↦ by
        rw [Category.assoc, Category.assoc, ← e.hom.naturality,
          Functor.LaxLeftLinear.μₗ_associativity_assoc]
        have h : c ⊴ₗ e.hom.app (c' ⊙ₗ d) ≫ c ⊴ₗ e.inv.app (c' ⊙ₗ d) = 𝟙 _ := by
          rw [← actionHomRight_comp, Iso.hom_inv_id_app, actionHomRight_id]
        simp [reassoc_of% h]
      μₗ_unitality := fun d ↦ by
        rw [Category.assoc, Category.assoc, ← e.hom.naturality]
        simp }
  leftLinearOfIsIso G fun c d ↦ inferInstanceAs (IsIso (_ ≫ _ ≫ _))

/-- The action on a full subcategory which is stable under it. -/
abbrev fullSubcategoryAction (Q : ObjectProperty D) (hQ : ∀ (c : C) d, Q d → Q (c ⊙ₗ d)) :
    MonoidalLeftAction C Q.FullSubcategory where
  actionObj c d := ⟨c ⊙ₗ d.obj, hQ c _ d.property⟩
  actionHomLeft f d := ObjectProperty.homMk (f ⊵ₗ d.obj)
  actionHomRight c _ _ f := ObjectProperty.homMk (c ⊴ₗ f.hom)
  actionHom f g := ObjectProperty.homMk (f ⊙ₗₘ g.hom)
  actionAssocIso c c' d := Q.isoMk (αₗ c c' d.obj)
  actionUnitIso d := Q.isoMk (λₗ d.obj)
  actionHom_def _ _ := Q.hom_ext (MonoidalLeftAction.actionHom_def _ _)
  actionHomRight_id _ _ := Q.hom_ext (actionHomRight_id _ _)
  id_actionHomLeft _ _ := Q.hom_ext (id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := Q.hom_ext (actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality _ _ _ := Q.hom_ext (actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ := Q.hom_ext (actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft _ _ _ _ _ := Q.hom_ext (whiskerLeft_actionHomLeft _ _ _)
  whiskerRight_actionHomLeft _ _ _ := Q.hom_ext (whiskerRight_actionHomLeft _ _ _)
  associator_actionHom _ _ _ _ := Q.hom_ext (associator_actionHom _ _ _ _)
  leftUnitor_actionHom _ _ := Q.hom_ext (leftUnitor_actionHom _ _)
  rightUnitor_actionHom _ _ := Q.hom_ext (rightUnitor_actionHom _ _)

/-- The restriction of a linear functor to a stable full subcategory is linear. -/
abbrev leftLinearRestrict (F : D ⥤ D') [F.LeftLinear C] (Q : ObjectProperty D)
    (hQ : ∀ (c : C) d, Q d → Q (c ⊙ₗ d)) :
    letI := fullSubcategoryAction Q hQ
    (Q.ι ⋙ F).LeftLinear C :=
  letI := fullSubcategoryAction Q hQ
  { μₗ := fun c d ↦ Functor.LaxLeftLinear.μₗ F c d.obj
    μₗ_naturality_left := fun f d ↦ Functor.LaxLeftLinear.μₗ_naturality_left F f d.obj
    μₗ_naturality_right := fun c _ _ f ↦ Functor.LaxLeftLinear.μₗ_naturality_right F c f.hom
    μₗ_associativity := fun c c' d ↦ Functor.LaxLeftLinear.μₗ_associativity F c c' d.obj
    μₗ_unitality := fun d ↦ Functor.LaxLeftLinear.μₗ_unitality F d.obj
    δₗ := fun c d ↦ Functor.OplaxLeftLinear.δₗ F c d.obj
    δₗ_naturality_left := fun f d ↦ Functor.OplaxLeftLinear.δₗ_naturality_left F f d.obj
    δₗ_naturality_right := fun c _ _ f ↦ Functor.OplaxLeftLinear.δₗ_naturality_right F c f.hom
    δₗ_associativity := fun c c' d ↦ Functor.OplaxLeftLinear.δₗ_associativity F c c' d.obj
    δₗ_unitality_inv := fun d ↦ Functor.OplaxLeftLinear.δₗ_unitality_inv F d.obj
    μₗ_comp_δₗ := fun c d ↦ Functor.LeftLinear.μₗ_comp_δₗ F c d.obj
    δₗ_comp_μₗ := fun c d ↦ Functor.LeftLinear.δₗ_comp_μₗ F c d.obj }

/-- The functor `- ⊗ d` is linear over the monoidal category. -/
abbrev tensorRightLinear [MonoidalCategory D] (d : D) : (tensorRight d).LeftLinear D where
  μₗ c x := (α_ c x d).inv
  δₗ c x := (α_ c x d).hom
  μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
  δₗ_comp_μₗ _ _ := Iso.hom_inv_id _

end Linear

section Point

variable {J C : Type*} [Category* J] [Unique J] [Quiver.IsThin J] [Category* C]

/-- The map from the values of a bifunctor on a point to the only one. -/
abbrev pointHom (F : Jᵒᵖ ⥤ J ⥤ C) (j : J) :
    (F.obj (.op j)).obj j ⟶ (F.obj (.op default)).obj default :=
  eqToHom (by rw [Unique.eq_default j])

/-- These maps are a cowedge. -/
theorem map_pointHom (F : Jᵒᵖ ⥤ J ⥤ C) ⦃i j : J⦄ (g : i ⟶ j) :
    (F.map g.op).app i ≫ pointHom F i = (F.obj (.op j)).map g ≫ pointHom F j := by
  obtain rfl : i = j := Subsingleton.elim _ _
  obtain rfl : g = 𝟙 i := Subsingleton.elim _ _
  simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- The coend over a point is the value there. -/
@[simps]
def coendPointIso (F : Jᵒᵖ ⥤ J ⥤ C) [HasCoend F] :
    coend F ≅ (F.obj (.op default)).obj default where
  hom := coend.desc (pointHom F) (map_pointHom F)
  inv := coend.ι F _
  hom_inv_id := coend.hom_ext fun j ↦ by
    obtain rfl := Unique.eq_default j
    rw [coend.ι_desc_assoc, pointHom, eqToHom_refl, Category.id_comp, Category.comp_id]
  inv_hom_id := coend.ι_desc (pointHom F) (map_pointHom F) _

/-- The coend over a point is the value there, naturally. -/
theorem map_coendPointIso {F G : Jᵒᵖ ⥤ J ⥤ C} [HasCoend F] [HasCoend G] (f : F ⟶ G) :
    coend.map f ≫ (coendPointIso G).hom =
      (coendPointIso F).hom ≫ (f.app (.op default)).app default :=
  coend.hom_ext fun j ↦ by
    obtain rfl := Unique.eq_default j
    rw [coendPointIso_hom, coendPointIso_hom, coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc,
      pointHom, pointHom, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end Point

end ComplementaryLemmas

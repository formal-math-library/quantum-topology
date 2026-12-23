import Mathlib.CategoryTheory.Category.Cat.Adjunction
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace CategoryTheory

namespace Limits

abbrev HasWeightedColimit {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]
    (W : Jᵒᵖ ⥤ Type w) (F : J ⥤ C) : Prop :=
  HasWeightedLimit W F.op

end Limits

namespace Functor

variable {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]

section

variable (W : Jᵒᵖ ⥤ Type w) (F : J ⥤ C) [HasWeightedColimit W F]

noncomputable def weightedColimObjObj : C :=
  unop (W.weightedLimObjObj F.op)

noncomputable def weightedColimObjObjι ⦃j : J⦄ (x : W.obj (op j)) :
    F.obj j ⟶ W.weightedColimObjObj F :=
  (W.weightedLimObjObjπ F.op x).unop

noncomputable def weightedColimToColimit [HasColimit F] : W.weightedColimObjObj F ⟶ colimit F :=
  ((W.isLimitWeightedLimCone F.op).lift (Z := op (colimit F))
    (fun j _ ↦ (colimit.ι F j.unop).op)
    (fun _ _ _ f ↦ congrArg Quiver.Hom.op (colimit.w F f.unop))).unop

end

noncomputable def weightedColimFlipObjMap {W W' : Jᵒᵖ ⥤ Type w} (g : W ⟶ W') (F : J ⥤ C)
    [HasWeightedColimit W F] [HasWeightedColimit W' F] :
    W.weightedColimObjObj F ⟶ W'.weightedColimObjObj F :=
  (weightedLimFlipObjMap g F.op).unop

noncomputable def limitToWeightedLim (W : J ⥤ Type w) (F : J ⥤ C) [HasWeightedLimit W F]
    [HasLimit F] : limit F ⟶ W.weightedLimObjObj F :=
  (W.isLimitWeightedLimCone F).lift (fun j _ ↦ limit.π F j) (fun _ _ _ f ↦ limit.w F f)

end Functor

namespace Limits

variable (J : Type u) [Category.{v} J] (C : Type u') [Category.{v'} C]

@[simps]
noncomputable def weightedLim [∀ (W : J ⥤ Type w) (F : J ⥤ C), HasWeightedLimit W F] :
    (J ⥤ Type w)ᵒᵖ ⥤ (J ⥤ C) ⥤ C where
  obj W :=
    { obj F := W.unop.weightedLimObjObj F
      map f := W.unop.weightedLimObjMap f
      map_comp f g := Functor.weightedLimObjMap_comp _ f g }
  map g := { app F := Functor.weightedLimFlipObjMap g.unop F }

@[simps]
noncomputable def weightedColim [∀ (W : Jᵒᵖ ⥤ Type w) (F : J ⥤ C), HasWeightedColimit W F] :
    (Jᵒᵖ ⥤ Type w) ⥤ (J ⥤ C) ⥤ C where
  obj W :=
    { obj F := W.weightedColimObjObj F
      map f := (W.weightedLimObjMap (NatTrans.op f)).unop
      map_id F := by
        simp only [Functor.weightedColimObjObj, NatTrans.op_id, Functor.weightedLimObjMap_id,
          unop_id]
      map_comp f g := by
        simp only [Functor.weightedColimObjObj, NatTrans.op_comp, Functor.weightedLimObjMap_comp,
          unop_comp] }
  map := fun {W₁ W₂} g ↦
    { app F := Functor.weightedColimFlipObjMap g F
      naturality F₁ F₂ f := by
        change (Functor.weightedLimFlipObjMap g F₂.op ≫ W₁.weightedLimObjMap (NatTrans.op f)).unop =
          (W₂.weightedLimObjMap (NatTrans.op f) ≫ Functor.weightedLimFlipObjMap g F₁.op).unop
        congr 1
        ext
        simp only [Functor.op_obj, Category.assoc, Functor.weightedLimObjMap_π, NatTrans.op_app,
          Functor.weightedLimObjObjMap_π_assoc, Functor.weightedLimObjObjMap_π] }
  map_id W := by
    ext F
    exact congrArg Quiver.Hom.unop (Functor.weightedLimFlipObjMap_id (W := W) F.op)
  map_comp f g := by
    ext F
    exact congrArg Quiver.Hom.unop (Functor.weightedLimFlipObjMap_comp f g F.op).symm

end Limits

namespace CategoryOfElements

def πOp {C : Type u} [Category.{v} C] (W : Cᵒᵖ ⥤ Type w) : W.Elementsᵒᵖ ⥤ C :=
  (π W).leftOp

@[simps]
def presheafToOver (C : Type u) [SmallCategory C] : (Cᵒᵖ ⥤ Type u) ⥤ Over (Cat.of C) where
  obj W := Over.mk (πOp W).toCatHom
  map α := Over.homMk (map α).op.toCatHom rfl

def overToPresheafSections (C : Type u) [SmallCategory C] :
    Over (Cat.of C) ⥤ (Cᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft Cᵒᵖ (Over (Cat.of C))ᵒᵖ (Type u)).obj
    (yoneda ⋙ presheafToOver C).op

noncomputable def overToPresheafColimit (C : Type u) [SmallCategory C] :
    Over (Cat.of C) ⥤ (Cᵒᵖ ⥤ Type u) where
  obj X := colimit (X.hom.toFunctor ⋙ (yoneda : C ⥤ Cᵒᵖ ⥤ Type u))
  map {X Y} f :=
    colimMap (eqToHom (show X.hom.toFunctor ⋙ (yoneda : C ⥤ Cᵒᵖ ⥤ Type u) =
        f.left.toFunctor ⋙ Y.hom.toFunctor ⋙ (yoneda : C ⥤ Cᵒᵖ ⥤ Type u) from
      congrArg (fun F : X.left ⥤ C ↦ F ⋙ yoneda) (congrArg Cat.Hom.toFunctor (Over.w f)).symm)) ≫
      colimit.pre (Y.hom.toFunctor ⋙ (yoneda : C ⥤ Cᵒᵖ ⥤ Type u)) f.left.toFunctor
  map_id X := by
    apply colimit.hom_ext
    intro i
    simp only [ι_colimMap_assoc, colimit.ι_pre, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp f g := by
    apply colimit.hom_ext
    intro i
    simp only [ι_colimMap_assoc, colimit.ι_pre, colimit.ι_pre_assoc, eqToHom_app,
      Category.assoc, eqToHom_trans_assoc]
    rfl

end CategoryOfElements

end CategoryTheory

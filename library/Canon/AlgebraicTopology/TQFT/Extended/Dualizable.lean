import Canon.CategoryTheory.Bicategory.Linear.TwoVect
import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Canon.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.BigOperators.Group.Finset.Defs


namespace CategoryTheory

universe v u v' u' w₁ v₁ u₁

section FlipPlumbing

namespace Functor

variable {k : Type w₁} [Field k]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [CategoryTheory.Linear k C']
  {D' : Type u'} [Category.{v'} D'] [Preadditive D'] [CategoryTheory.Linear k D']
  {V : Type u₁} [Category.{v₁} V] [Preadditive V] [CategoryTheory.Linear k V]

instance flip_obj_additive (E : C' ⥤ D' ⥤ V) [E.Additive] (B : D') : (E.flip.obj B).Additive where
  map_add {_ _ f g} := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.map_add, NatTrans.app_add]

instance flip_obj_linear (E : C' ⥤ D' ⥤ V) [E.Additive] [E.Linear k] (B : D') :
    (E.flip.obj B).Linear k where
  map_smul f r := by
    simp only [Functor.flip_obj_obj, Functor.flip_obj_map, Functor.map_smul, NatTrans.app_smul]

end Functor

end FlipPlumbing

namespace TwoVect

open scoped TensorProduct

variable {k : Type w₁} [Field k]

section Retract

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear k Q]
  {n : ℕ} (p : Fin n → P) (q : Fin n → Q) (e : ∀ i j, (q i ⟶ q j) ⊗[k] (p i ⟶ p j))
  (F G : Q ⥤ ModuleCat.{w₁} k) [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]

noncomputable def retractAction (Z : P) :
    (∀ i, F.obj (q i) ⊗[k] (Z ⟶ p i)) →ₗ[k] ∀ i, F.obj (q i) ⊗[k] (Z ⟶ p i) :=
  LinearMap.pi fun j => ∑ i,
    TensorProduct.lift ((TensorProduct.mapBilinear (.id k) _ _ _ _).compl₁₂
      ((ModuleCat.homLinearEquiv (S := k)).toLinearMap ∘ₗ F.mapLinearMap k)
      (Linear.comp (S := k) Z (p i) (p j)).flip) (e i j) ∘ₗ LinearMap.proj i

noncomputable def retractHom (Z : P) : Submodule k (∀ i, F.obj (q i) ⊗[k] (Z ⟶ p i)) :=
  LinearMap.range (retractAction p q e F Z)

noncomputable def retractHomMap {Z Z' : P} (g : Z' ⟶ Z) :
    retractHom p q e F Z →ₗ[k] retractHom p q e F Z' :=
  (LinearMap.piMap fun i => TensorProduct.map LinearMap.id (Linear.leftComp k (p i) g)).restrict
    (by
      rintro _ ⟨y, rfl⟩
      refine ⟨LinearMap.piMap (fun i => TensorProduct.map LinearMap.id
        (Linear.leftComp k (p i) g)) y, funext fun j => ?_⟩
      simp only [retractAction, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_piMap, Pi.map_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize e i j = t
      generalize y i = s
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
      | tmul φ ψ =>
        induction s using TensorProduct.induction_on with
        | zero =>
          simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, Functor.mapLinearMap_apply,
            ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, Functor.mapAddHom_apply,
            ModuleCat.homLinearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
            EquivLike.coe_coe, ModuleCat.homAddEquiv_apply, TensorProduct.mapBilinear_apply,
            map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul v h =>
          simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, Functor.mapLinearMap_apply,
            ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, Functor.mapAddHom_apply,
            ModuleCat.homLinearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
            EquivLike.coe_coe, ModuleCat.homAddEquiv_apply, TensorProduct.mapBilinear_apply,
            Linear.leftComp, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.flip_apply, Linear.comp_apply, Category.assoc])

noncomputable def retractHomNatTrans (α : F ⟶ G) (Z : P) :
    retractHom p q e F Z →ₗ[k] retractHom p q e G Z :=
  (LinearMap.piMap fun i => TensorProduct.map (α.app (q i)).hom LinearMap.id).restrict
    (by
      rintro _ ⟨y, rfl⟩
      refine ⟨LinearMap.piMap (fun i => TensorProduct.map (α.app (q i)).hom LinearMap.id) y,
        funext fun j => ?_⟩
      simp only [retractAction, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_piMap, Pi.map_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize e i j = t
      generalize y i = s
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
      | tmul φ ψ =>
        induction s using TensorProduct.induction_on with
        | zero =>
          simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, Functor.mapLinearMap_apply,
            ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, Functor.mapAddHom_apply,
            ModuleCat.homLinearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
            EquivLike.coe_coe, ModuleCat.homAddEquiv_apply, TensorProduct.mapBilinear_apply,
            map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul v h =>
          simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, Functor.mapLinearMap_apply,
            ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, Functor.mapAddHom_apply,
            ModuleCat.homLinearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
            EquivLike.coe_coe, ModuleCat.homAddEquiv_apply, TensorProduct.mapBilinear_apply,
            TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.flip_apply,
            Linear.comp_apply, Linear.leftComp_apply, NatTrans.naturality_apply])

end Retract

structure UnitCounitData (C : CauchyCompleteLinCat.{w₁, v₁, u₁} k) where
  D : CauchyCompleteLinCat.{w₁, v₁, u₁} k
  n : ℕ
  X : Fin n → C.carrier
  Y : Fin n → D.carrier
  e (i j : Fin n) : (Y i ⟶ Y j) ⊗[k] (X i ⟶ X j)
  e_idem (i l : Fin n) : ∑ j, TensorProduct.lift
    ((TensorProduct.mapBilinear (.id k) _ _ _ _).compl₁₂ (Linear.comp (S := k) (Y i) (Y j) (Y l))
      (Linear.comp (S := k) (X i) (X j) (X l))) (e i j) (e j l) = e i l
  E : C.carrier ⥤ D.carrier ⥤ FGModuleCat.{w₁, w₁} k
  [additive : E.Additive]
  [linear : E.Linear k]
  [obj_additive : ∀ A, (E.obj A).Additive]
  [obj_linear : ∀ A, (E.obj A).Linear k]
  zigzagC (A Z : C.carrier) :
    retractHom X Y e (E.obj A ⋙ forget₂ _ (ModuleCat.{w₁} k)) Z ≃ₗ[k] (Z ⟶ A)
  zigzagC_comp (A : C.carrier) {Z Z' : C.carrier} (g : Z' ⟶ Z)
      (x : retractHom X Y e (E.obj A ⋙ forget₂ _ (ModuleCat.{w₁} k)) Z) :
    zigzagC A Z' (retractHomMap X Y e _ g x) = g ≫ zigzagC A Z x
  zigzagC_map {A A' : C.carrier} (f : A ⟶ A') (Z : C.carrier)
      (x : retractHom X Y e (E.obj A ⋙ forget₂ _ (ModuleCat.{w₁} k)) Z) :
    zigzagC A' Z (retractHomNatTrans X Y e _ _ (Functor.whiskerRight (E.map f) (forget₂ _ _)) Z x)
      = zigzagC A Z x ≫ f
  zigzagD (B Z : D.carrier) :
    retractHom Y X (fun i j => TensorProduct.comm k _ _ (e i j))
      (E.flip.obj B ⋙ forget₂ _ (ModuleCat.{w₁} k)) Z ≃ₗ[k] (Z ⟶ B)
  zigzagD_comp (B : D.carrier) {Z Z' : D.carrier} (g : Z' ⟶ Z)
      (x : retractHom Y X (fun i j => TensorProduct.comm k _ _ (e i j))
        (E.flip.obj B ⋙ forget₂ _ (ModuleCat.{w₁} k)) Z) :
    zigzagD B Z' (retractHomMap Y X _ _ g x) = g ≫ zigzagD B Z x
  zigzagD_map {B B' : D.carrier} (f : B ⟶ B') (Z : D.carrier)
      (x : retractHom Y X (fun i j => TensorProduct.comm k _ _ (e i j))
        (E.flip.obj B ⋙ forget₂ _ (ModuleCat.{w₁} k)) Z) :
    zigzagD B' Z
      (retractHomNatTrans Y X _ _ _ (Functor.whiskerRight (E.flip.map f) (forget₂ _ _)) Z x)
      = zigzagD B Z x ≫ f

attribute [instance] UnitCounitData.additive UnitCounitData.linear UnitCounitData.obj_linear
  UnitCounitData.obj_additive

variable {C : CauchyCompleteLinCat.{w₁, v₁, u₁} k}

noncomputable def UnitCounitData.homJ (W : UnitCounitData C)
    (F : W.D.carrier ⥤ FGModuleCat.{w₁, w₁} k) [F.Additive] [F.Linear k] (Z : C.carrier) :
    Submodule k (∀ i, (F ⋙ forget₂ _ (ModuleCat.{w₁} k)).obj (W.Y i) ⊗[k] (Z ⟶ W.X i)) :=
  retractHom W.X W.Y W.e (F ⋙ forget₂ _ (ModuleCat.{w₁} k)) Z

abbrev LinearDual (k : Type w₁) [Field k] (Q : Type u') [Category.{v'} Q] [Preadditive Q]
    [Linear k Q] : Type _ :=
  ObjectProperty.FullSubcategory
    (fun F : Q ⥤ FGModuleCat.{w₁, w₁} k => F.Additive ∧ F.Linear k)

instance LinearDual.additive {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear k Q]
    (F : LinearDual k Q) : F.obj.Additive :=
  F.property.1

instance LinearDual.linear {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear k Q]
    (F : LinearDual k Q) : F.obj.Linear k :=
  F.property.2

abbrev UnitCounitData.functorI (W : UnitCounitData C) : C.carrier ⥤ LinearDual k W.D.carrier :=
  ObjectProperty.lift _ W.E fun _ => ⟨inferInstance, inferInstance⟩

noncomputable def UnitCounitData.functorJ (W : UnitCounitData C) :
    LinearDual k W.D.carrier ⥤ C.carrierᵒᵖ ⥤ ModuleCat.{max w₁ v₁} k where
  obj F :=
    { obj Z := ModuleCat.of k (W.homJ F.obj Z.unop)
      map g := ModuleCat.ofHom (retractHomMap W.X W.Y W.e _ g.unop)
      map_id Z := by
        ext x : 2
        refine Subtype.ext (funext fun i => ?_)
        change TensorProduct.map _ _ (x.1 i) = x.1 i
        generalize x.1 i = s
        induction s using TensorProduct.induction_on with
        | zero =>
          simp only [FGModuleCat.obj_carrier, Functor.comp_obj, unop_id, map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul v h =>
          simp only [FGModuleCat.obj_carrier, Functor.comp_obj, Linear.leftComp, unop_id,
            Category.id_comp, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.coe_mk,
            AddHom.coe_mk]
      map_comp g g' := by
        ext x : 2
        refine Subtype.ext (funext fun i => ?_)
        change TensorProduct.map _ _ (x.1 i) = TensorProduct.map _ _ (TensorProduct.map _ _ (x.1 i))
        generalize x.1 i = s
        induction s using TensorProduct.induction_on with
        | zero =>
          simp only [FGModuleCat.obj_carrier, Functor.comp_obj, unop_comp, map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul v h =>
          simp only [FGModuleCat.obj_carrier, Functor.comp_obj, Linear.leftComp, unop_comp,
            Category.assoc, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.coe_mk,
            AddHom.coe_mk] }
  map {F G} α :=
    { app Z := ModuleCat.ofHom
        (retractHomNatTrans W.X W.Y W.e _ _ (Functor.whiskerRight α.hom (forget₂ _ _)) Z.unop)
      naturality Z Z' g := by
        ext x : 2
        refine Subtype.ext (funext fun i => ?_)
        change TensorProduct.map _ _ (TensorProduct.map _ _ (x.1 i)) =
          TensorProduct.map _ _ (TensorProduct.map _ _ (x.1 i))
        generalize x.1 i = s
        induction s using TensorProduct.induction_on with
        | zero =>
          simp only [FGModuleCat.obj_carrier, Functor.comp_obj, Functor.whiskerRight_app, map_zero]
        | add s s' hs hs' => simp only [map_add, hs, hs']
        | tmul v h =>
          simp only [FGModuleCat.obj_carrier, Functor.comp_obj, Functor.whiskerRight_app,
            TensorProduct.map_tmul, LinearMap.id_coe, id_eq, Linear.leftComp_apply] }
  map_id F := by
    refine NatTrans.ext (funext fun Z => ?_)
    ext x : 2
    refine Subtype.ext (funext fun i => ?_)
    change TensorProduct.map _ _ (x.1 i) = x.1 i
    generalize x.1 i = s
    induction s using TensorProduct.induction_on with
    | zero =>
      simp only [FGModuleCat.obj_carrier, Functor.comp_obj, ObjectProperty.FullSubcategory.id_hom,
        Functor.whiskerRight_id', NatTrans.id_app, ModuleCat.hom_id, TensorProduct.map_id,
        LinearMap.id_coe, id_eq]
    | add s s' hs hs' => simp only [map_add, hs, hs']
    | tmul v h =>
      simp only [FGModuleCat.obj_carrier, Functor.comp_obj, ObjectProperty.FullSubcategory.id_hom,
        Functor.whiskerRight_id', NatTrans.id_app, ModuleCat.hom_id, TensorProduct.map_id,
        LinearMap.id_coe, id_eq]
  map_comp α β := by
    refine NatTrans.ext (funext fun Z => ?_)
    ext x : 2
    refine Subtype.ext (funext fun i => ?_)
    change TensorProduct.map _ _ (x.1 i) = TensorProduct.map _ _ (TensorProduct.map _ _ (x.1 i))
    generalize x.1 i = s
    induction s using TensorProduct.induction_on with
    | zero =>
      simp only [FGModuleCat.obj_carrier, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom,
        Functor.whiskerRight_comp, NatTrans.comp_app, Functor.whiskerRight_app, ModuleCat.hom_comp,
        map_zero]
    | add s s' hs hs' => simp only [map_add, hs, hs']
    | tmul v h =>
      simp only [FGModuleCat.obj_carrier, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom,
        Functor.whiskerRight_comp, NatTrans.comp_app, Functor.whiskerRight_app, ModuleCat.hom_comp,
        TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]

end TwoVect

end CategoryTheory

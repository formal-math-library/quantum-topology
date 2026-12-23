import Canon.Lemmas.Checks.FunctorSpace.DirectionSpace
import Canon.Lemmas.Checks.FunctorSpace.Powers

/-!
# Maps into powers

Maps out of a diagram of sets `U` into the power of a diagram `Y` by the diagram represented by `c`
are the maps out of the product of the two.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite

universe u

namespace Checks.FunctorSpace

open HigherCat HigherFusion

variable {C : Type} [SmallCategory C] {c : C} {Y : C ⥤ SSet.{u}} {U V : C ⥤ Type u}

/-- The map out of the product given by a map into a power. -/
def gluedMap {q : SimplexCategoryᵒᵖ} (s : U ⟶ (powerAt c Y).flip.obj q) :
    pairShape c U ⟶ Y.flip.obj q where
  app e := ↾fun x => shapeSpace.value (P := pairShape c (corepresented.{u} e)) (H := Y)
    (s.app e x.2) (d := e) (x.1, ULift.up (𝟙 e))
  naturality e e' g := by
    refine ConcreteCategory.hom_ext _ _ fun (x : (c ⟶ e) × U.obj e) => ?_
    refine (congrArg (fun r : (shapeSpace (pairShape c (corepresented.{u} e')) Y).obj q =>
      shapeSpace.value r (d := e') (x.1 ≫ g, ULift.up (𝟙 e')))
        (NatTrans.naturality_apply s g x.2)).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (s.app e x.2 : pairShape c (corepresented.{u} e) ⟶ Y.flip.obj q) g
      ((x.1, ULift.up (𝟙 e)) : (pairShape c (corepresented.{u} e)).obj e))
    exact congrArg (fun k => shapeSpace.value (P := pairShape c (corepresented.{u} e)) (H := Y)
      (s.app e x.2) (d := e') (x.1 ≫ g, ULift.up k))
        ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- **Maps into a power** by a represented diagram are the maps out of the product with it. -/
def shapePowerIso (c : C) (Y : C ⥤ SSet.{u}) (U : C ⥤ Type u) :
    shapeSpace U (powerAt c Y) ≅ shapeSpace (pairShape c U) Y :=
  NatIso.ofComponents (fun q => Equiv.toIso
    { toFun := gluedMap
      invFun := fun r =>
        { app := fun a => ↾fun x => pairShape.map c (ofElement x) ≫ r
          naturality := fun a b f => by
            refine ConcreteCategory.hom_ext _ _ fun x => shapeSpace.hom_ext fun e z => ?_
            exact congrArg (fun y => shapeSpace.value (P := pairShape c U) (H := Y) r (d := e)
              (z.1, y)) (ConcreteCategory.congr_hom (U.map_comp f z.2.down) x).symm }
      left_inv := fun s => by
        refine shapeSpace.hom_ext fun a x => shapeSpace.hom_ext fun e z => ?_
        refine (congrArg (fun r : (shapeSpace (pairShape c (corepresented.{u} e)) Y).obj q =>
          shapeSpace.value r (d := e) (z.1, ULift.up (𝟙 e)))
            (NatTrans.naturality_apply (s : U ⟶ (powerAt c Y).flip.obj q) z.2.down x)).trans ?_
        exact congrArg (fun k => shapeSpace.value (P := pairShape c (corepresented.{u} a)) (H := Y)
          (s.app a x) (d := e) (z.1, ULift.up k)) (Category.comp_id z.2.down)
      right_inv := fun r => by
        refine shapeSpace.hom_ext fun e x => ?_
        exact congrArg (fun y => shapeSpace.value (P := pairShape c U) (H := Y) r (d := e) (x.1, y))
          (ConcreteCategory.congr_hom (U.map_id e) x.2) })
    (fun θ => rfl)

/-- The identification is natural in the diagram of sets. -/
theorem res_comp_shapePowerIso (α : U ⟶ V) :
    shapeSpace.res α (powerAt c Y) ≫ (shapePowerIso c Y U).hom =
      (shapePowerIso c Y V).hom ≫ shapeSpace.res (pairShape.map c α) Y :=
  rfl

end Checks.FunctorSpace

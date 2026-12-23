import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Maps of diagrams given where there are simplices

A map of diagrams of simplicial sets which is given as soon as a condition holds, the condition
holding whenever the source has a simplex, is a map of the diagrams.

## Main definitions

* `CobordismGeneral.mapOfSimplices`: the map.
-/

open CategoryTheory Opposite

universe v u w

namespace CobordismGeneral

variable {C : Type u} [Category.{v} C] {X Y : C ⥤ SSet.{w}} {p : Prop}
  (h : ∀ ⦃c : C⦄ ⦃l : SimplexCategoryᵒᵖ⦄, (X.obj c).obj l → p) (Φ : p → (X ⟶ Y))

/-- A map of diagrams which is given as soon as a condition holds, the condition holding at every
simplex. -/
def mapOfSimplices : X ⟶ Y where
  app c :=
    { app := fun l ↦ ↾fun y ↦ ((Φ (h y)).app c).app l y
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        NatTrans.naturality_apply ((Φ (h y)).app c) f y }
  naturality _ _ g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app ((Φ (h y)).naturality g) l) y

/-- It is the map given under the condition. -/
theorem mapOfSimplices_eq (hp : p) : mapOfSimplices h Φ = Φ hp :=
  rfl

end CobordismGeneral

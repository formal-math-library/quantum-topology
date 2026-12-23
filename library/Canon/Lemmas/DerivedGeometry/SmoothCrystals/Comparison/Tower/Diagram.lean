import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Functor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# A point and the tower of its principal parts

For the criterion over towers the thickenings of a point `z` are indexed with a shift: the member
`m + 1` is the thickening of order `m`, as is the member `0`.  With `z` adjoined in front they
form a diagram of points, whose models receive that of `z`.

## Main definitions

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.shiftedTower z`: the tower;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.towerDiagram z`: the diagram;
* `DerivedGeometry.SmoothCrystals.PointModels.towerStructureMap Q z`: the maps from the model.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

namespace ClassicalPoint

variable (z : ClassicalPoint k R)

/-- The maps of thickenings lowering the order. -/
def lowerOrder {m n : ℕ} (h : n ≤ m) : z.towerObj m ⟶ z.towerObj n :=
  (z.exists_fromTower (z.towerObj n) (eq_bot_iff.2
    ((Ideal.pow_le_pow_right (Nat.succ_le_succ h)).trans (z.pow_towerObj n).le))).some

/-- The tower of thickenings, the member `m + 1` of order `m`. -/
def shiftedTower : ℕᵒᵖ ⥤ StructuredArrow z (Under.forget (universal k R)) where
  obj m := z.towerObj (m.unop - 1)
  map h := z.lowerOrder (Nat.sub_le_sub_right (leOfHom h.unop) 1)
  map_id _ := z.tower_hom_ext _ _
  map_comp _ _ := z.tower_hom_ext _ _

/-- The tower of thickenings, on the index of towers. -/
def towerArrows :
    AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ StructuredArrow z (Under.forget (universal k R)) :=
  AsSmall.down ⋙ z.shiftedTower

/-- The index of the tower with the point adjoined in front. -/
abbrev TowerIndex : Type (u + 1) :=
  WithInitial (AsSmall.{u + 1, 0, 0} ℕᵒᵖ)

/-- The point and its thickenings, as a diagram of points. -/
def towerDiagram : TowerIndex.{u} ⥤ ClassicalPoint k R :=
  WithInitial.lift (z.towerArrows ⋙ StructuredArrow.proj _ _ ⋙ Under.forget _)
    (fun n => (z.towerArrows.obj n).hom) fun _ _ f => StructuredArrow.w (z.towerArrows.map f)

/-- The diagram on nerves. -/
def towerMap : nerve TowerIndex.{u} ⟶ nerve (ClassicalPoint k R) :=
  nerveMap (z.towerDiagram ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ InfinityCat.nerveOfAsSmall _

/-- The tower of structured arrows on nerves. -/
def towerArrowsMap : nerve (AsSmall.{u + 1, 0, 0} ℕᵒᵖ) ⟶
    nerve (StructuredArrow z (Under.forget (universal k R))) :=
  nerveMap (z.towerArrows ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ InfinityCat.nerveOfAsSmall _

end ClassicalPoint

namespace PointModels

variable (Q : PointModels k R) (z : ClassicalPoint k R)

/-- The models of the diagram receive that of the point. -/
def towerStructureMap :
    (Functor.const ClassicalPoint.TowerIndex.{u}).obj (Q.alg.obj z).1 ⟶
      (z.towerDiagram ⋙ Q.alg) ⋙ inducedFunctor _ where
  app j := ((z.towerDiagram ⋙ Q.alg).map (WithInitial.starInitial.to j)).hom
  naturality i j g := by
    refine (Category.id_comp _).trans ?_
    change _ = ((z.towerDiagram ⋙ Q.alg).map (WithInitial.starInitial.to i) ≫
      (z.towerDiagram ⋙ Q.alg).map g).hom
    rw [← Functor.map_comp, WithInitial.starInitial.to_comp]

end PointModels

end DerivedGeometry.SmoothCrystals

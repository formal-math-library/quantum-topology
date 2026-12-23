/-
The décalage of a map of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StrictShift
import Canon.Lemmas.HigherCat.LoopDelooping

/-!
# The décalage of a map

A map of targets gives one of the décalages at their units, which on the shifted cells is the
map itself.

## Main definitions

* `FusionFieldTheory.Codiagonal.decalageMap`: the map of décalages.

## Main results

* `FusionFieldTheory.Codiagonal.decalageMap_decalageShift`: it commutes with the shifted cells.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat
open CobordismLow.Local (Index)
open FusionFieldTheory.CircleValue (decalageShift)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : C ⟶ C')

/-- The map of cells at moved indices. -/
abbrev cellsOf (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) :
    cellsAt C K ⟶ cellsAt C' K :=
  Functor.whiskerLeft (onLevels K) (Functor.uncurry.map F)

/-- The map of objects over no label. -/
def unitOf : (Functor.const (Index 2)).obj ((C.obj (0 : ℕ)).obj (op pointIndex)) ⟶
    (Functor.const (Index 2)).obj ((C'.obj (0 : ℕ)).obj (op pointIndex)) :=
  (Functor.const (Index 2)).map ((F.app (0 : ℕ)).app (op pointIndex))

/-- A pair of maps of diagrams. -/
abbrev pairOf {J : Type} [Category J] {A B A' B' : J ⥤ SSet.{0}} (a : A ⟶ A') (b : B ⟶ B') :
    A ⊗ B ⟶ A' ⊗ B' :=
  a ⊗ₘ b

/-- The maps commute with the maps of moved indices. -/
theorem cellsOf_cellsMap {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)}
    (τ : K ⟶ K') : cellsMap C τ ≫ cellsOf F K = cellsOf F K' ≫ cellsMap C' τ :=
  NatTrans.ext (funext fun _ ↦ (Functor.uncurry.map F).naturality _)

/-- The maps commute with the leg of the new first vertex. -/
theorem decalageLeg_cellsOf :
    decalageLeg C ≫ pairOf (cellsOf F (𝟭 _)) (cellsOf F colLevels) =
      cellsOf F shiftLevels ≫ decalageLeg C' :=
  NatTrans.ext (funext fun d ↦ by
    change lift ((cellsMap C shiftTail).app d) ((cellsMap C shiftHead).app d) ≫
      ((cellsOf F (𝟭 _)).app d ⊗ₘ (cellsOf F colLevels).app d) =
        (cellsOf F shiftLevels).app d ≫
          lift ((cellsMap C' shiftTail).app d) ((cellsMap C' shiftHead).app d)
    rw [lift_map, comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app, cellsOf_cellsMap,
      cellsOf_cellsMap]
    rfl)

/-- The maps commute with the leg of the unit. -/
theorem unitLeg_cellsOf :
    unitLeg C ≫ pairOf (cellsOf F (𝟭 _)) (cellsOf F colLevels) =
      pairOf (cellsOf F rowLevels) (unitOf F) ≫ unitLeg C' :=
  NatTrans.ext (funext fun d ↦ by
    change ((cellsMap C rowCollapse).app d ⊗ₘ (unitColumn C).app d) ≫
      ((cellsOf F (𝟭 _)).app d ⊗ₘ (cellsOf F colLevels).app d) =
        ((cellsOf F rowLevels).app d ⊗ₘ (unitOf F).app d) ≫
          ((cellsMap C' rowCollapse).app d ⊗ₘ (unitColumn C').app d)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
      ← NatTrans.comp_app, cellsOf_cellsMap]
    exact congrArg (fun t ↦ ((cellsOf F rowLevels ≫ cellsMap C' rowCollapse).app d) ⊗ₘ t)
      ((Functor.uncurry.map F).naturality _))

/-- **The map of décalages** of a map of targets. -/
def decalageMap : decalage C ⟶ decalage C' :=
  Functor.curry.map (hoPullbackFunctor.map (cellsOf F shiftLevels)
    (pairOf (cellsOf F rowLevels) (unitOf F)) (pairOf (cellsOf F (𝟭 _)) (cellsOf F colLevels))
    (decalageLeg_cellsOf F) (unitLeg_cellsOf F))

/-- **The map of décalages is the map on the shifted cells.** -/
theorem decalageMap_decalageShift :
    Functor.uncurry.map (decalageMap F) ≫ decalageShift C' =
      decalageShift C ≫ cellsOf F shiftLevels :=
  NatTrans.ext (funext fun d ↦ NatTrans.congr_app (hoPullbackFunctor.map_fst (cellsOf F shiftLevels)
    (pairOf (cellsOf F rowLevels) (unitOf F)) (pairOf (cellsOf F (𝟭 _)) (cellsOf F colLevels))
    (decalageLeg_cellsOf F) (unitLeg_cellsOf F)) d)

end FusionFieldTheory.Codiagonal

import Canon.CobordismGeneral.Values.Proofs.Configuration.Planar
import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo

/-!
# The configuration of a cancelling pair in any number of directions, and its chosen components

In `j + 2` directions a cancelling pair is the configuration of two directions times the cube of
the first `j`.  A map out of it is read in the last two directions, where its old data may be a
unit configuration and its corner may carry the unit of an adjunction; these give the chosen
components.

## Main definitions

* `CobordismGeneral.Values.cubePart`, `cubePartMap`: parts of the configuration times the cube.
* `CobordismGeneral.Values.readPart`, `readEdge`: reading a map out of such a part in the last
  two directions.
* `CobordismGeneral.Values.unitClasses`, `capClasses`, `regularClasses`: the chosen components.

## Main results

* `CobordismGeneral.Values.unitClasses_inter_regularClasses`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- A part of the configuration of a pair, times the cube of the first directions. -/
abbrev cubePart (j : ℕ) (s : LowerSet (Local.Face 1 Local.pairIndex)) : Local.Diagram (j + 2) :=
  (cubeTwo j).obj (Local.part s).toDiagram

/-- The inclusion of two parts of the configuration, times the cube. -/
abbrev cubePartMap (j : ℕ) {s t : LowerSet (Local.Face 1 Local.pairIndex)} (h : s ≤ t) :
    cubePart j s ⟶ cubePart j t :=
  (cubeTwo j).map (Local.Sub.homOfLE (Local.part_mono h))

/-- A map out of a part of the configuration times the cube, read in the last two directions. -/
abbrev readPart (j : ℕ) (s : LowerSet (Local.Face 1 Local.pairIndex))
    (Z : Local.Diagram (j + 2)) :
    mapSpace (cubePart j s) Z ⟶ mapSpace (Local.part s).toDiagram (lastTwo j ⋙ Z) :=
  (cubeTwoMaps j (Local.part s).toDiagram Z).hom

/-- Reading commutes with restriction to smaller parts. -/
theorem cubePartMap_readPart {s t : LowerSet (Local.Face 1 Local.pairIndex)} (h : s ≤ t)
    (Z : Local.Diagram (j + 2)) :
    mapSpace.precomp (cubePartMap j h) Z ≫ readPart j s Z =
      readPart j t Z ≫ mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono h)) (lastTwo j ⋙ Z) :=
  (cubeTwoMaps_precomp j (Local.Sub.homOfLE (Local.part_mono h)) Z).symm

/-- A map out of a part of the configuration times the cube, read in the edge of the last three
directions. -/
abbrev readEdge (j : ℕ) (s : LowerSet (Local.Face 1 Local.pairIndex)) (Z : Local.Diagram (j + 3)) :
    mapSpace (cubePart (j + 1) s) Z ⟶
      mapSpace (Local.part s).toDiagram (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z) :=
  readPart (j + 1) s Z ≫ eqToHom (congrArg (fun F : Local.Index 2 ⥤ Local.Index (j + 3) =>
    mapSpace (Local.part s).toDiagram (F ⋙ Z)) (fixIndex_comp_lastThree j).symm)

/-- The model of a complete target, read in its last two directions, is complete. -/
theorem isSymmetricMonoidalComplete_lastTwo_model (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (lastTwo j ⋙ Local.model C)) :=
  isSymmetricMonoidalComplete_curry_lastTwo (Local.isSymmetricMonoidalComplete_curry_model hC)

/-- The model of a complete target, read in its last two directions, is fibrant. -/
theorem isInjectivelyFibrant_lastTwo_model (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsInjectivelyFibrant (lastTwo j ⋙ Local.model C) :=
  isInjectivelyFibrant_lastTwo j
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))

/-- The edge of the last three directions of the model of a complete target is complete. -/
theorem isSymmetricMonoidalComplete_edge_model
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete
      (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Local.model C)) :=
  (congrArg (fun F : Local.Index 2 ⥤ Local.Index (j + 3) =>
    IsSymmetricMonoidalComplete (Functor.curry.obj (F ⋙ Local.model C)))
      (fixIndex_comp_lastThree j)).mpr
    (isSymmetricMonoidalComplete_lastTwo_model (j := j + 1) hC)

/-- The components of maps out of the old data of a pair with the unit of an adjunction in the
last two directions. -/
def unitClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (cubePart j Local.pairOld) (Local.model C))) :=
  SSet.mapπ₀ (readPart j _ (Local.model C)) ⁻¹'
    unitConfigurations (isSymmetricMonoidalComplete_lastTwo_model hC)

/-- The components of maps out of the corner with a universal cap in the last two directions. -/
def capClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (cubePart j Local.pairCorner) (Local.model C))) :=
  SSet.mapπ₀ (readPart j _ (Local.model C)) ⁻¹'
    unitCorners (isSymmetricMonoidalComplete_lastTwo_model hC)

variable (C) in
/-- The components of maps out of the old data of a pair whose two regular boxes are invertible
in the last two directions. -/
def regularClasses : Set (SSet.π₀ (mapSpace (cubePart j Local.pairOld) (Local.model C))) :=
  SSet.mapπ₀ (readPart j _ (Local.model C)) ⁻¹' regularConfigurations (lastTwo j ⋙ Local.model C)

/-- A map is in the chosen components when its reading has a unit. -/
theorem mk_mem_unitClasses_iff (hC : IsSymmetricMonoidalComplete C)
    (y : (mapSpace (cubePart j Local.pairOld) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ unitClasses hC ↔
      SSet.π₀.mk ((readPart j _ (Local.model C)).app (op ⦋0⦌) y) ∈
        unitConfigurations (isSymmetricMonoidalComplete_lastTwo_model hC) := by
  rw [unitClasses, Set.mem_preimage, SSet.mapπ₀_mk]

/-- A map has a universal cap exactly when its reading has a unit in the corner. -/
theorem mk_mem_capClasses_iff (hC : IsSymmetricMonoidalComplete C)
    (y : (mapSpace (cubePart j Local.pairCorner) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ capClasses hC ↔
      IsUnitCorner ((readPart j _ (Local.model C)).app (op ⦋0⦌) y)
        (isSymmetricMonoidalComplete_lastTwo_model hC) := by
  rw [capClasses, Set.mem_preimage, SSet.mapπ₀_mk]
  exact ⟨isUnitCorner_of_mem_unitCorners (isInjectivelyFibrant_lastTwo_model hC) _,
    fun h ↦ ⟨_, rfl, h⟩⟩

/-- **Among regular data the chosen ones are those with a universal cap in the corner.** -/
theorem unitClasses_inter_regularClasses (hC : IsSymmetricMonoidalComplete C) :
    unitClasses hC ∩ regularClasses C =
      Local.classesOver (cubePartMap j Local.pairCorner_le_old) (capClasses hC) ∩
        regularClasses C := by
  rw [unitClasses, regularClasses, ← Set.preimage_inter,
    unitConfigurations_inter_regularConfigurations (isInjectivelyFibrant_lastTwo_model hC),
    Set.preimage_inter]
  refine congrArg (· ∩ _) (Set.ext fun c ↦ ?_)
  rw [capClasses, Local.classesOver, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
    Set.mem_preimage, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, cubePartMap_readPart]

end CobordismGeneral.Values

import Canon.CobordismGeneral.Values.Proofs.Classes.Parameters
import Canon.CobordismGeneral.Values.Proofs.Classes.RegularBoxes
import Canon.CobordismGeneral.Values.Proofs.Configuration.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# The classes of a family of cancelling pairs

A map out of the cube times a diagram of two directions is a map of the latter into the reading
in the last two directions. If at each parameter the two regular boxes of a family of old data
have no critical points, every theory is regular on it, so the theories with units on all members
are those with a universal cap at one parameter of each component.

## Main definitions

* `CobordismGeneral.Values.cubeUnit`, `toLastTwo`: maps out of cubes read in two directions.

## Main results

* `CobordismGeneral.Values.cubeTwoMaps_ofHom`
* `CobordismGeneral.Values.classesOver_regularClasses_eq_univ`
* `CobordismGeneral.Values.classesOver_pointClasses_unitClasses`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- A diagram in two directions inside the reading of its cube. -/
def cubeUnit : (j : ℕ) → (W : Local.Diagram 2) → (W ⟶ lastTwo j ⋙ (cubeTwo j).obj W)
  | 0, W => 𝟙 W
  | j + 1, W => cubeUnit j W ≫ Functor.whiskerLeft (lastTwo j)
      ((extrudeAdjunction (.mk 1) (j + 2)).unit.app ((cubeTwo j).obj W))

/-- A map out of a cube, read in the last two directions. -/
abbrev toLastTwo (j : ℕ) {W : Local.Diagram 2} {Y : Local.Diagram (j + 2)}
    (v : (cubeTwo j).obj W ⟶ Y) : W ⟶ lastTwo j ⋙ Y :=
  cubeUnit j W ≫ Functor.whiskerLeft (lastTwo j) v

section

open Simplicial

variable {j : ℕ}

/-- The identification of maps out of a cube, at a map. -/
theorem cubeTwoMaps_ofHom {W : Local.Diagram 2} {Z : Local.Diagram (j + 2)}
    (f : (cubeTwo j).obj W ⟶ Z) :
    (cubeTwoMaps j W Z).hom.app (op ⦋0⦌) (mapSpace.ofHom f) = mapSpace.ofHom (toLastTwo j f) := by
  induction j with
  | zero => exact congrArg mapSpace.ofHom (Category.id_comp f).symm
  | succ j ih =>
    have h : (extrudeMaps (.mk 1) ((cubeTwo j).obj W) Z).hom.app (op ⦋0⦌) (mapSpace.ofHom f) =
        mapSpace.ofHom ((extrudeAdjunction (.mk 1) (j + 2)).unit.app ((cubeTwo j).obj W) ≫
          Functor.whiskerLeft (fixIndex (.mk 1) (j + 2)) f) :=
      NatTrans.ext (funext fun x ↦ CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _)
    refine ((congrArg ((cubeTwoMaps j W _).hom.app (op ⦋0⦌)) h).trans (ih _)).trans
      (congrArg mapSpace.ofHom ?_)
    refine NatTrans.ext (funext fun x ↦ ?_)
    exact (Category.assoc _ _ _).symm

/-- Reading a restriction is restricting along the reading. -/
theorem readPart_precomp_ofHom {s : LowerSet (Local.Face 1 Local.pairIndex)}
    {Y Z : Local.Diagram (j + 2)} (v : cubePart j s ⟶ Y) (f : Y ⟶ Z) :
    (readPart j s Z).app (op ⦋0⦌) ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f)) =
      (mapSpace.precomp (toLastTwo j v) (lastTwo j ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (lastTwo j) f)) := by
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]
  refine (cubeTwoMaps_ofHom (v ≫ f)).trans (congrArg mapSpace.ofHom ?_)
  change cubeUnit j _ ≫ Functor.whiskerLeft (lastTwo j) (v ≫ f) =
    (cubeUnit j _ ≫ Functor.whiskerLeft (lastTwo j) v) ≫ Functor.whiskerLeft (lastTwo j) f
  rw [Functor.whiskerLeft_comp, Category.assoc]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)} {R Y : Local.Diagram (j + 2)}

/-- **Every theory is regular on old data with regular boxes.** -/
theorem classesOver_regularClasses_eq_univ (hC : IsSymmetricMonoidalComplete C)
    {v : cubePart j Local.pairOld ⟶ Y} {g : R ⟶ Y} (hR : IsConstantLast R)
    (h : HasRegularBoxes (toLastTwo j v) (Functor.whiskerLeft (lastTwo j) g)) :
    Local.classesOver v (regularClasses C) = Set.univ := by
  refine Set.eq_univ_of_forall fun c ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective y
  rw [Local.mk_mem_classesOver, regularClasses, Set.mem_preimage, SSet.mapπ₀_mk,
    readPart_precomp_ofHom]
  exact fun o ho ↦ h.isIso_old hR.lastTwo (isSymmetricMonoidalComplete_lastTwo_model hC) _ ho

variable {L : SSet.{0}} {w : cubePart j Local.pairOld ⋙ tensorRight L ⟶ Y} {g : R ⟶ Y}

/-- **The theories with units on all members are those with universal caps at one parameter of
each component.** -/
theorem classesOver_pointClasses_unitClasses (hC : IsSymmetricMonoidalComplete C)
    (hR : IsConstantLast R)
    (h : ∀ t, HasRegularBoxes (toLastTwo j (Local.insertParam (cubePart j Local.pairOld) t ≫ w))
      (Functor.whiskerLeft (lastTwo j) g))
    {ι : Type*} (s : ι → L _⦋0⦌) (hs : ∀ t, ∃ i, SSet.π₀.mk (s i) = SSet.π₀.mk t) :
    Local.classesOver w (Local.pointClasses (unitClasses hC) L) =
      ⋂ i, Local.classesOver (cubePartMap j Local.pairCorner_le_old ≫
        Local.insertParam (cubePart j Local.pairOld) (s i) ≫ w) (capClasses hC) :=
  classesOver_pointClasses_eq_iInter_of_inter w _ (unitClasses_inter_regularClasses hC)
    (fun t ↦ classesOver_regularClasses_eq_univ hC hR (h t)) s hs

end

end CobordismGeneral.Values

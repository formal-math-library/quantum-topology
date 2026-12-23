import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMap
import Canon.CobordismGeneral.Generation.Proofs.Models.Parameters
import Canon.CobordismGeneral.Generation.Proofs.Pairs.Cube
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleLeg

/-!
# The configurations of the steps by pairs

Over the framings of `k + 1` vectors the standard cubic along the last vector, made orthogonal to
the others, with these others negative, gives families on the configuration of a cancelling pair:
the upper critical point has index `k + 1` and the lower one index `k`.  The long box moves through
a birth to boxes without critical points.

## Main definitions

* `CobordismGeneral.Generation.pairFraming`: the framings of the models.
* `CobordismGeneral.Generation.pairFamilies`, `bendFamilies`: configuration and moving long boxes.

## Main results

* `CobordismGeneral.Generation.start_bendFamilies`: the moving boxes start at the long boxes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (part corep Sub)
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile singReading)

noncomputable section

namespace CobordismGeneral.Generation

/-- The intervals of a configuration do not depend on the parameters. -/
theorem pairCubeGrid_eq {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (q : Q) (s : P) :
    ∀ (j : ℕ) (r : Fin (j + 2)) (x : Fin ((cubePairIndex j r).len + 1)),
    (pairCubeGrid Q j).lo r x q = (pairCubeGrid P j).lo r x s ∧
      (pairCubeGrid Q j).hi r x q = (pairCubeGrid P j).hi r x s := by
  intro j
  induction j with
  | zero => exact fun _ _ ↦ ⟨rfl, rfl⟩
  | succ j ih =>
    intro r x
    induction r using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact ih r x

variable (j : ℕ) (k : ℕ) (hk : k + 1 ≤ j + 2)

/-- The framings of the models, the last vector orthogonal to the others. -/
abbrev pairFraming : C(FramingSpace (k + 1) (j + 2), FramingSpace (k + 1) (j + 2)) :=
  orthLast

/-- The models on the faces of the configuration. -/
theorem isBirthModel_pairFamilies {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (x : ((part (cubeRegion j)).toDiagram.obj c).obj l) :
    IsBirthModel (k + 1) (faceGrid (k := cubePairIndex j)
        (pairCubeGrid (FramingSpace (k + 1) (j + 2)) j) x.1)
      (fun q : ℝ × FramingSpace (k + 1) (j + 2) ↦ pairProfile 0 q.1)
      (colour (k := cubePairIndex j) x.1) :=
  isBirthModel_pairCubeGrid (k + 1) x.1 x.2

/-- **The configuration of the step of index `k + 1`.** -/
def pairFamilies :
    (part (cubeRegion j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) ⟶
    fieldBord (labelType (j + 2)) :=
  birthMap (pairFraming j k) k.succ_pos hk (part (cubeRegion j)).ι (isBirthModel_pairFamilies j k)
    (singReading _)

/-- A simplex of the configuration is the family of the standard cubic. -/
theorem pairFamilies_app {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l) :
    (((pairFamilies j k hk).app c).app l y :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      ((isBirthModel_pairFamilies j k y.1).isProfileModel_standardFrame (pairFraming j k)
        k.succ_pos hk).family (framingLabel (pairFraming j k)).continuous.continuousOn
          ((singReading _).read y.2) (a := l.unop) :=
  rfl

/-- **The long boxes along the interval through one birth.** -/
def bendFamilies : (corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))) ⋙ tensorRight Δ[1] ⟶
    fieldBord (labelType (j + 2)) :=
  birthCylinder (pairFraming j k) k.succ_pos hk (singReading _)
    (fun z ↦ isBirthModel_longCubeGrid (k + 1) z)

/-- A simplex of the moving boxes. -/
theorem bendFamilies_app {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))) ⋙ tensorRight Δ[1]).obj c).obj l) :
    (((bendFamilies j k hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      ((isBirthModel_longCubeGrid (k + 1) z.1.1).isProfileModel_standardFrame
        (cylinderFraming (pairFraming j k)) k.succ_pos hk).family
        (framingLabel (cylinderFraming (pairFraming j k))).continuous.continuousOn
        (((singReading _).read z.1.2).prodMk (edgeParam z.2)) (a := l.unop) :=
  rfl

/-- **The moving boxes start at the long boxes of the configuration.** -/
theorem start_bendFamilies :
    start _ ≫ bendFamilies j k hk =
      Functor.whiskerRight (longRegion j) (tensorRight _) ≫ pairFamilies j k hk :=
  start_birthCylinder _ _ _ (part (cubeRegion j)).ι (isBirthModel_pairFamilies j k) _
    (fun z ↦ isBirthModel_longCubeGrid (k + 1) z) (cubeBox j Local.longVertices) (longRegion j)
    (Sub.lift_ι _ _ _) (fun r _ p ↦ (pairCubeGrid_eq (p, (0 : unitInterval)) p j r _).1)
    (fun r _ p ↦ (pairCubeGrid_eq (p, (0 : unitInterval)) p j r _).2)
    fun _ _ ↦ rfl

end CobordismGeneral.Generation

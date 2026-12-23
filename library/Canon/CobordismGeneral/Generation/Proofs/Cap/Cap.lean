import Canon.CobordismGeneral.Generation.Proofs.Cap.Attached
import Canon.CobordismGeneral.Generation.Proofs.Cap.CornerBoundary
import Canon.CobordismGeneral.Generation.Proofs.Cap.CornerStart
import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses

/-!
# The cap of a dimension

The cap is the old data of the configuration of indices zero and one, at the framing by the first
vector, on the corner times the cube.  Over the boundary of the corner it has no critical points,
and on the cube times the square of the corner it is the start of the path lowering the corner.

## Main definitions

* `CobordismGeneral.Generation.cubeCap`, `cubeCapBoundary`.

## Main results

* `CobordismGeneral.Generation.cubeCapBoundary_comp`: the boundary is that of the cap.
* `CobordismGeneral.Generation.cubeCap_start`: the cap on the square of the corner.
* `CobordismGeneral.Generation.exists_attached_cubeCap`: the cap is attached.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.Local (Sub Index IsLocal boundary corep part part_mono insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (coordinateFraming)

noncomputable section

namespace CobordismGeneral.Generation

variable (j : ℕ)

/-- **The cap**: the old data of the configuration on the corner, at the framing by the first
vector. -/
def cubeCap : (part (cubeCorner j)).toDiagram ⟶ (filtration (j + 1) 1).toDiagram :=
  Sub.homOfLE (part_mono (cubeCorner_le_old j)) ≫
    insertParam (part (cubeOld j)).toDiagram (coordinateFraming (n := j + 2) (k := 1) (by omega)) ≫
      pairOldMap j 0

/-- The families of the cap are those of the configuration. -/
theorem cubeCap_ι : cubeCap j ≫ (filtration (j + 1) 1).ι =
    Sub.homOfLE (part_mono ((cubeCorner_le_old j).trans (((cubeOld_le j).trans (cubeCell_le j))))) ≫
      insertParam (part (cubeRegion j)).toDiagram
        (coordinateFraming (n := j + 2) (k := 1) (by omega)) ≫ pairFamilies j 0 (by omega) := by
  rw [cubeCap, Category.assoc, Category.assoc, pairOldMap_ι j 0 (by omega),
    ← Category.assoc (insertParam _ _),
    ← Local.insertParam_naturality, Category.assoc, ← Category.assoc (Sub.homOfLE _),
    Sub.homOfLE_comp]

/-- Over the boundary of the corner the cap has no critical points. -/
theorem cubeCap_mem_filtration_zero {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((part (cubeCornerBoundary j)).toDiagram.obj d).obj l) :
    (filtration (j + 1) 0).Mem
      (((Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ cubeCap j ≫
        (filtration (j + 1) 1).ι).app d).app l z) := by
  rw [cubeCap_ι j]
  exact pairFamilies_mem_filtration_zero_of_corner _ z.2

/-- The boundary of the cap. -/
def cubeCapBoundary :
    (part (cubeCornerBoundary j)).toDiagram ⟶ (filtration (j + 1) 0).toDiagram :=
  Sub.lift (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ cubeCap j ≫
    (filtration (j + 1) 1).ι) _ (cubeCap_mem_filtration_zero j)

/-- The boundary of the cap is that of the cap. -/
theorem cubeCapBoundary_comp :
    cubeCapBoundary j ≫ Sub.homOfLE (monotone_filtration zero_le_one) =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ cubeCap j :=
  (cancel_mono (filtration (j + 1) 1).ι).1 rfl

/-- **On the cube times the square of the corner the cap starts the path lowering it.** -/
theorem cubeCap_start (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram)
    (hc : c ≫ (part (cubeCorner j)).ι = cornerCube j) :
    insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
        ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ cornerPath j =
      c ≫ cubeCap j ≫ (filtration (j + 1) 1).ι := by
  rw [cubeCap_ι j, ← Category.assoc]
  refine cornerPath_start_pairFamilies (c ≫ Sub.homOfLE (part_mono
    ((cubeCorner_le_old j).trans (((cubeOld_le j).trans (cubeCell_le j)))))) ?_
  rw [Category.assoc, Sub.homOfLE_ι, hc]

/-- **The cap is attached**, as soon as the new families of each slot of the step of minima are
read by weak equivalences. -/
theorem exists_attached_cubeCap
    (hslot : ∀ (d : Index (j + 2))
      (t : Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart (isCentredStep_morseStep (n := j + 1) (Nat.zero_le _)).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep (n := j + 1) (Nat.zero_le _)).isSiteMarking d)) t).ι ≫
            morseReading (morseStepSub_le_beforeBirths _)
              (isCentredStep_morseStep (n := j + 1) (Nat.zero_le _)) d)) :
    ∃ (P : Local.Diagram (j + 2)) (a : (filtration (j + 1) 0).toDiagram ⟶ P)
      (c : (part (cubeCorner j)).toDiagram ⟶ P) (e : P ⟶ (filtration (j + 1) 1).toDiagram),
      IsPushout (cubeCapBoundary j) (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (monotone_filtration zero_le_one) ∧ c ≫ e = cubeCap j :=
  exists_attached_cubeCorner hslot (cubeCapBoundary_comp j) (cubeCap_start j)

end CobordismGeneral.Generation

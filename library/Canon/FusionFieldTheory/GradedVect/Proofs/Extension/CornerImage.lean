/-
Pairs over unit corners along maps of diagrams.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.Exchange

/-!
# Pairs over unit corners along maps of diagrams

A map of diagrams sends the boxes of a configuration to the boxes of its image, so it keeps their
invertibility, the adjointable middle edge and the unit corner.

## Main results

* `FusionFieldTheory.Extension.unitCorner_postcomp`: the hypotheses at the image.
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge HigherBord
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part pairRegion)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Image

variable {Z Z' : Local.Diagram 2} (φ : Z ⟶ Z')
  (y : (mapSpace (part pairRegion).toDiagram Z) _⦋0⦌)

/-- The value at a face of the image of a configuration is the image of the value. -/
theorem cellValue_postcomp {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ pairRegion) :
    cellValue ((mapSpace.postcomp _ φ).app (op ⦋0⦌) y) α β h =
      (((diagramCellsMap φ).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) (cellValue y α β h) :=
  rfl

/-- A box of the image of a configuration is the image of the box. -/
theorem boxArrow_postcomp (i j : Fin 4) (hij : i ≤ j) (β : ⦋1⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 1))
      (pairFace (SimplexCategory.mkOfLe (n := 3) i j hij) β) ∈ pairRegion) :
    boxArrow ((mapSpace.postcomp _ φ).app (op ⦋0⦌) y) i j hij β h =
      (boxArrow y i j hij β h).map ((diagramCellsMap φ).app (op ⦋1⦌)) := by
  rw [boxArrow, boxArrow, cellValue_postcomp, HoArrow.map_ofEdge]

variable {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  (hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z'))

/-- A map of diagrams keeps a configuration with invertible regular and long boxes, adjointable
middle edge and unit corner. -/
theorem unitCorner_postcomp
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hunit : IsUnitCorner (oldCorner (oldPart y)) hZ) :
    let y' := (mapSpace.postcomp _ φ).app (op ⦋0⦌) y
    (boxArrow y' 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (boxArrow y' 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      (boxArrow y' 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
        (pairFace_mem (by decide) (by decide))).IsIso ∧
      IsAdjointable (diagramCells Z') (cellValue y' (SimplexCategory.mkOfLe (n := 3) 1 2
        (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))) ∧
      IsUnitCorner (oldCorner (oldPart y')) hZ' := by
  intro y'
  refine ⟨?_, ?_, ?_, ?_, hunit.postcomp φ hZ'⟩
  · rw [boxArrow_postcomp]
    exact hleft.map _
  · rw [boxArrow_postcomp]
    exact hright.map _
  · rw [boxArrow_postcomp]
    exact hlong.map _
  · exact IsAdjointable.map (diagramCellsMap φ) hadj

end Image

end FusionFieldTheory.Extension

/-
The rows of the maximum of the second births as curves, and their values.
-/
import Canon.CobordismGeneral.Values.Proofs.Forced.ShiftedCounit
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumArcs
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedMembers
import Canon.FusionFieldTheory.Proofs.Extension.TransportSquare

/-!
# The rows of the maximum

The curve of the lower row of the maximum of the second births is the long side of the arcs above
it. So in a theory which is strict over one level the upper left box of the second births is the
value at the maximum and its triangle the cell of the arcs.

## Main results

* `FusionFieldTheory.Extension.rowCurves_maximumMember`: **the curve of the lower row.**
* `FusionFieldTheory.Extension.curve_squareRow_maximumMember`: the same for pinned squares.
* `FusionFieldTheory.Extension.cellValue_postcomp_secondBirth`,
  `cellValue_postcomp_secondBirth_top`: **the values.**
* `FusionFieldTheory.Extension.isCounitUpperLeft_secondBirth_iff`: the counit in these values.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism Limits HigherBord
open HigherCat hiding cellIndex mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (part pairRegion)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values
open FusionFieldTheory.Codiagonal (lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)
open Canon (mapSpace)
open SimplexCategory (δ const)

noncomputable section

namespace FusionFieldTheory.Extension

/-- **The curve of the lower row of the maximum** is the long side of the arcs above it. -/
theorem rowCurves_maximumMember :
    (rowCurves 1 1).app (op ⦋0⦌) (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) maximumMember) =
      cutsAt (δ (1 : Fin 3)) maximumTop := by
  rw [← cellValue_secondBirth]
  refine Eq.trans (congrArg ((rowCurves 1 1).app (op ⦋0⦌))
    ((map_cellValue secondBirth (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ 0)
        (h' := pairFace_mem (by decide) (by decide))).trans
      ((cellValue_congr secondBirth (by decide) (by decide)).trans
        (map_cellValue secondBirth (δ (1 : Fin 3)) (𝟙 ⦋0⦌) (h := topFirstFace_mem)
          (h' := pairFace_mem (by decide) (by decide))).symm))) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (rowCurves_map 1 (δ (1 : Fin 3)))
    (op ⦋0⦌)) _

variable {Z : Local.Diagram 2} {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)

include h in
/-- The curve of the lower row of a pinned square over the maximum. -/
theorem curve_squareRow_maximumMember {z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
      maximumMember) :
    ((orientedMembers h 1).squareRow 0 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z =
      cutsAt (δ (1 : Fin 3)) maximumTop := by
  refine Eq.trans (congrArg (((orientedMembers h 1).slice 1).app (op ⦋0⦌))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app ((orientedMembers h 1).pinMap_snd (𝟙 ⦋1⦌)
      (const ⦋0⦌ ⦋1⦌ 0)) (op ⦋0⦌)) z).trans
        (congrArg (((orientedMembers h 1).members.map
          (cellMap 1 (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌)) hz))) ?_
  exact rowCurves_maximumMember

/-- **The upper left box of the second births read by a theory** is its value at the maximum. -/
theorem cellValue_postcomp_secondBirth :
    cellValue ((mapSpace.postcomp _ G).app (op ⦋0⦌) secondBirth)
        (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (δ (0 : Fin 3))
        (pairFace_mem (by decide) (by decide)) =
      (G.app _).app (op ⦋0⦌) maximumMember := by
  rw [cellValue_postcomp, cellValue_secondBirth]
  rfl

include h in
/-- **The triangle of the second births read by a theory** which is strict over one level is the
cell of the arcs above the maximum. -/
theorem cellValue_postcomp_secondBirth_top :
    cellValue ((mapSpace.postcomp _ G).app (op ⦋0⦌) secondBirth)
        (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide)) (const ⦋0⦌ ⦋2⦌ 1)
        topFirstFace_mem =
      (curveCells φ 1 2 0).app (op ⦋0⦌) maximumTop := by
  refine Eq.trans (cellValue_postcomp G secondBirth _ _ _) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (rowCurves_comp_curveCells h 1 2)
    (op ⦋0⦌)) _).symm

include h in
/-- **The second births carry a counit** exactly if the value at the maximum carries one over the
cell of the arcs. -/
theorem isCounitUpperLeft_secondBirth_iff
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsCounitUpperLeft hZ ((mapSpace.postcomp _ G).app (op ⦋0⦌) secondBirth) ↔
      IsCounitSquare (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
        ((G.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) maximumMember)
        ((curveCells φ 1 2 0).app (op ⦋0⦌) maximumTop) := by
  rw [IsCounitUpperLeft, cellValue_postcomp_secondBirth, cellValue_postcomp_secondBirth_top h]

end FusionFieldTheory.Extension

import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.CobordismGeneral.Values.Proofs.Instances.CornerReading
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint

/-!
# Counit squares of a map of a part, read in the edge

Reading a map of a part in the last two directions or in the edge of the last three is a renaming
of indices, so the squares of its values carry counits in the one reading when they do in the
other.

## Main results

* `CobordismGeneral.Values.isCounitSquare_precomp_toEdge`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- Counit squares at values do not depend on how the two directions are named. -/
theorem isCounitSquare_cellValue_of_eq {N : ℕ} {F F' : Local.Index 2 ⥤ Local.Index N} (e : F = F')
    {s : LowerSet (Local.Face 1 Local.pairIndex)} {Y Z : Local.Diagram N}
    (v : (Local.part s).toDiagram ⟶ F ⋙ Y) (f : Y ⟶ Z)
    {hrows : ∀ a, IsSegalSpace ((diagramCells (F ⋙ Z)).obj a)}
    {hcols : ∀ b, IsSegalSpace (diagramCells (F ⋙ Z) ⋙ (evaluation _ _).obj b)}
    {hrows' : ∀ a, IsSegalSpace ((diagramCells (F' ⋙ Z)).obj a)}
    {hcols' : ∀ b, IsSegalSpace (diagramCells (F' ⋙ Z) ⋙ (evaluation _ _).obj b)}
    {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {α₂ : ⦋2⦌ ⟶ ⦋3⦌} {β₀ : ⦋0⦌ ⟶ ⦋2⦌}
    {hb : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1))
      (pairFace α β) ∈ s}
    {ht : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0))
      (pairFace α₂ β₀) ∈ s}
    (h : IsCounitSquare hrows hcols
      (cellValue ((mapSpace.precomp v (F ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft F f))) α β hb)
      (cellValue ((mapSpace.precomp v (F ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft F f))) α₂ β₀ ht)) :
    IsCounitSquare hrows' hcols'
      (cellValue ((mapSpace.precomp
          (v ≫ eqToHom (congrArg (fun G : Local.Index 2 ⥤ Local.Index N ↦ G ⋙ Y) e))
          (F' ⋙ Z)).app (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft F' f))) α β hb)
      (cellValue ((mapSpace.precomp
          (v ≫ eqToHom (congrArg (fun G : Local.Index 2 ⥤ Local.Index N ↦ G ⋙ Y) e))
          (F' ⋙ Z)).app (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft F' f))) α₂ β₀ ht) := by
  subst e
  simpa using h

variable {j : ℕ} {s : LowerSet (Local.Face 1 Local.pairIndex)}

/-- **Counit squares of a map of a part, read in the edge**, from those in the last two
directions. -/
theorem isCounitSquare_precomp_toEdge {Y Z : Local.Diagram (j + 3)} (v : cubePart (j + 1) s ⟶ Y)
    (f : Y ⟶ Z)
    {hrows : ∀ a, IsSegalSpace ((diagramCells (lastTwo (j + 1) ⋙ Z)).obj a)}
    {hcols : ∀ b, IsSegalSpace (diagramCells (lastTwo (j + 1) ⋙ Z) ⋙ (evaluation _ _).obj b)}
    {hrows' : ∀ a, IsSegalSpace ((diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).obj a)}
    {hcols' : ∀ b, IsSegalSpace
      (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z) ⋙ (evaluation _ _).obj b)}
    {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {α₂ : ⦋2⦌ ⟶ ⦋3⦌} {β₀ : ⦋0⦌ ⟶ ⦋2⦌}
    {hb : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1))
      (pairFace α β) ∈ s}
    {ht : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0))
      (pairFace α₂ β₀) ∈ s}
    (h : IsCounitSquare hrows hcols
      (cellValue ((mapSpace.precomp (toLastTwo (j + 1) v) (lastTwo (j + 1) ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f))) α β hb)
      (cellValue ((mapSpace.precomp (toLastTwo (j + 1) v) (lastTwo (j + 1) ⋙ Z)).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (lastTwo (j + 1)) f))) α₂ β₀ ht)) :
    IsCounitSquare hrows' hcols'
      (cellValue ((mapSpace.precomp (toEdge j v) (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app
        (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f)))) α β hb)
      (cellValue ((mapSpace.precomp (toEdge j v) (fixIndex (.mk 1) 2 ⋙ lastThree j ⋙ Z)).app
        (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f)))) α₂ β₀ ht) :=
  isCounitSquare_cellValue_of_eq (fixIndex_comp_lastThree j).symm (toLastTwo (j + 1) v) f h

end CobordismGeneral.Values

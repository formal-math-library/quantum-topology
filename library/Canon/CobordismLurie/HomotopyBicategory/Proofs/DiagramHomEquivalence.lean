import Canon.CobordismLurie.HomotopyBicategory.Diagram
import Canon.CobordismLurie.HomotopyBicategory.Proofs.DiagramReading
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreSimplices
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FirstHoCatPoint
import Canon.CobordismLurie.HomotopyBicategory.Proofs.HomEquivalence

/-!
# The hom functors of a reading in the pinned space of the cells

A reading of a diagram over the simplices with vertices in the objects of `X` which, on a pair of
objects, is an equivalence with the points of the simplices over them followed by their inclusion
in the pinned space of the cells gives equivalences with the categories of pinned edges.

## Main results

* `CobordismLurie.HomotopyBicategory.DiagramReading.isEquivalence_hom`
* `CobordismLurie.HomotopyBicategory.DiagramReading.isEquivalence_hom_simplexDiagram`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

open LabelledSimplex IsSegalDiagram

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
  {h : IsMarked (pinnedMark (X.cells 1))} {P : (LabelledSimplex X.Obj)ᵒᵖ ⥤ Cat.{u, u}}
  (R : DiagramReading P h)

/-- The hom functor of a reading of the simplices over objects in the pinned cells is an
equivalence. -/
theorem DiagramReading.isEquivalence_hom (hX : IsNFoldSegal X)
    (hmark : ∀ x, (R.mark x).mark = cellMark X x) (a b : X.Obj)
    {hY : IsSegalSpace (simplexSpace X ![a, b]).zeroSlice}
    (G : level P (pair a b) ⥤ HoPoint hY) [G.IsEquivalence]
    (hG : R.real (pair a b) = G ⋙ HoPoint.map (simplexToPinned X ![a, b])) :
    (R.hom a b).IsEquivalence := by
  refine isEquivalence_of_comp_pointFunctor (simplexToPinned X ![a, b]) G
    (eqToIso ((show R.hom a b ⋙ pointFunctor _ _ = R.real (pair a b) from rfl).trans hG))
    (bijective_mapπ₀_simplexToPinned X hX _) fun e => ?_
  obtain ⟨z, hz⟩ := exists_simplexToPinned_eq X ![a, b] (b := 0) e.edge (funext fun i => by
    rw [pinnedMarks_apply]
    fin_cases i
    · exact ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark (X.cells 1)) (levelMap θ e.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)).trans e.start_eq).trans
          (hmark a)
    · exact ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark (X.cells 1)) (levelMap θ e.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0)).trans e.end_eq).trans
          (hmark b))
  exact ⟨z, congrArg SSet.π₀.mk hz⟩

/-- The hom functors of a reading of the diagram of the simplices over objects which, on pairs,
is their inclusion in the pinned space of the cells are equivalences. -/
theorem DiagramReading.isEquivalence_hom_simplexDiagram {hX : IsNFoldSegal X}
    (R : DiagramReading (simplexDiagram hX).toFunctor h)
    (hmark : ∀ x, (R.mark x).mark = cellMark X x)
    (a b : X.Obj)
    (hG : R.real (pair a b) = FirstHoCat.toHoPoint (simplexToPinned X ![a, b])) :
    (R.hom a b).IsEquivalence :=
  @DiagramReading.isEquivalence_hom n X h _ R hX hmark a b
    (isSegalSpace_simplexSpace hX ![a, b]) FirstHoCat.toPoints
    FirstHoCat.isEquivalence_toPoints hG

end CobordismLurie.HomotopyBicategory

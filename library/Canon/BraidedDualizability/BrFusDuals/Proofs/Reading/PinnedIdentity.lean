/-
The 1-cell under the 1-morphism of an arrow.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedArrows
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.WitnessCells

/-!
# Identity arrows in the homotopy bicategory

The 1-morphism of an arrow lies over its 1-cell. Hence that of an identity arrow is invertible.

* `BraidedDualizability.Reading.mapPoint_pinnedι_markedHom`
* `BraidedDualizability.Reading.isInvertible_markedHom_idHom`
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}

/-- The 1-morphism of an arrow lies over the 1-cell of the arrow. -/
theorem mapPoint_pinnedι_markedHom (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (g : (X.homSpace x y).Obj) :
    mapPoint (pinnedι (X.cells 1)) ((markedHom hX x y).obj (hoCat.mk g)).edge =
      cellOfArrow g := by
  refine (congrArg (fun t => t.app (op ⦋0⦌) ((X.homSpace x y).objZero g))
    (hoPullback.map_fst ((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌))
      ((marksPoint X (a := 1) ![levelObject x, levelObject y]).app (op ⦋0⦌))
      ((endsBack X).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌)) (ends_comp_endsBack X))
      (congrArg (fun t => t.app (op ⦋0⦌)) (objPoints_comp_endsBack X x y)))).trans ?_
  refine (congrArg (((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) g)
      ((homSpaceArrow X x y).naturality
        (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))).trans ?_
  refine (map_app_map_app X _ _ (objMap (X := X.homSpace x y) (homSpaceArrow X x y) g)).trans ?_
  refine congrArg (fun t : (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶
      (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)) => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌)
    (objMap (X := X.homSpace x y) (homSpaceArrow X x y) g)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory))
  · exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

/-- The 1-morphism of an identity arrow is invertible. -/
theorem isInvertible_markedHom_idHom (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    IsInvertible ((markedHom hX x x).obj (hoCat.mk (X.idHom x))) := by
  obtain ⟨w, hw⟩ := cellOfArrow_idHom x
  exact isInvertible_of_π₀_eq_degenerate (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) _ w
    (congrArg SSet.π₀.mk ((mapPoint_pinnedι_markedHom hX (X.idHom x)).trans hw))

end BraidedDualizability.Reading

end

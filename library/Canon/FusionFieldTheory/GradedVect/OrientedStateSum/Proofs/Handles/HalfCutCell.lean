/-
A cut half as a triangle of closed cells of dimension one.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.EmptyCut

/-!
# The triangle of a cut half

A closed cell of dimension one cut once in the second direction, with the middle slice from the
unit part, is a triangle of arrows with both ends in the unit part, with that vertex on the empty
leg and with the cells of the two halves as arrows under its first and last sides: the data of
`FusionFieldTheory.Handles.exists_legsLabel_iso_cutHalf`.

## Main results

* `FusionFieldTheory.Handles.relArrow_ofCell`: the arrow under a closed cell is its cell.
* `FusionFieldTheory.Handles.exists_cutTriangle`: **the triangle of a cut half.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace

variable (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The arrow under the closed cell of dimension one on a cell is that cell. -/
theorem relArrow_ofCell (K : Fin 2 → SimplexCategory)
    (p : ((R.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 2) R K p) :
    ((relArrow (R.map (SegalGamma.unitHom (1 : ℕ)))).app (op K)).app (op ⦋0⦌)
      (closedCells.ofCell 1 (n := 2) R K p h) = p :=
  closedCells.toCell_ofCell 1 (n := 2) R K p h

/-- **The triangle of a cut half.** A cut closed cell whose middle slice comes from the unit part
has that vertex on the empty leg, and its cells at the two halves are under its sides. -/
theorem exists_cutTriangle
    (p : ((R.obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) p)
    (hmid : ∃ e, ((R.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) e =
      ((R.obj (1 : ℕ)).map (cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op).app (op ⦋0⦌) p) :
    ∃ T : (((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry _⦋2⦌).obj
        (op (zeroIndex 1))) _⦋0⦌,
      T = closedCells.ofCell 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) p hp ∧
      (∃ v, ((emptyLeg R).app (op (zeroIndex 1))).app (op ⦋0⦌) v =
        (((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op (zeroIndex 1))).app (op ⦋0⦌) T) ∧
      ∀ i : Fin 3, ((relArrow (R.map (SegalGamma.unitHom (1 : ℕ)))).app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          ((((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry.δ i).app
            (op (zeroIndex 1))).app (op ⦋0⦌) T) =
        ((R.obj (1 : ℕ)).map (cutFace (SimplexCategory.δ i)).op).app (op ⦋0⦌) p := by
  refine ⟨_, rfl, ?_, fun i => ?_⟩
  · obtain ⟨v, hv⟩ := exists_emptyVertex (R := R) (K := zeroIndex 1) (hp.map_loopIndexMap _) hmid
    exact ⟨v, hv.trans (curry_map_ofCell _ hp).symm⟩
  · exact (congrArg _ (curry_map_ofCell (SimplexCategory.δ i) hp)).trans (relArrow_ofCell R _ _ _)

end FusionFieldTheory.Handles

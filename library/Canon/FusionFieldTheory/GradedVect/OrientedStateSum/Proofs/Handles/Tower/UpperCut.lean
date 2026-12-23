/-
The cut upper half of a level as a triangle of closed cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscCut
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HalfCutCell
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutCell

/-!
# The cut upper half, carried to a target

Under a natural map of the bordisms, as the strict model of a theory is, the cut upper half of a
level is a closed cell of dimension one whose middle slice comes from the unit part and whose two
sides are the images of the death and the birth side.  So it is a triangle as
`FusionFieldTheory.Handles.exists_legsLabel_iso_cutHalf` takes it.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_upperTriangle`: **the triangle of a cut upper half.**
-/

open Bundle CategoryTheory Simplicial Opposite HigherBord
open HigherCat hiding cellIndex mapSpace
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The faces at the two sides are the first and the last face of the cut. -/
theorem sideFace_eq_cutFace (k : Fin 2) :
    sideFace k = Handles.cutFace (SimplexCategory.δ (![2, 0] k : Fin 3)) := by
  funext j
  fin_cases k <;> fin_cases j <;>
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- A cut half with an empty middle slice has no points at it as a face of the cut. -/
theorem middleSlice_eq_empty
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op cutHalfIndex)) _⦋0⦌}
    (hp : ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
      middleSliceFace.op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
      (Handles.cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op).app (op ⦋0⦌) p).1.2 0 = ∅ := by
  refine Eq.trans ?_ hp
  change p.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun l => (p.1.1 l).reindex
      (Handles.cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) l).toOrderHom} =
    p.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun l => (p.1.1 l).reindex
      (middleSliceFace l).toOrderHom}
  congr 1
  ext w
  exact forall_congr' fun l => by fin_cases l <;> exact Iff.rfl

/-- **The triangle of a cut upper half.** Under a natural map of the bordisms a cut upper half
has an empty middle vertex and has the images of its two sides under those of the triangle. -/
theorem exists_upperTriangle {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ R)
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op cutHalfIndex)) _⦋0⦌}
    (hp : AvoidsIntervals (k := 1) (m := 2) p)
    (hmid : ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
      middleSliceFace.op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    ∃ T : (((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry _⦋2⦌).obj
        (op (zeroIndex 1))) _⦋0⦌,
      T = closedCells.ofCell 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) _
        ((hasUnitFaces_of_avoids hp).app α) ∧
      (∃ v, ((emptyLeg R).app (op (zeroIndex 1))).app (op ⦋0⦌) v =
        (((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op (zeroIndex 1))).app (op ⦋0⦌) T) ∧
      ∀ k : Fin 2, ((relArrow (R.map (SegalGamma.unitHom (1 : ℕ)))).app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          ((((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry.δ (![2, 0] k : Fin 3)).app
            (op (zeroIndex 1))).app (op ⦋0⦌) T) =
        ((α.app (1 : ℕ)).app (op partObjIndex)).app (op ⦋0⦌)
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
            (sideFace k).op).app (op ⦋0⦌) p) := by
  obtain ⟨T, hT, hv, hside⟩ := exists_cutTriangle R _ ((hasUnitFaces_of_avoids hp).app α) (by
      refine ⟨((α.app (0 : ℕ)).app _).app (op ⦋0⦌)
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
          (SegalGamma.zeroHom (1 : ℕ))).app _).app (op ⦋0⦌)
            ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
              (Handles.cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op).app (op ⦋0⦌) p)), ?_⟩
      refine (congrArg (fun t => (t.app (op (loopIndex 1 ((consFunctor 1).obj
          (⦋0⦌, zeroIndex 1))))).app (op ⦋0⦌)
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
          (SegalGamma.zeroHom (1 : ℕ))).app _).app (op ⦋0⦌)
            ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
              (Handles.cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op).app (op ⦋0⦌) p)))
        (α.naturality (SegalGamma.unitHom (1 : ℕ)))).symm.trans ?_
      refine (congrArg (((α.app (1 : ℕ)).app _).app (op ⦋0⦌))
        (eq_unit_zero_of_eq_empty _ (middleSlice_eq_empty hmid)).symm).trans ?_
      exact congrArg (fun t => t.app (op ⦋0⦌) p)
        ((α.app (1 : ℕ)).naturality (Handles.cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op))
  refine ⟨T, hT, hv, fun k => ?_⟩
  rw [hside, sideFace_eq_cutFace]
  exact (congrArg (fun t => t.app (op ⦋0⦌) p) ((α.app (1 : ℕ)).naturality
    (Handles.cutFace (SimplexCategory.δ (![2, 0] k : Fin 3))).op)).symm

end FusionFieldTheory.Handles.Tower

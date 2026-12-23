/-
Detection of the loop of one turn by labels read in a truncation.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ReversedPinned
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelReading
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.LabelDetection

/-!
# Labels detect the loop of one turn in the truncation to two directions

Detection by cells is invariant under isomorphisms of the spaces of cells. The cells of degree one
of a 3-fold space are those of its truncation to two directions, so in the bicategory of the label
`⟨1⟩` of the truncation two labels detect the turn when the endomorphisms of the first are zero
or invertible and their composite is not zero.

## Main results

* `FusionFieldTheory.RotationSphere.cellsDetectTurn_pinnedMarkMap_iff`: invariance under
  isomorphisms of cells.
* `FusionFieldTheory.RotationSphere.cellsDetectTurn_labelReading_two`: detection at labels.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherCat.Bridge TensorCat CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- **Detection is invariant under isomorphisms of the spaces of cells.** -/
theorem cellsDetectTurn_pinnedMarkMap_iff {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
    (e : Y ≅ Y') (hr : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (hr' : ∀ a, IsSegalSpace (Y'.obj a))
    (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
    {a b : MarkedBicat (isMarked_pinned hr hc)} {f f' f'' : MarkedArr (isMarked_pinned hr hc) a b}
    (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    CellsDetectTurn (((pinnedMarkMap e.hom hr hc hr' hc').homFunctor a b).map φ)
        (((pinnedMarkMap e.hom hr hc hr' hc').homFunctor a b).map ψ) ↔
      CellsDetectTurn φ ψ := by
  refine (cellsDetectTurn_homFunctor_iff (pinnedMarkMap e.hom hr hc hr' hc') φ ψ).trans
    (detectsTurnAt_map_iff _ (fun m => ?_) _ _)
  have : IsIso (pinnedMap e.hom) := ⟨pinnedMap e.inv, by rw [Bridge.pinnedMap_comp, e.hom_inv_id,
    Bridge.pinnedMap_id], by rw [Bridge.pinnedMap_comp, e.inv_hom_id, Bridge.pinnedMap_id]⟩
  exact isWeakEquivalence_of_isIso (((pinnedMap e.hom).app (op ⦋1⦌)).app (op ⦋m⦌))

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hC : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {C D : FinTensorCat.{0, 0, 1} k} {M N Q : FinBimodCat k C D}

/-- **Labels detect the turn** in the label `⟨1⟩` of the truncation. -/
theorem cellsDetectTurn_labelReading_two (s : M ⟶ N) (t : N ⟶ Q)
    (hs : ∀ a : s ⟶ s, a = 0 ∨ IsIso a) (hst : 𝟙 (s ≫ t) ≠ 0) :
    CellsDetectTurn ((labelReading P hC).two s) ((labelReading P hC).two t) :=
  (cellsDetectTurn_pinnedMarkMap_iff (truncationCells (A.obj (1 : ℕ))) _ _
    (isSegalSpace_cells_row hC oneLabel) (isSegalSpace_cells_column hC oneLabel) _ _).2
    (detectsTurnAt_reading_two P s t hs hst)

end FusionFieldTheory.RotationSphere

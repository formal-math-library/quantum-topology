import Canon.CobordismGeneral.Values.Proofs.CapGood.Cells
import Canon.CobordismGeneral.Values.Proofs.CapGood.Counit
import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.Adjoints
import Canon.CobordismGeneral.Values.Proofs.Reverse.Classes
import Canon.CobordismGeneral.Values.Proofs.Targets.Corner

/-!
# A cap, a lower and a reversed upper cap which share their cells

In a target in `j + 3` directions with adjoints let a map with a universal cap have as first short
edge on its top the square of a lower cap with a unit, and let the second be the square of a
reversed cap with the same top.  Then the square of the reversed cap carries a counit, so the
reversed cap is universal in the truncation with its last direction reversed.

## Main results

* `CobordismGeneral.Values.isUnitCorner_readReversed_of_isCounitSquare`,
  `mk_mem_reversedCaps_of_cap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismGeneral.Slices (forgetLast)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- The corner of a reversed reading is a unit when the second short edge of a cap and the top of
a lower cap that agree with it carry a counit. -/
theorem isUnitCorner_readReversed_of_isCounitSquare {Z : Local.Diagram (j + 3)}
    (hZp : IsSymmetricMonoidalComplete (Functor.curry.obj (truncatedTwo j Z)))
    {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj (reversedTwo j Z))}
    (fb : cubePart (j + 1) Local.pairCorner ⟶ Z)
    (fl : forgetLast (j + 2) ⋙ cubePart j Local.pairCorner ⟶ Z)
    (fu : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ cubePart j Local.pairCorner ⟶ Z)
    (h12 : (Z.map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((fb.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
          secondEdgeElement)) =
      (fu.app _).app (op ⦋0⦌) (reversedElement _ boxElement))
    (htop : (fu.app _).app (op ⦋0⦌) (reversedElement _ topElement) =
      (fl.app _).app (op ⦋0⦌) (truncatedElement _ topElement))
    (h : IsCounitSquare (edgeRows hZp) (edgeColumns hZp)
      (planeEdge (edgeOf _
        (cornerTop ((readEdge j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom fb))) 1 2))
      (cornerTop ((readTruncated j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom fl)))) :
    IsUnitCorner ((readReversed j Local.pairCorner Z).app (op ⦋0⦌) (mapSpace.ofHom fu)) hZ' :=
  (isUnitCorner_revIndex_iff hZp _ _).2 ((congrArg₂
    (IsCounitSquare (edgeRows hZp) (edgeColumns hZp))
    (planeEdge_edgeOf_one_two_eq_cornerBox fb fu h12)
    (cornerTop_readReversed_eq fl fu htop).symm).mp h)

/-- **A reversed cap is universal** when it shares its top with a lower cap with a unit and their
squares are the short edges on the top of a universal cap. -/
theorem mk_mem_reversedCaps_of_cap (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (fb : cubePart (j + 1) Local.pairCorner ⟶ Local.model C)
    (fl : forgetLast (j + 2) ⋙ cubePart j Local.pairCorner ⟶ Local.model C)
    (fu : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ cubePart j Local.pairCorner ⟶
      Local.model C)
    (hb : SSet.π₀.mk (mapSpace.ofHom fb) ∈ capClasses hC)
    (hl : SSet.π₀.mk (mapSpace.ofHom fl) ∈
      SSet.mapπ₀ (readTruncated j Local.pairCorner (Local.model C)) ⁻¹'
        unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC))
    (h01 : ((Local.model C).map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((fb.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
          firstEdgeElement)) =
      (fl.app _).app (op ⦋0⦌) (truncatedElement _ boxElement))
    (h12 : ((Local.model C).map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((fb.app _).app (op ⦋0⦌)
        (((cubeUnit (j + 1) (Local.part Local.pairCorner).toDiagram).app _).app (op ⦋0⦌)
          secondEdgeElement)) =
      (fu.app _).app (op ⦋0⦌) (reversedElement _ boxElement))
    (htop : (fu.app _).app (op ⦋0⦌) (reversedElement _ topElement) =
      (fl.app _).app (op ⦋0⦌) (truncatedElement _ topElement)) :
    SSet.π₀.mk (mapSpace.ofHom fu) ∈
      SSet.mapπ₀ (Slices.truncationReading C
          (revIndex (Fin.last (j + 1)) ⋙ cubePart j Local.pairCorner)) ⁻¹'
        (SSet.mapπ₀ (revReading (Fin.last (j + 1))
            (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1) (cubePart j Local.pairCorner)) ⁻¹'
          capClasses (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
            (Slices.isSymmetricMonoidalComplete_truncation hC))) := by
  have hF₀ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hF := isInjectivelyFibrant_lastThree j hF₀
  have hZ := isSymmetricMonoidalComplete_curry_lastThree
    (Local.isSymmetricMonoidalComplete_curry_model hC)
  have hZs := (isInjectivelyFibrant_and_complete_fixIndex hF hZ (.mk 1)).2
  have hZp := isSymmetricMonoidalComplete_truncatedTwo_model hC
  rw [revReading_preimage_capClasses hC, Set.mem_preimage, SSet.mapπ₀_mk]
  rw [Set.mem_preimage, SSet.mapπ₀_mk] at hl
  refine ⟨_, rfl, isUnitCorner_readReversed_of_isCounitSquare hZp fb fl fu h12 htop ?_⟩
  exact isCounitSquare_of_cap (hZp := hZp) (hZs := hZs) hF hZ
    (fun _ _ _ _ A ↦ Exchange.exists_rightAdjoint_edgeFibre
      (hW := Exchange.isTripleSegal_diagramTriple hZ) hC hA A)
    (isUnitCorner_of_mem_unitCorners (isInjectivelyFibrant_truncatedTwo hF₀) hZp hl)
    ((mk_mem_capClasses_iff_readEdge hC hZs _).1 hb)
    (planeEdge_edgeOf_zero_one_eq_cornerBox fb fl h01)

end CobordismGeneral.Values

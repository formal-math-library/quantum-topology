import Canon.CobordismGeneral.Generation.Proofs.Exports.ReversedClasses
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedCylinder
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedMap
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedReading
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# One corner for a shifted birth and its mirrored one

At a parameter the corner of a shifted birth over a framing is joined, in the bordisms of the end
of the step, to that of the birth over the framing with the last vector negated, read backwards
with the time before the last reversed.  So in the last two directions the mirrored reading of the
second has the corner of the first.

## Main results

* `π₀_mk_turnedReading_shifted`: the path.
* `π₀_mk_cornerShift_shifted`: the hypothesis on the corners of forced counits.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index part insertParam)
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismGeneral.Values (lastTwo cubeAll toLastTwo cornerShift mirroredReading)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] (hc : c ≤ j + 1)
  (V : C(P, FramingSpace (c + 2) (j + 3)))
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)
  (M M' : (part (cubeRegion (j + 1))).toDiagram ⋙ tensorRight S ⟶
    (filtration (j + 2) (c + 2)).toDiagram)
  (hM : ∀ {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion (j + 1))).toDiagram ⋙ tensorRight S).obj d).obj l),
    (((M.app d).app l y).1 : StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (isProfileModel_shiftedPair (V := V) hc y.1.1 y.1.2).family
        (shiftedLabel V).continuous.continuousOn (Rd.read y.2) (a := l.unop))
  (hM' : ∀ {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion (j + 1))).toDiagram ⋙ tensorRight S).obj d).obj l),
    (((M'.app d).app l y).1 : StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (isProfileModel_shiftedPair (V := flipLast V) hc y.1.1 y.1.2).family
        (shiftedLabel (flipLast V)).continuous.continuousOn (Rd.read y.2) (a := l.unop))
  (t : S _⦋0⦌)

include hV hM hM' in
/-- **The corner of a shifted birth is joined to that of the flipped one read backwards.** -/
theorem π₀_mk_turnedReading_shifted :
    SSet.π₀.mk (mapSpace.ofHom (turnedReading (insertParam _ t ≫ M' ≫
      reversedCritical (i := cutDir (j + 1)) (Fin.castSucc_lt_last _).ne
        (CriticalData.isSlopeFree_isInFiltration (c + 2))))) =
      SSet.π₀.mk (mapSpace.ofHom
        (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_region (j + 1))) ≫
          insertParam _ t ≫ M)) := by
  refine (mapSpace.π₀_mk_ofHom_of_homotopy
    (Functor.whiskerRight (insertParam (part (cubeCorner (j + 1))).toDiagram t) (tensorRight Δ[1]) ≫
      shiftedCylinder hc V hV Rd ≫
        Local.Sub.homOfLE (monotone_filtration (Nat.le_succ (c + 1))))
    (fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    (fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)).symm
  · exact Subtype.ext ((start_shiftedCylinder_app hc V hV Rd
        (((insertParam (part (cubeCorner (j + 1))).toDiagram t).app d).app l z)
        (isProfileModel_shiftedPair (V := V) hc z.1 (cubeCorner_le_region _ z.2))).trans
      (hM (((insertParam (part (cubeRegion (j + 1))).toDiagram t).app d).app l
        ⟨z.1, cubeCorner_le_region _ z.2⟩)).symm)
  · refine Subtype.ext ((finish_shiftedCylinder_app hc V hV Rd
        (((insertParam (part (cubeCorner (j + 1))).toDiagram t).app d).app l z)
        (isProfileModel_shiftedPair (V := flipLast V) hc _
          (cubeCorner_le_region _ (face_turn_mem_cubeCorner z.1 z.2)))).trans ?_)
    refine Eq.trans ?_ (congrArg Subtype.val (turnedReading_app (insertParam _ t ≫ M' ≫
      reversedCritical (i := cutDir (j + 1)) (Fin.castSucc_lt_last _).ne
        (CriticalData.isSlopeFree_isInFiltration (c + 2))) z)).symm
    exact congrArg (Values.reverseStructured (cutDir (j + 1)))
      (hM' (((insertParam (part (cubeRegion (j + 1))).toDiagram t).app d).app l
        ⟨turnPair (j + 1) z.1, cubeCorner_le_region _ (face_turn_mem_cubeCorner z.1 z.2)⟩)).symm

include hV hM hM' in
/-- **In the last two directions the mirrored reading has the corner of the birth.** -/
theorem π₀_mk_cornerShift_shifted :
    SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ mirroredReading (cubeAll Local.pairRegion (j + 1) ≫
      insertParam _ t ≫ M' ≫ reversedCritical (i := cutDir (j + 1)) (Fin.castSucc_lt_last _).ne
        (CriticalData.isSlopeFree_isInFiltration (c + 2))))) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫
          toLastTwo (j + 1) (cubeAll Local.pairRegion (j + 1) ≫ insertParam _ t ≫ M))) :=
  π₀_mk_cornerShift_mirroredReading _ _ (π₀_mk_turnedReading_shifted hc V hV Rd M M' hM hM' t)

end CobordismGeneral.Generation

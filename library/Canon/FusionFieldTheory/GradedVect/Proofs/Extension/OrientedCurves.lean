/-
The curves of oriented rows are those of the frames which orient them.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CurveMap
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RowMembers

/-!
# The curves of framed rows oriented by the positive sign

Oriented by the positive sign, a framed bordism without critical points singles out a frame with
the same combination keeping the level.  So, with the colours forgotten, its curve is the slice of
the framed bordism.

## Main results

* `FusionFieldTheory.Extension.rowCurves_eq`: the curves of rows without the degeneracy.
* `FusionFieldTheory.Extension.rowCurves_oriented`: **the curve is the slice of the frames**.
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex
open CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (forgetLast appendLast appendLastAdjunction forgetAppendIso
  colouredFrameType
  Directions curveSlice levelBase sliceVector map_ofRegular ofRegular regularSub)
open FusionFieldTheory.Codiagonal (lineIndex)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The curves of rows: the frame singled out, sliced, with the colours forgotten. -/
theorem rowCurves_eq (m a : ℕ) :
    rowCurves m a = regularRow m a ≫ regularFrame.app (Local.Index.mk m (cellIndex a 0)) ≫
      ofRegular (Local.Index.mk m (cellIndex a 0)) ≫ (forgetColour Directions).app _ ≫
        (fieldBord (frameType 1 1)).map (inv (lineCell m a 0)) := by
  let d : Local.Index 2 := Local.Index.mk m (cellIndex a 0)
  let v := inv (appendLastAdjunction.counit.app d)
  have e₂ : forgetLast.map v ≫ forgetAppendIso.hom.app (forgetLast.obj d) = 𝟙 _ := by
    rw [Functor.map_inv, IsIso.inv_comp_eq, Category.comp_id]
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    rfl
  rw [rowCurves, levelCurves]
  refine congrArg (regularRow m a ≫ ·) ?_
  simp only [orientedSlice, levelSlice, NatTrans.comp_app, Functor.whiskerLeft_app,
    Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (regularFrame.naturality v)).trans
    ((Category.assoc _ _ _).trans (congrArg (regularFrame.app d ≫ ·) ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_ofRegular v rfl)).trans
    ((Category.assoc _ _ _).trans (congrArg (ofRegular d ≫ ·) ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  exact ((fieldBord (colouredFrameType Directions)).map_comp _ _).symm.trans
    ((congrArg _ e₂).trans ((fieldBord (colouredFrameType Directions)).map_id _))

/-- **The curve of a framed row oriented by the positive sign is its slice**, with the colours
forgotten. -/
theorem rowCurves_oriented {m a : ℕ} {L : SimplexCategoryᵒᵖ}
    (z : (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))).obj L) :
    (rowCurves m a).app L (((Framed.forgetLabels ≫
        frameAt (QuotientGroup.mk 1 : Signs 2)).app _).app L z.1) =
      ((forgetColour Directions).app _ ≫
          (fieldBord (frameType 1 1)).map (inv (lineCell m a 0))).app L
        ((curveSlice _).app L z) := by
  rw [rowCurves_eq]
  refine congrArg (((fieldBord (frameType 1 1)).map (inv (lineCell m a 0))).app L) ?_
  let d : Local.Index 2 := Local.Index.mk m (cellIndex a 0)
  let w := ((Framed.forgetLabels.app d).app L z.1)
  let y := ((frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app L w
  obtain ⟨hfam, hval⟩ := value_frameAt (QuotientGroup.mk 1 : Signs 2) w
  have hz : CobordismLow.Slices.IsRegular y.1 := mem_regularSub_cell _ y
  have hs : ∀ (τ τ' : BordismFamily 2 (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop.len) (h : CobordismLow.Slices.IsRegular τ)
      (h' : CobordismLow.Slices.IsRegular τ') (_ : τ = τ'),
      CobordismLow.Slices.sliceFamily τ h = CobordismLow.Slices.sliceFamily τ' h' := by
    rintro τ _ h h' rfl
    rfl
  refine StructuredFamily.eq_of_value_eq
    ((hs _ _ hz (CobordismLow.Slices.isRegular_of_mem z) hfam).trans
      (CobordismLow.Slices.family_curveSlice z).symm) fun p hp hp' ↦ ?_
  have hq : (levelBase hz ⟨p, hp⟩).1 ∈ w.1.total := hfam ▸ (levelBase hz ⟨p, hp⟩).2
  refine funext fun n ↦ ?_
  obtain rfl : n = 0 := Subsingleton.elim _ _
  refine Eq.trans ?_ (CobordismLow.Slices.value_curveSlice z ⟨p, hp'⟩ ⟨_, hq⟩ ?_).1.symm
  · have hne := levelVectors_last_ne_zero (k := fun i ↦ (d.2.unop i).len) (a := L.unop) y hz
      (levelBase hz ⟨p, hp⟩)
    have hv := hval _ (levelBase hz ⟨p, hp⟩).2 hq
    let u : Fin 2 → Ambient 2 := w.2.value ⟨_, hq⟩
    have hv' : value (D := structureClassType 2 (Signs 2)) y (levelBase hz ⟨p, hp⟩) =
        Quotient.mk _ ((QuotientGroup.mk 1 : Signs 2), u) := hv
    show sliceVector (orientedFrame (value (D := structureClassType 2 (Signs 2)) y
      (levelBase hz ⟨p, hp⟩))) = _
    rw [hv']
    have hne' : (u 0).2 1 ^ 2 + (u 1).2 1 ^ 2 ≠ 0 := by
      rw [hv', levelVectors_mk, pairVectors_one_last] at hne
      exact hne
    refine (sliceVector_orientedFrame _ _ hne').trans ?_
    simp only [signDet_mk, OneMemClass.coe_one, Matrix.det_one, one_smul]
    rfl
  · exact congrArg (fun τ ↦ CobordismLow.Slices.levelPoint
      (CobordismLow.Slices.middle τ.intervals) p) hfam

end FusionFieldTheory.Extension

import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceFinal
import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpenColimit
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.BallSide
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre

/-!
# Cubes and discs over an open subset

Both the cubes and the discs over an open subset are, up to final maps, the families of cubes and
balls over its piece.  So a section over families of pieces has a colimit cocone on one exactly
when it has one on the other.

## Main results

* `Canon.DiscsAndOpens.isColimitCylinder_cubes_iff_discs`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open FactorizationHomology (FrFam FrOp CubeCollage IsCubeOrBallVertex)

noncomputable section

namespace Canon.DiscsAndOpens

open RelativeExtension

variable {n N r : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
  (L : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- A section over families of pieces has a colimit cocone on the cubes over the piece of an open
subset exactly when it has one on the discs in the open subset. -/
theorem isColimitCylinder_cubes_iff_discs {S : SymmetricMonoidalQuasicategory.{u}}
    {b : FrOp.{0} n ⟶ CategoryTheory.nerve SegalGamma} (Θ : NerveSection b S.diagram)
    (U : TopologicalSpace.Opens M.carrier) {c : SegalGamma}
    (h : vertexObj (upMap.{u} (CubeCollage.toFrOp n ≫ b))
      ⟨CubeCollage.familyVertex (FrFam.single (Sum.inr (M.openPiece L hL U)))⟩ ⟶ c)
    (h' : vertexObj (upMap.{u} (toFrOp M L hL ≫ b)) (openPoint.{u} M U) ⟶ c) (hh : HEq h h') :
    SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} (CubeCollage.toFrOp n ≫ b))
          (P := fun v ↦ CubeCollage.IsCubesVertex v.down)
          (PartialSection.ofSection (Θ.pullback (CubeCollage.toFrOp n)))
          ⟨CubeCollage.familyVertex (FrFam.single (Sum.inr (M.openPiece L hL U)))⟩ h)
        (vertexValue (upMap.{u} (CubeCollage.toFrOp n ≫ b))
          (PartialSection.ofSection (Θ.pullback (CubeCollage.toFrOp n)))
          ⟨CubeCollage.familyVertex (FrFam.single (Sum.inr (M.openPiece L hL U)))⟩ h) ↔
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} (toFrOp M L hL ≫ b)) (P := IsDiscVertex M)
          (PartialSection.ofSection (Θ.pullback (toFrOp M L hL))) (openPoint M U) h')
        (vertexValue (upMap.{u} (toFrOp M L hL ≫ b))
          (PartialSection.ofSection (Θ.pullback (toFrOp M L hL))) (openPoint M U) h') := by
  have : SSet.Quasicategory (S.diagram.obj c) := S.isQuasicategory _
  let Φ : PartialSection (upMap.{u} b) S.diagram fun {_} _ ↦ True := PartialSection.ofSection Θ
  have hval : ∀ {X : SSet.{0}} (f : X ⟶ FrOp.{0} n) {m : SimplexCategoryᵒᵖ}
      (y : (RelativeExtension.over (upMap.{u} (f ≫ b)) c : SSet.{u}).obj m),
      (PartialSection.ofSection (Θ.pullback f)).val c y trivial =
        Φ.val c ((overAlong f b c).app m y) trivial := by
    intro X f m y
    refine (congrArg (fun s : NerveSection b S.diagram ↦
      (PartialSection.ofSection (s.pullback f)).val c y trivial)
      (PartialSection.ofSection_toNerveSection Θ)).symm.trans ?_
    exact PartialSection.ofSection_pullback_val Φ f y
  have ex : (CubeCollage.toFrOp n).app _
      (CubeCollage.familyVertex (FrFam.single (Sum.inr (M.openPiece L hL U)))) =
        (toFrOp M L hL).app _ (openVertex M U) :=
    CoherentNerve.vertex_ext rfl
  refine (isColimitCylinder_sliceCocone_along_iff
    (P := CubeCollage.IsCubesVertex) (Q := IsCubeOrBallVertex)
    (fun a ha ↦ CubeCollage.isCubeOrBallVertex_toFrOp ha)
    (fun a b ha _ ↦ by
      have := CubeCollage.isWeakEquivalence_fibreMap_toFrOp ha b
      rwa [Equiv.symm_apply_apply] at this)
    (fun a ha ↦ by
      have := CubeCollage.isWeakEquivalence_fibreMap_toFrOp ha
        (CubeCollage.familyVertex (FrFam.single (Sum.inr (M.openPiece L hL U))))
      rwa [Equiv.symm_apply_apply] at this)
    (fun q hq ↦ by
      obtain ⟨a, ha, e, he⟩ := CubeCollage.exists_isEquivalenceEdge_toFrOp hq
      exact ⟨a, e, ha, he⟩)
    Φ (hval _) h).trans ?_
  refine Iff.trans ?_ (isColimitCylinder_sliceCocone_along_iff
    (P := fun a ↦ DiscsAndFamilies.IsDiscs (coherentNerve.point ((toFamilies M).app _ a)))
    (Q := IsCubeOrBallVertex) (x := openVertex M U)
    (fun a ha ↦ isCubeOrBallVertex_toFrOp L hL ha)
    (fun a b ha _ ↦ by
      have := isWeakEquivalence_fibreMap_toFrOp L hL ha b
      rwa [Equiv.symm_apply_apply] at this)
    (fun a ha ↦ by
      have := isWeakEquivalence_fibreMap_toFrOp L hL ha (openVertex M U)
      rwa [Equiv.symm_apply_apply] at this)
    (fun q hq ↦ by
      obtain ⟨a, ha, e, he⟩ := exists_isEquivalenceEdge_toFrOp L hL hq
      exact ⟨a, e, ha, he⟩)
    Φ (hval _) h').symm
  revert h'
  intro h' hh
  have key : ∀ (z z' : (FrOp.{0} n) _⦋0⦌), z = z' →
      ∀ (k : vertexObj (upMap.{u} b) ⟨z⟩ ⟶ c) (k' : vertexObj (upMap.{u} b) ⟨z'⟩ ⟶ c), HEq k k' →
      (SSet.IsColimitCylinder
          (sliceCocone (upMap.{u} b) (P := fun v ↦ IsCubeOrBallVertex v.down) Φ ⟨z⟩ k)
          (vertexValue (upMap.{u} b) Φ ⟨z⟩ k) ↔
        SSet.IsColimitCylinder
          (sliceCocone (upMap.{u} b) (P := fun v ↦ IsCubeOrBallVertex v.down) Φ ⟨z'⟩ k')
          (vertexValue (upMap.{u} b) Φ ⟨z'⟩ k')) := by
    rintro z _ rfl k k' hk
    obtain rfl := eq_of_heq hk
    exact Iff.rfl
  exact key _ _ ex h h' hh

end Canon.DiscsAndOpens

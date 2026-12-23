/-
The regular value of a boundary value from an exact factor and splitting in the target.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.FusArrow
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.EndOfRegular
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.FusPairs
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.Reconstruction

/-!
# The regular value from an exact factor

In the setting of Theorem A′, an arrow of the part from a unit to an object over the value at the
point, which has as exact factor an arrow with the value of the regular module of a fusion category
`Ψ`, has that value and endomorphisms `Ψ`, provided idempotents split in the target on arrows into
units out of objects whose products with their duals lie in `Fus`.

* `HigherFusion.FusEmbedding.SplitsOverFus`: this proviso.
* `HigherFusion.FusEmbedding.regularValue_of_isExactFactor`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- In the target, idempotents split on the arrows into units out of objects whose products with
their duals lie in `Fus`. -/
def SplitsOverFus : Prop :=
  ∀ (z z' d : (E.part.obj (1 : ℕ)).Obj) (e : (E.model.obj (1 : ℕ)).Obj), IsUnitObj E.part d →
    ∀ (_ : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk z) (hoCat.mk z')),
    (letI := tensorCategory E.part_complete;
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk z ⊗ hoCat.mk z')) →
    SplitsIdempotents (homSpaceMap (E.partι.app (1 : ℕ)) z d)

/-- **The regular value**: an arrow with exact factor of regular value has that value and the
fusion category as endomorphisms. -/
theorem regularValue_of_isExactFactor (hsplit : E.SplitsOverFus)
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} {s : (C.obj (1 : ℕ)).Obj}
    {Ξ Ψ : FinTensorCat.{0, 0, 1} ℂ}
    (hs : IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s)
    (hv : E.IsObjValue Ξ s) (hΨ : IsFusionCat Ψ) {a b p : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} {r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj}
    (hb : E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (hr : E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)))
    (h : IsExactFactor (n := 0) (E.part_complete.2 (1 : ℕ)) f r) :
    E.IsEndCategory Ψ.carrier f ∧
      E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) f)) := by
  have hd : HasDuals E.part :=
    ((isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1 E.isPart.2.1.2).2
  obtain ⟨b', ⟨hbb⟩⟩ := exists_exactPairing_left E.part_complete hd b
  obtain ⟨p', ⟨hpp⟩⟩ := exists_exactPairing_left E.part_complete hd p
  have hp : E.IsObjValue Ψ (objMap (E.partι.app (1 : ℕ)) p) :=
    E.isObjValue_of_isArrowValue (regularFromVect Ψ) _ hr
  have hf : E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) f)) := by
    refine E.isArrowValue_of_isExactFactor h hr hpp hbb (fun z d hd' hz => ?_) fun z d hd' hz => ?_
    · obtain ⟨z', ⟨hzz⟩⟩ := exists_exactPairing_left E.part_complete hd z
      obtain ⟨e, he⟩ := E.exists_obj_iso_dualTensor hs hv hb hp hbb hpp hzz (Or.inl hz)
      exact hsplit z z' d e hd' hzz he
    · obtain ⟨z', ⟨hzz⟩⟩ := exists_exactPairing_left E.part_complete hd z
      obtain ⟨e, he⟩ := E.exists_obj_iso_dualTensor hs hv hb hp hbb hpp hzz (Or.inr hz)
      exact hsplit z z' d e hd' hzz he
  have := hΨ.1
  exact ⟨E.isEndCategory_of_isArrowValue_regular f hf, hf⟩

end HigherFusion.FusEmbedding

end

/-
Regular factors in the fibrant models of the part.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FibrantPart
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.LabelTransport
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RegularFactorLifts

/-!
# Regular factors in the fibrant models of the part

In the fibrant models of the fully dualizable part, a monoidal left adjoint that keeps multiples,
from the endomorphisms of a nonzero arrow out of a unit to those of an arrow into an object of the
model of `Fus`, is whiskering of the endomorphisms of an arrow of regular value.

* `HigherFusion.FusEmbedding.exists_regularFactor_fibrantPart`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

set_option maxHeartbeats 800000 in
-- The terms unfold to the homotopy categories of the fibrant models at literal dimensions.
/-- **Regular factors in the fibrant models**, for targets among the images of the model. -/
theorem exists_regularFactor_fibrantPart {u x s : (fibrantModel (E.part.obj (1 : ℕ))).Obj}
    (hu : IsUnitObj (fibrantGamma E.part) (m := (1 : ℕ)) u) {m : (E.model.obj (1 : ℕ)).Obj}
    (hm : Nonempty (hoCat.mk (objMap (E.fibrantPart.incl.app (1 : ℕ)) m) ≅ hoCat.mk s))
    {f : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace u x).Obj}
    (hf : ¬ Subsingleton
      (End (hoCat.mk (((fibrantModel (E.part.obj (1 : ℕ))).homSpace u x).idHom f))))
    (W : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace u s).Obj)
    (H : hoCat (((fibrantModel (E.part.obj (1 : ℕ))).homSpace u x).homSpace f f) ⥤
      hoCat (((fibrantModel (E.part.obj (1 : ℕ))).homSpace u s).homSpace W W))
    (hH : LiftsMonoidally
      (isCompleteNFoldSegal_homSpace (E.fibrantPart.part_complete.2 (1 : ℕ)) u x)
      (isCompleteNFoldSegal_homSpace (E.fibrantPart.part_complete.2 (1 : ℕ)) u s) H)
    (hmul : ∀ {a : hoCat (closedTwo ((fibrantGamma E.part).map (SegalGamma.unitHom (1 : ℕ))))}
      (φ : a ⟶ a) {g g'} (η θ : g ⟶ g'),
      IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ))
    (hadj : H.IsLeftAdjoint) :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (fibrantModel (E.part.obj (1 : ℕ))).Obj)
      (r : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace u p).Obj)
      (π' : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace p s).Obj),
      IsFusionCat Ψ ∧
      E.fibrantPart.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.fibrantPart.partι.app (1 : ℕ)) u p) r)) ∧
      HasWhiskerFactor (n := 0) (E.fibrantPart.part_complete.2 (1 : ℕ)) H r π' := by
  obtain ⟨Ξ, N, T, _, _, _, hT, hlin, hback⟩ := E.fibrantPart.exists_label_transport hu hm W
  exact E.fibrantPart.exists_regularFactor_of_label hu hf W N T hT hlin hback H hH hmul

end HigherFusion.FusEmbedding

end

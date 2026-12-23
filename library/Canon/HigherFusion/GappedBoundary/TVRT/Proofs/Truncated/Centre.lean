/-
The truncation of a theory with values in Fus.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ModelDuals
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LoopMap
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.ModelValues
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Truncation
import Canon.Lemmas.HigherFusion.GappedBoundary.FSCat

/-!
# The truncation of a Turaev–Viro theory at the bounding circle

* `FurtherNotions.isPointedCircleValue_truncationIn`: the Reshetikhin–Turaev theory associated to a
  theory with values in `Fus` has at the bounding circle the Drinfeld centre of the value at the
  point, with the unit object for the disc.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherFusion TensorCat
open FurtherProofs.TVRT

noncomputable section

namespace FurtherNotions

/-- The truncation of a Turaev–Viro theory in `Cat_ℂ` has the Drinfeld centre of the value at the
point as its value at the bounding circle, with the unit as the object of the disc. -/
theorem isPointedCircleValue_truncationIn {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj)
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T)))
    (J : FullyFaithfulLoopMap T) :
    J.catC.IsPointedCircleValue (truncationIn T J) (DrinfeldCenter Φ.carrier) (𝟙_ _) := by
  have := (show IsCentreOf (DrinfeldCenter Φ.carrier) Φ from .refl ℂ _).isMultifusion hΦ
  obtain ⟨l⟩ := nonempty_loopComparisons_model E hΦ T hT
  exact isPointedCircleValue_liftedTruncation E.model_complete E.hasDuals_model T l (𝟭 _)
    (Iso.refl _) J.catC J.toCatC (FurtherProofs.CatC.fullyFaithful_comp
      J.toFSCat.2.2 (Supplements.isDwyerKanEquivalence_homSpaceMap_fsCatι J.catC)
      (J.catC.monoidal.1.1 (1 : ℕ)))

end FurtherNotions

end

import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.DualsInvariance
import Canon.HigherFusion.GappedBoundary.BoundaryLift

/-!
# The model of `Fus` has duals

## Main results

* `HigherFusion.FusEmbedding.hasDuals_model`
-/

open CategoryTheory HigherCat HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The model of `Fus` has duals. -/
theorem hasDuals_model : HasDuals E.model := by
  obtain ⟨hF, hd⟩ := (isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1
    (isFullyDualizableCategory_fusGamma E.pres)
  exact hasDuals_of_weakEquivalence (by decide) E.toFus E.model_complete hF
    (fun m K => E.toFus_weakEquivalence m K) hd

end HigherFusion.FusEmbedding

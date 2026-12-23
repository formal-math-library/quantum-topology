import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.ConfigSmoothing
import Canon.CobordismSingularities.Structured.Proofs.Excision.FrameSpaces
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkProjectionsOfDatum

/-!
# Roomy configurations of a datum can be smoothed

## Main results

* `CobordismSingularities.Structured.Excision.hasConfigSmoothing_ofShape`: for the shape of a
  singularity datum with Hausdorff spaces of labels.
-/

noncomputable section

namespace CobordismSingularities.Structured.Excision

/-- **Roomy families of configurations of a datum can be smoothed.** -/
theorem hasConfigSmoothing_ofShape {n k : ℕ} (X : StructuredSingularityDatum n k)
    [∀ j : Fin (k + 1), T2Space (X.bundle j).Base] (m : ℕ) (K : Fin n → ℕ) :
    HasConfigSmoothing (ofShape X.toStructuredShape) m K :=
  have (j : Fin (k + 1)) := continuousSMul_frame X.toStructuredShape j
  have (j : Fin (k + 1)) := t2Space_frame X.toStructuredShape j
  hasConfigSmoothing X.length_le (isLinkData_ofShape X) (Collar.isLinkFamily_ofShape X)
    (hasLinkProjections_ofShape X) m K

end CobordismSingularities.Structured.Excision

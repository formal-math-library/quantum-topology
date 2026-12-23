import Canon.CobordismSingularities.Structured.Proofs.Collar.BandedLinksOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Collar.ForgetLocal
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedBase
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetExtend
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReading
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum

/-!
# Identifications extend from the boundary

An identification given on a closed neighbourhood of the boundary of a simplex, over classes of
frames in a compact set, is read as offsets and lifts; these are continued over the whole simplex
and give an identification with the same walls over the boundary.  So the linked shapes of a datum
have extended identifications.

## Main results

* `CobordismSingularities.Collar.hasExtendedIdentifications`: identifications extend.
* `CobordismSingularities.Collar.hasExtendedIdentifications_ofShape`: those of a datum extend.
-/

open Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape IsLinkData IsLinkFamily ofShape
  isLinkData_ofShape)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- **Identifications extend.** An identification on a closed neighbourhood of the boundary, over
classes of frames in a compact set, extends from the boundary, when the links form a family and
are banded. -/
theorem hasExtendedIdentifications [T2Space (X.Frame (Fin.last k).succ)]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
      (X.Frame (Fin.last k).succ)]
    (hk : k < n) (hX : IsLinkData X) (hF : IsLinkFamily X) (hB : HasBandedLinks X) :
    HasExtendedIdentifications X := fun _ _ _ _ L Q _ hσ hL hLval hQ hnb hω ↦
  have hLσ : ∀ x ∈ doubleOn _ Q, pointClasses _ x ⊆ L :=
    fun x _ ↦ pointClasses_subset hLval x
  let ⟨_, _, _, _, _, _, _, H, heq⟩ := hω.exists_offsetData hk hX hF hB hσ hQ hL hLσ
  let ⟨ω', hω', hbd⟩ := H.exists_isIdentification_extend hk hX hB hσ hL hLval hQ hnb
  ⟨ω', hω', fun β c z hz ⟨j, hj⟩ ↦ (hbd β c z hz ⟨j, hj⟩).trans
    (heq β c z hz (mem_of_mem_nhds (hnb _ ⟨j, hj⟩)))⟩

/-- **The identifications with the links of a datum extend**, over a Hausdorff base. -/
theorem hasExtendedIdentifications_ofShape (X : StructuredSingularityDatum n (k + 1))
    [T2Space (X.bundle (Fin.last k).succ).Base] :
    HasExtendedIdentifications (ofShape X.toStructuredShape) :=
  haveI := t2Space_topFrame X
  haveI := continuousSMul_topFrame X
  hasExtendedIdentifications X.length_le (isLinkData_ofShape X) (isLinkFamily_ofShape X)
    (hasBandedLinks_ofShape X)

end CobordismSingularities.Collar

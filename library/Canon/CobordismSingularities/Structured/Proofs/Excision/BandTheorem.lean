import Canon.CobordismSingularities.Structured.Proofs.Excision.BandForgetLocal
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandModels
import Canon.CobordismSingularities.Structured.Proofs.Excision.Export
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkProjectionsOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlueCollar
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlueKan

/-!
# Excision for structured configurations from the laws of the links

When the links of a shape are compact manifolds read through frames, near each frame with local
projections onto their strata, the configurations with a band are equivalent to the union of their
two parts and forgetting the band is an equivalence.  So, for every target, the configurations
are glued from those without deepest stratum and the collar families along those of the latter
without deepest stratum.

## Main results

* `CobordismSingularities.Structured.Excision.isEquivFor_attached_bandSub_of_isLinkData`: excision
  with bands.
* `CobordismSingularities.Structured.Excision.isCocartesianFor_collar`: excision for
  configurations.
* `CobordismSingularities.Structured.Excision.isCocartesianFor_collar_ofShape`: excision for the
  configurations of a structured datum.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Excision with bands.** The union of the parts of the band is an equivalence into the
configurations with a band for every target. -/
theorem isEquivFor_attached_bandSub_of_isLinkData (hC : IsTarget C) (hk : k + 1 ≤ n)
    (hX : IsLinkData X) (hP : HasLinkProjections X) :
    IsEquivFor C (Sub.homOfLE (attached_le_bandSub X)) :=
  isEquivFor_attached_bandSub X hC hk
    (isExcisionClass_bandSub X (hasGluedSmoothWalls X hP) (hasGluedCollarWalls X hP))
    fun _ _ hb hc hM hN hK hKbox ↦ exists_bandModels hk hX hb hc hM hN hK hKbox

/-- **Excision for structured configurations.** For every target the configurations are glued
from those without deepest stratum and the collar families along the collar families without
deepest stratum. -/
theorem isCocartesianFor_collar (hC : IsTarget C) (hk : k + 1 ≤ n) (hX : IsLinkData X)
    (hP : HasLinkProjections X) :
    IsCocartesianFor C (collarToConfigLower X) (Sub.homOfLE (collarLowerSub_le_collarSub X))
      (Sub.homOfLE (lowerSub_le_configSub X)) (collarToConfig X) :=
  isCocartesianFor_collar_of_forget hC hk (hasGluedSmoothWalls X hP) (hasGluedCollarWalls X hP)
    (isEquivFor_attached_bandSub_of_isLinkData hC hk hX hP) _
    (isEquivFor_forget_bandSub (hasGluedSmoothWalls X hP) (hasGluedCollarWalls X hP) hk hC)

/-- **Excision for a structured datum.** The configurations of a structured datum are glued, for
every target, from those without deepest stratum and the collar families along the collar families
without deepest stratum. -/
theorem isCocartesianFor_collar_ofShape (hC : IsTarget C) (hk : k + 1 ≤ n)
    (Y : StructuredSingularityDatum n (k + 1)) :
    IsCocartesianFor C (collarToConfigLower (ofShape Y.toStructuredShape))
      (Sub.homOfLE (collarLowerSub_le_collarSub (ofShape Y.toStructuredShape)))
      (Sub.homOfLE (lowerSub_le_configSub (ofShape Y.toStructuredShape)))
      (collarToConfig (ofShape Y.toStructuredShape)) :=
  isCocartesianFor_collar hC hk (isLinkData_ofShape Y) (hasLinkProjections_ofShape Y)

end CobordismSingularities.Structured.Excision

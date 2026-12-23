import Canon.CobordismSingularities.Proofs.Excision.Band
import Canon.CobordismSingularities.Proofs.Excision.ConfigKan

/-!
# The configurations with a band form a class for excision

The configurations with the fixed band are those configurations with weights all of whose members
have it, so they are kept by pullbacks, trimmings and insertions of cuts, are decided near each
parameter and are glued over horns.  The same holds for any class of configurations cut down by
the band, in particular for those without the deepest stratum.

## Main results

* `CobordismSingularities.Excision.isExcisionClass_bandInter`: the band cuts a class to a class.
* `CobordismSingularities.Excision.isExcisionClass_bandSub`: the configurations with bands.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} (X : SingularityShape n (k + 1))

/-- A class of configurations, with the fixed band, is a class for excision. -/
theorem isExcisionClass_bandInter {Z : Local.Sub (fieldBord (configType X))}
    (hZ : IsExcisionClass Z) :
    IsExcisionClass (Local.Sub.inter (memberSub (isMemberInvariant_isBand X))
      (anyWeight (BandWeight X) Z)) :=
  hZ.valuePreimage.memberInter (isMemberInvariant_isBand X)

/-- **The configurations with the fixed band form a class for excision.** -/
theorem isExcisionClass_bandSub : IsExcisionClass (bandSub X) :=
  isExcisionClass_bandInter X (isExcisionClass_configSub X)

end CobordismSingularities.Excision

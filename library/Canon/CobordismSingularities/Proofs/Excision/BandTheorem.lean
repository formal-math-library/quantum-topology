import Canon.CobordismSingularities.Proofs.Excision.BandForgetLocal
import Canon.CobordismSingularities.Proofs.Excision.BandLocalityUnion
import Canon.CobordismSingularities.Proofs.Excision.LowerForget

/-!
# Excision for configurations from the band

Forgetting the band is an equivalence from each part of the band to the configurations without
top stratum, to the collar parts and to their intersections, and from all configurations with
bands to all configurations.  When the top strata have links, the union of the configurations
without top stratum and of the collar parts is therefore an equivalence into all configurations.

## Main results

* `CobordismSingularities.Excision.isEquivFor_attached_configSub`: excision for configurations.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open Collar (attached)

variable {n k : ℕ} (X : SingularityShape n (k + 1))

/-- Forgetting the band takes its lower part to the configurations without top stratum. -/
theorem mapsInto_forget_lowerBand :
    Sub.MapsInto (forgetWeight (configType X) (BandWeight X)) (lowerBand X) (lowerSub X) :=
  fun z hz ↦ forget_mem_lowerSub z hz

/-- Forgetting the band takes configurations with bands to configurations. -/
theorem mapsInto_forget_bandSub :
    Sub.MapsInto (forgetWeight (configType X) (BandWeight X)) (bandSub X) (configSub X) :=
  fun _ hz ↦ hz.2

variable {X} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Excision for configurations.** When the top strata have links, the union of the
configurations without top stratum and the collar parts is an equivalence into all
configurations. -/
theorem isEquivFor_attached_configSub (hC : IsTarget C) (hk : k + 1 ≤ n)
    (hlink : ∀ x : X.Label (Fin.last k).succ, X.IsLink (Fin.last k) x) :
    IsEquivFor C (Sub.homOfLE (attached_le_configSub X)) :=
  isEquivFor_attached_configSub_of_forget hC (forgetWeight (configType X) (BandWeight X))
    (fun x y h ↦ valueSetSub_bandUpper_inter_le x y h) (mapsInto_forget_lowerBand X)
    (fun _ {_ _} z hz ↦ forget_mem_collarPartSub z hz) (mapsInto_forget_bandSub X)
    (attached_le_bandSub X) (isEquivFor_forget_lowerBand X hk hC _)
    (fun x ↦ isEquivFor_forget_bandUpper (Nat.lt_of_succ_le hk) (hlink x) hC _)
    (fun x ↦ isEquivFor_forget_bandLower_inter_bandUpper (Nat.lt_of_succ_le hk) (hlink x) hC _)
    (isEquivFor_forget_bandSub hk hC) (isEquivFor_attached_bandSub X hC hk hlink)

end CobordismSingularities.Excision

end

import Canon.CobordismSingularities.Proofs.Assembly.Squares
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandLocalityUnion
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarForget
import Canon.CobordismSingularities.Structured.Proofs.Excision.LowerForget

/-!
# Excision for structured configurations

The two parts of the configurations with a band and their common part form a pushout with their
union, which is equivalent to all configurations with a band.  Forgetting what is no longer used
takes the four to the configurations without deepest stratum, the collar families, those without
deepest stratum and all configurations.  So the configurations are glued, for every target, from
those without deepest stratum and the collar families.

## Main results

* `CobordismSingularities.Structured.Excision.isCocartesianFor_bandParts`: the square of the band.
* `CobordismSingularities.Structured.Excision.isCocartesianFor_collar_of_forget`: the square of
  collar families, when forgetting bands is an equivalence on all configurations.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismLow.Opens (fieldBord)
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision (forgetWeight valueSetSub)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1)) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The lower part of the band lies in the configurations with a band. -/
theorem lowerBand_le_bandSub : lowerBand X ≤ bandSub X :=
  fun _ _ _ h ↦ h.2

/-- The upper part of the band lies in the configurations with a band. -/
theorem upperBand_le_bandSub : upperBand X ≤ bandSub X :=
  fun _ _ _ h ↦ h.2

/-- **The square of the band.** When the union of the parts of the band is an equivalence into
the configurations with a band, the parts and their common part form a cocartesian square with
these configurations. -/
theorem isCocartesianFor_bandParts (hC : IsTarget C)
    (he : IsEquivFor C (Sub.homOfLE (attached_le_bandSub X))) :
    IsCocartesianFor C (Sub.homOfLE (Sub.inter_le_left (lowerBand X) (upperBand X)))
      (Sub.homOfLE (Sub.inter_le_right (lowerBand X) (upperBand X)))
      (Sub.homOfLE (lowerBand_le_bandSub X)) (Sub.homOfLE (upperBand_le_bandSub X)) :=
  (isCocartesianFor_iff_isEquivFor_gap hC
    (Sub.isPushout_of_le_union (Sub.inter_le_left (lowerBand X) (upperBand X))
      (Sub.inter_le_right _ _) (Collar.le_attached (lowerBand X) fun _ : Unit ↦ upperBand X)
      (Collar.part_le_attached (lowerBand X) (fun _ : Unit ↦ upperBand X) ()) le_rfl
      fun _ _ _ h ↦ h.imp id fun ⟨_, hz⟩ ↦ hz)
    _ (Sub.homOfLE_comp _ _) (Sub.homOfLE_comp _ _)).2 he

variable {X}

/-- **The square of collar families.** When the union of the parts of the band and forgetting the
band on all configurations are equivalences, the configurations are glued from those without
deepest stratum and the collar families, along those of the latter without deepest stratum. -/
theorem isCocartesianFor_collar_of_forget (hC : IsTarget C) (hk : k + 1 ≤ n)
    (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X)
    (he : IsEquivFor C (Sub.homOfLE (attached_le_bandSub X)))
    (hB : Sub.MapsInto (forgetWeight (configType X) (ℝ × TopDatum X)) (bandSub X) (configSub X))
    (eW : IsEquivFor C
      (Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X)) (bandSub X) (configSub X)
        hB)) :
    IsCocartesianFor C (collarToConfigLower X) (Sub.homOfLE (collarLowerSub_le_collarSub X))
      (Sub.homOfLE (lowerSub_le_configSub X)) (collarToConfig X) := by
  have hV : Sub.MapsInto (bandToCollar X) (upperBand X) (collarSub X) :=
    fun z h ↦ bandToCollar_mem_collarSub z h
  have hUV : Sub.MapsInto (bandToCollar X) (Sub.inter (lowerBand X) (upperBand X))
      (collarLowerSub X) :=
    fun z h ↦ bandToCollar_mem_collarLowerSub z h
  have hU : Sub.MapsInto (forgetWeight (configType X) (ℝ × TopDatum X)) (lowerBand X)
      (lowerSub X) :=
    fun z h ↦ forget_mem_lowerSub z h
  exact (isCocartesianFor_iff_of_isEquivFor
    (isEquivFor_bandToCollar_bandLower_inter_bandUpper hC hk hW hX hUV)
    (isEquivFor_forget_lowerBand X hk hW hX hC hU)
    (isEquivFor_bandToCollar_bandUpper hC hk hW hX hV) eW rfl rfl rfl rfl
    ((Sub.homOfLE_comp _ _).trans (Sub.homOfLE_comp _ _).symm)
    (collarToConfigLower_homOfLE X)).1 (isCocartesianFor_bandParts X hC he)

end CobordismSingularities.Structured.Excision

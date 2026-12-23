import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandPushDeformation

/-!
# Forgetting the band of structured configurations is local

A halved configuration has one collar width, and so does a halved configuration with a band.  On
configurations with one width forgetting the band is a weak equivalence, so it is local on all.

## Main results

* `CobordismSingularities.Structured.Excision.isLocal_bandUniformSub_le`: one width, with bands.
* `CobordismSingularities.Structured.Excision.isLocal_forget_bandSub`: forgetting the band is
  local.
* `CobordismSingularities.Structured.Excision.isEquivFor_forget_bandSub`: it is an equivalence
  for a target.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision (forgetWeight)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- The configurations with band and one width are configurations with bands. -/
theorem bandUniformSub_le : bandUniformSub X ≤ bandSub X :=
  fun _ _ _ h ↦ ⟨h.1, h.2.1⟩

variable (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X)

include hW hX in
/-- **One width, with bands.** The configurations with band and one collar width include locally
in all configurations with bands. -/
theorem isLocal_bandUniformSub_le :
    Local.IsLocal (Local.Sub.homOfLE (bandUniformSub_le (X := X))) :=
  Local.IsLocal.of_comp_comp (α := Local.Sub.homOfLE (bandUniformSub_le (X := X)))
    (β := Tower.halve (bandSub X) (bandUniformSub X) fun h ↦
      ⟨((isExcisionClass_bandSub X hW hX).trim _ h).1, mem_uniformCollarSub_halve h.2⟩)
    (Tower.isLocal_halve (isExcisionClass_bandUniformSub X hW hX).trim)
    (Tower.isLocal_halve (isExcisionClass_bandSub X hW hX).trim)

include hW hX in
/-- **Forgetting the band is local.** -/
theorem isLocal_forget_bandSub (hk : k + 1 ≤ n) :
    Local.IsLocal (Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      (bandSub X) (configSub X) fun _ hz ↦ hz.2) :=
  Local.Sub.isLocal_restrictMap_of_homOfLE _ (bandUniformSub_le (X := X))
    (uniformCollarSub_le X) (mapsInto_forget_bandUniformSub X) _
    (isLocal_bandUniformSub_le hW hX) (isLocal_uniformCollarSub_le X hW)
    (Local.isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_forget_uniform hk hW hX d))

include hW hX in
/-- **Forgetting the band is an equivalence for every target.** -/
theorem isEquivFor_forget_bandSub (hk : k + 1 ≤ n)
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : Local.IsTarget C) :
    IsEquivFor C (Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      (bandSub X) (configSub X) fun _ hz ↦ hz.2) :=
  .of_isLocal (isLocal_forget_bandSub hW hX hk) hC

end CobordismSingularities.Structured.Excision

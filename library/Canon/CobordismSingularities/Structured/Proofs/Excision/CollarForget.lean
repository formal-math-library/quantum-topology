import Canon.CobordismSingularities.Proofs.Excision.BandCollar
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarSqueeze
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandKan
import Canon.CobordismSingularities.Structured.Proofs.Excision.LowerWide

/-!
# Forgetting the weights of the collar parts

Forgetting the weights is a bijection from the configurations with band inside the set of the
collar onto the collar families with points within the band or on the deepest stratum only.  As
squeezing takes all collar families into the band, it is an equivalence onto the collar families,
and from those also in the lower set onto the collar families without deepest stratum.

## Main results

* `CobordismSingularities.Structured.Excision.isEquivFor_bandToCollar_bandUpper`: the collar
  families.
* `CobordismSingularities.Structured.Excision.isEquivFor_bandToCollar_bandLower_inter_bandUpper`:
  those without deepest stratum.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow.Local
open CobordismLow.Opens (fieldBord value)
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Excision (coordPart valueSetSub fold
  isEquivFor_restrictMap_of_bijective)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The configurations with band inside the set of the collar. -/
def upperBand : Sub (fieldBord (bandType X)) :=
  valueSetSub (D := bandType X) (bandUpper X) (isOpen_bandUpper X) (bandSub X)

/-- The configurations with band inside the lower set. -/
def lowerBand : Sub (fieldBord (bandType X)) :=
  valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X)

variable {X} {d : Index n} {L : SimplexCategoryᵒᵖ}

/-- Forgetting the weights, a member inside the set of the collar has points within the band or on
the deepest stratum only. -/
theorem bandToCollar_mem_narrowPart {y : ((fieldBord (bandType X)).obj d).obj L}
    (hy : (upperBand X).Mem y) :
    (narrowPart X (collarSub X)).Mem (((bandToCollar X).app d).app L y) :=
  ⟨fun p ↦ ((mem_bandSub_iff y).1 hy.2).1.narrow p (hy.1 p), bandToCollar_mem_collarSub y hy⟩

/-- Configurations with band are determined by the collar families under them. -/
theorem bandToCollar_injective {y y' : ((fieldBord (bandType X)).obj d).obj L}
    (hy : (bandSub X).Mem y) (hy' : (bandSub X).Mem y')
    (e : ((bandToCollar X).app d).app L y = ((bandToCollar X).app d).app L y') : y = y' := by
  refine StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e :) fun p hp hp' ↦ ?_
  have hv : ((value (y : StructuredFamily (fieldStructure (bandType X)) _ _ _) ⟨p, hp⟩).1,
      (value (y : StructuredFamily (fieldStructure (bandType X)) _ _ _) ⟨p, hp⟩).2.2) =
      ((value (y' : StructuredFamily (fieldStructure (bandType X)) _ _ _) ⟨p, hp'⟩).1,
        (value (y' : StructuredFamily (fieldStructure (bandType X)) _ _ _) ⟨p, hp'⟩).2.2) :=
    StructuredFamily.value_congr e hp hp'
  refine ((((mem_bandSub_iff y).1 hy).1.value_eq ⟨p, hp⟩).trans ?_).trans
    (((mem_bandSub_iff y').1 hy').1.value_eq ⟨p, hp'⟩).symm
  exact congrArg (fun v : ConfigValue X × TopDatum X ↦
    ((v.1, (bandWidth p v.1, v.2)) : (bandType X).Value)) hv

/-- A narrow collar family carries a band inside the set of the collar. -/
theorem exists_upperBand_lift {z : ((fieldBord (collarType X)).obj d).obj L}
    (hz : (narrowPart X (collarSub X)).Mem z) :
    ∃ y, (upperBand X).Mem y ∧ ((bandToCollar X).app d).app L y = z := by
  let z' : StructuredFamily (fieldStructure (collarType X)) _ _ _ := z
  let y : ((fieldBord (bandType X)).obj d).obj L := bandOver z'
  have hb : IsBand (bandOver z') := hz.2.1.isBand fun p ↦ hz.1 p
  exact ⟨y, ⟨fun p ↦ hb.mem_bandUpper p (hz.1 p), (mem_bandSub_iff y).2 ⟨hb, hz.2.2⟩⟩, rfl⟩

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsTarget C) (hk : k + 1 ≤ n)
  (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X)

include hC hk hW hX in
/-- **Forgetting the weights of the collar parts** is an equivalence. -/
theorem isEquivFor_bandToCollar_bandUpper
    (hV : Sub.MapsInto (bandToCollar X) (upperBand X) (collarSub X)) :
    IsEquivFor C (Sub.restrictMap (bandToCollar X) (upperBand X) (collarSub X) hV) := by
  refine isEquivFor_restrictMap_of_bijective hC (t := narrowPart X (collarSub X))
    (fun _ h ↦ bandToCollar_mem_narrowPart h) (narrowPart_le X (collarSub X))
    (fun hy hy' e ↦ bandToCollar_injective hy.2 hy'.2 e) (fun z hz ↦ exists_upperBand_lift hz)
    (.of_isLocal (isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_narrowPart X
        (IsGlued.inter (isGlued_recordedSub X hX) (isGlued_anyWeight _ (isGlued_configSub X hW)))
        (isRestrictionClosed_collarSub X)
        (fun σ h hσ ↦ ⟨IsCollarFamily.pushCollar hσ.1 h, IsConfig.pushField hk hσ.2 h⟩) d)) hC) hV

include hC hk hW hX in
/-- **Forgetting the weights of the lower collar parts** is an equivalence. -/
theorem isEquivFor_bandToCollar_bandLower_inter_bandUpper
    (hUV : Sub.MapsInto (bandToCollar X) (Sub.inter (lowerBand X) (upperBand X))
      (collarLowerSub X)) :
    IsEquivFor C (Sub.restrictMap (bandToCollar X) (Sub.inter (lowerBand X) (upperBand X))
      (collarLowerSub X) hUV) := by
  refine isEquivFor_restrictMap_of_bijective hC (φ := bandToCollar X)
    (s := Sub.inter (lowerBand X) (upperBand X)) (t := narrowPart X (collarLowerSub X))
    (fun z h ↦ ⟨(bandToCollar_mem_narrowPart h.2).1, hUV z h⟩) (narrowPart_le X _)
    (fun hy hy' e ↦ bandToCollar_injective hy.2.2 hy'.2.2 e) (fun z hz ↦ ?_)
    (.of_isLocal (isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_narrowPart X
        (IsGlued.inter (isGlued_recordedSub X hX) (isGlued_anyWeight _ (isGlued_lowerSub X hW)))
        (isRestrictionClosed_collarLowerSub X)
        (fun σ h hσ ↦ ⟨IsCollarFamily.pushCollar hσ.1 h,
          IsConfig.pushField hk hσ.2.1 h, codim_le_pushField hσ.2.2 h⟩) d)) hC) hUV
  obtain ⟨y, hy, rfl⟩ := exists_upperBand_lift (X := X) (z := z)
    ⟨hz.1, hz.2.1, hz.2.2.1⟩
  exact ⟨y, ⟨⟨fun p ↦ ⟨hz.2.2.2 p, coordPart_ne_zero hz.2.2.1 hz.2.2.2 p⟩, hy.2⟩, hy⟩, rfl⟩

end CobordismSingularities.Structured.Excision

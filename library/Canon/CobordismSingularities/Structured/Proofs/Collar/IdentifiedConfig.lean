import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameLift
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedConeBelow
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedConeTop
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedWallsRegular

/-!
# Identifications give collar families

Where the data of links and the links as families obey their laws, the family given by an
identification over a configuration of classes is a configuration.  It is a collar family with
the classes as shadow and the walls of the identification recorded, so identifications over linked
frames give collar families with their walls recorded.

## Main results

* `CobordismSingularities.Collar.isConfig_identifiedFamily`: it is a configuration.
* `CobordismSingularities.Collar.hasRecordedFamilies`: identifications give collar families.
-/

open Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData IsLinkFamily IsConfig
  forgetCollar)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- **The family given by an identification is a configuration.** -/
theorem isConfig_identifiedFamily {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
    {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
    (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω) (hX : IsLinkData X)
    (hL : IsLinkFamily X) : IsConfig (forgetCollar (identifiedFamily hk hσ hω hX hL)) := fun _ ↦
  { standIn := fun p _ ↦ (isIdentifiedValue_value hk hσ hω hX hL p).1
    invariant := fun p hp y hy hfold ↦
      have ⟨h, he⟩ := invariant_identifiedFamily hk hσ hω hX hL p hp y hy hfold
      ⟨h, congrArg Prod.fst he⟩
    support := fun p hp _ hq ↦ support_identifiedFamily hk hσ hω hX hL p hp hq
    frame := fun p hp hpos j r hr ↦ frame_identifiedFamily hk hσ hω hX hL p hp hpos j r hr
    walls := fun p hp i r hr ↦ walls_identifiedFamily hk hσ hω hX hL p hp i r hr
    regular_walls := isRegularWalls_identifiedFamily hk hσ hω hX hL
    translated := fun i i' q₀ hq₀ ↦ translated_identifiedFamily hk hσ hω hX hL i i' hq₀
    collar := fun i q₀ hq₀ ↦ by
      induction i using Fin.lastCases with
      | last => exact collar_last_identifiedFamily hk hσ hω hX hL hq₀
      | cast i => exact collar_castSucc_identifiedFamily hk hσ hω hX hL i hq₀ }

/-- **Identifications give collar families with their walls recorded.** -/
theorem hasRecordedFamilies (hk : k < n) (hX : IsLinkData X) (hL : IsLinkFamily X) :
    HasRecordedFamilies X :=
  fun _ _ _ _ _ hσ hl hω ↦ ⟨identifiedFamily hk hσ hω hX hL,
    isConfig_identifiedFamily hk hσ hω hX hL, isCollarFamily_identifiedFamily hk hσ hω hX hL,
    isShadow_identifiedFamily hk hσ hω hX hL hl, isRecordedBy_identifiedFamily hk hσ hω hX hL⟩

end CobordismSingularities.Collar

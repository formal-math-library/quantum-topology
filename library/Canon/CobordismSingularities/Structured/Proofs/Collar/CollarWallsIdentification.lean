import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWallsCorners
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWallsFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWallsRegular

/-!
# The walls of a collar family are an identification

The walls read off a collar family over the moved points of its shadow satisfy the conditions of
an identification, when the links form families.

## Main results

* `CobordismSingularities.Collar.isIdentification_collarWalls`: they are one.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape IsConfig IsCollarFamily IsLinkData
  IsLinkFamily forgetCollar collarType)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}

/-- **The walls of a collar family are an identification** over its shadow. -/
theorem isIdentification_collarWalls (hk : k < n) (hX : IsLinkData X) (hF : IsLinkFamily X)
    (hc : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ) (hσ : IsClassConfig σ)
    (hs : IsShadow σ τ) : IsIdentification σ (collarWalls τ) where
  smul _ _ _ hz := smul_collarWalls hX hc hτ hs hz
  walls _ _ _ hz := isWalls_collarWalls hk hX hc hτ hs hz
  support _ _ _ hz j _ hw := (support_nonneg_collarWalls hk hX hc hτ hs hz j hw).1
  nonneg _ _ _ hz j _ hw := (support_nonneg_collarWalls hk hX hc hτ hs hz j hw).2
  corner _ _ _ hz i j hj _ hw := corner_collarWalls hk hX hF hc hτ hs hz i j hj hw
  radial _ _ hz := radial_collarWalls hX hc hτ hs hz
  const _ hq₀ := const_collarWalls hk hX hc hτ hs hq₀
  regular := regular_collarWalls hk hX hc hτ hσ hs
  translated i _ hq₀ := translated_collarWalls hX hc hτ hs i hq₀
  nested _ _ _ hz i e r hE j _ hw := nested_collarWalls hk hX hc hτ hs hz i e r hE j hw
  family := family_collarWalls hk hX hσ hc hτ hs

end CobordismSingularities.Collar

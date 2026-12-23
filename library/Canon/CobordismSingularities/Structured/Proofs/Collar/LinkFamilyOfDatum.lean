import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Walls
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Translated
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Collar
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Reps
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Regular

/-!
# The links of a singularity datum form families

The links of a structured singularity datum, read through frames, satisfy the laws of links as
configurations and as families.

## Main results

* `CobordismSingularities.Collar.isLinkFamily_ofShape`: the laws hold.
-/

open CobordismSingularities.Structured.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ}

/-- **The links of a structured singularity datum form families.** -/
theorem isLinkFamily_ofShape (X : StructuredSingularityDatum n k) :
    IsLinkFamily (ofShape X.toStructuredShape) where
  walls_zero _ _ _ _ h := walls_zero_ofShape X h
  walls _ _ _ _ _ h := walls_ofShape X h
  radial _ _ _ _ _ h := radial_ofShape X h
  corner _ _ _ _ _ h i' j hj _ hw he := corner_ofShape X h i' j hj hw he
  wall_zero _ _ _ _ _ h := wall_zero_ofShape X h
  corner_zero _ _ _ _ _ h := corner_zero_ofShape X h
  translated := translated_ofShape X
  collar := collar_ofShape X
  compact _ f₀ := compact_ofShape X f₀
  isClosed _ j := isClosed_ofShape X j
  eventually_rep _ _ _ _ _ h := eventually_rep_ofShape X h
  continuous_vec := continuous_vec_ofShape X
  regular := regular_ofShape X

end CobordismSingularities.Collar

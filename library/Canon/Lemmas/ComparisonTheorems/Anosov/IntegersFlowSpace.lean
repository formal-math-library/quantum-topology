/-
The flow space of the integers.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.TwoLines
import Canon.FurtherNotions.FlowSpace

/-!
# The flow space of the integers

Two parallel lines with opposite flows are a flow space of the integers.
-/

namespace ComparisonTheorems.Anosov.TwoLines

open Integers

/-- The flow space of the integers. -/
noncomputable def flowSpace : FlowSpace gen TwoLines where
  flow := flow
  ends := ends
  properSpace := inferInstance
  isIsometricSMul := inferInstance
  properlyDiscontinuousSMul := inferInstance
  exists_isCompact := exists_isCompact
  flow_smul := flow_smul
  runsTo_fst := exists_ray_fst
  runsTo_snd := exists_ray_snd
  ends_eq_iff := ends_eq_iff
  isQuotientMap_ends := isQuotientMap_ends

end ComparisonTheorems.Anosov.TwoLines

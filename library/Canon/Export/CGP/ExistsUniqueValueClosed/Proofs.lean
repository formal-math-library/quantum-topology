import Canon.Bridge.Proofs.Export.CGP.ClosedValue
import Canon.Export.CGP.ExistsUniqueValueClosed.Statements

/-!
# Closed decorated cobordisms have one invariant
-/

namespace Export

open QuantumGroup UnrolledSl2

/-- Every decorated cobordism from the empty decorated surface to itself has exactly one value.

Route: existence by the library's surgery presentations of the components
(`CGP.DecoratedCobordism.exists_isValue`); uniqueness by translation
(`CGP.DecoratedCobordism.isValue_iff_toOther`) to
`Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd` of the other part of the library, which carries
the invariance of the extended invariant. -/
theorem existsUnique_isValue_of_not_dvd_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (C : CGP.DecoratedCobordism (CGP.DecoratedSurface.empty r)
      (CGP.DecoratedSurface.empty r)) : ∃! z : ℂ, C.IsValue z := by
  have : r.AtLeastTwo := ⟨hr⟩
  have := CGP.DecoratedSurface.isEmpty_surface_empty r
  exact existsUnique_isValue_of_isEmpty h4 C

end Export

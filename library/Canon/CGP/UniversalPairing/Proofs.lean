/-
The invariant `Z` of closed decorated cobordisms is single valued.
-/
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.CGP.UniversalPairing
import Canon.Lemmas.CGP.EmptyValue

/-!
# The invariant `Z` has at most one value

Every closed decorated cobordism has at most one value of `Z`, at every level: there is none for
`r < 2` and for `4 ∣ r`, and otherwise the values are those of the translated cobordism.  So the
hypothesis of the associativity and unit axioms of the disjoint union holds.

## Main results

* `CGP.isSingleValued`: `Z` is single valued.
-/

namespace CGP

/-- `Z` has at most one value on every closed decorated cobordism. -/
theorem isSingleValued (r : ℕ) [NeZero r] : IsSingleValued r := by
  intro F G hF hG X v hv w hw
  have h4 : ¬ 4 ∣ r := DecoratedCobordism.IsValue.not_four_dvd hv
  have : r.AtLeastTwo := ⟨DecoratedCobordism.IsValue.two_le hv⟩
  exact (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd h4 _).unique
    (((isMonoidalTranslation_toOther h4).value X v).1 hv)
    (((isMonoidalTranslation_toOther h4).value X w).1 hw)

end CGP

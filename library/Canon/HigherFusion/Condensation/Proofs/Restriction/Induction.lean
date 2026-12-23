import Canon.HigherFusion.Condensation.Proofs.Restriction.WeakEquivalence

/-!
# Induction on the number of directions

Strict extension and strict uniqueness in `n + 1` directions may use the restriction equivalence
in fewer directions: by induction it then holds in every number of directions.

## Main results

* `HigherFusion.Condensation.restrictionEquivalence_of_inductionSteps`
-/

universe u

namespace HigherFusion.Condensation

/-- If the restriction equivalences in fewer directions give strict extension and strict
uniqueness, the restriction equivalence holds in every number of directions. -/
theorem restrictionEquivalence_of_inductionSteps
    (hext : ∀ n, (∀ m < n, RestrictionEquivalence.{u} m) → StrictExtension.{u} n)
    (huniq : ∀ n, (∀ m < n, RestrictionEquivalence.{u} m) → StrictUniqueness.{u} n) (n : ℕ) :
    RestrictionEquivalence.{u} n :=
  Nat.strong_induction_on n fun m ih => restrictionEquivalence_of_strict (hext m ih) (huniq m ih)

end HigherFusion.Condensation

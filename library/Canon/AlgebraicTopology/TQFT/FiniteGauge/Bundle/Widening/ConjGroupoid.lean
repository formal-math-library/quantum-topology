import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle

noncomputable section

namespace FiniteGaugeBundleWidening.ConjGroupoidProbe

open CategoryTheory

/-- `ℤ`, written multiplicatively, is infinite. -/
theorem infinite_multiplicative_int : Infinite (Multiplicative ℤ) :=
  Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

/-- Both facts at one instance, `G = ℤ`: the groupoid `ℤ//ℤ` has infinitely many objects, and
`G` is not finite. -/
theorem infinite_conjGroupoid_int :
    Infinite (ConjGroupoid (Multiplicative ℤ)) ∧ ¬ Finite (Multiplicative ℤ) :=
  haveI := infinite_multiplicative_int
  ⟨Infinite.of_injective _ (ActionCategory.objEquiv (ConjAct (Multiplicative ℤ)) _).injective,
    not_finite_iff_infinite.2 inferInstance⟩

end FiniteGaugeBundleWidening.ConjGroupoidProbe

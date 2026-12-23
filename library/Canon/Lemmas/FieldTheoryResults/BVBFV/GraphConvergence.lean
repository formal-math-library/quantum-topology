/-
The integrals of Feynman graphs on spaces of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData

/-!
# Feynman graphs on spaces of residual fields converge

## Main results

* `FieldTheoryResults.BVBFV.isConfigurationIntegrable_graphForm`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- **The integrals of all Feynman graphs converge** absolutely. -/
theorem isConfigurationIntegrable_graphForm {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P}
    {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}
    (Γ : FeynmanGraph V k (FeynmanGraph.boundaryWord l)) (δ : Γ.Decoration) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      fun x y w => (Supplements.formValue (W.graphForm Γ δ x y) w : ℂ) :=
  (congrArg (IsConfigurationIntegrable P.orientation P.boundaryOrientation)
    (W.graphIntegrand_next δ)).mp
    (QuantisationTheory.BVBFV.feynmanStateConverges W V.toInteraction k Γ.monomial l δ.next
      (W.isGraph_next δ))

end FieldTheoryResults.BVBFV

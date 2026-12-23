/-
The states of BF and split Chern–Simons theory are of bounded order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Proofs.ModelClauses
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundedOrder

/-!
# The states of the two models are of bounded order

The vertices of BF and of split Chern–Simons theory have at least three half-edges, so the states
of these theories are of bounded perturbative order.

## Main results

* `FieldTheoryResults.BVBFV.mem_boundedOrderStates_of_isNormalisedState`: the membership.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ∀ Q : PolarisedManifold n, Interaction n Q.M ι}
  {S : ∀ Q : PolarisedManifold n, Set (ResidualSpace Q)} {Z : Set (LaurentSeries ℂ)}
  {W : ResidualSpace P}

/-- **The normalised states of BF and split Chern–Simons theory are of bounded order.** -/
theorem mem_boundedOrderStates_of_isNormalisedState (h : IsBFOrSplitChernSimons V S Z)
    (hhidden : HiddenFacesVanish (V P) W.gaugeData)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState (V P) W ψ) :
    ψ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation :=
  (mem_boundedOrderStates_iff_of_isNormalisedState
    (three_le_arity_of_isBFOrSplitChernSimons h P) hψ).2
      (isClosedState_of_isNormalisedState W h hhidden hψ).1

end FieldTheoryResults.BVBFV

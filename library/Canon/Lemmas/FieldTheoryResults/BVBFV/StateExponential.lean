/-
The state of a BF-like theory as the exponential of its effective action.
-/
import Canon.Lemmas.Supplements.BVBFV.ConnectedGraphs
import Canon.Lemmas.Supplements.BVBFV.NormalisedState
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic

/-!
# The state as the exponential of the effective action

The Feynman series of a BF-like theory on a space of residual fields is an exponential: that of the
action on residual fields plus the connected Feynman graphs.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.graphSum_nil_eq_exp`: the graphs without fields.
* `FieldTheoryResults.BVBFV.ResidualSpace.state_eq_exp`: **the state is the exponential of the effective
  action.**
-/

open BVBFV Supplements QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit
open StatementNotions.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} (W : ResidualSpace P)
  (V : BFLikeTheory (n + 1) P.M (1 : ι → ℤ))

/-- A connected graph without fields has a vertex. -/
theorem constantCoeff_connectedGraphSum_nil :
    PowerSeries.constantCoeff (connectedGraphSum W V []) = 0 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, connectedGraphSum, PowerSeries.coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun Γ _ => if_neg fun h => ?_)
  rcases h.nonempty.some with v | v
  exacts [v.elim0, v.elim0]

/-- **The graphs without fields** sum up to the exponential of the connected ones. -/
theorem graphSum_nil_eq_exp : W.graphSum V [] =
    (PowerSeries.exp (LaurentPolynomial ℂ)).subst (connectedGraphSum W V []) :=
  PowerSeries.eq_exp_subst_of_derivative (constantCoeff_connectedGraphSum_nil W V)
    (by rw [W.graphSum_eq_feynmanState V, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_feynmanState_empty]) (derivative_graphSum_nil W V)

/-- **The state is the exponential of the effective action**: of the free action on residual fields
and the sum over the connected Feynman graphs. The graphs without fields, a power series in the
variable that counts vertices, stand in front. -/
theorem state_eq_exp [Fintype ι] [DecidableEq ι] (l : List (W.gaugeData.variables ι).Point) :
    W.state V.toInteraction l =
      (PowerSeries.exp (LaurentPolynomial ℂ)).subst (connectedGraphSum W V []) *
        exp (W.residualAction + connectedGraphSum W V) l := by
  have hc (b : ℤ) : twist b (connectedGraphSum W V) = connectedGraphSum W V := by
    rw [connectedGraphSum_eq]
    exact twist_eq_self_of_hasDegree (hasDegree_graphClassState W.deg_le _) b
  have hs : feynmanState V.toInteraction W.gaugeData P.orientation P.boundaryOrientation =
      (PowerSeries.exp (LaurentPolynomial ℂ)).subst (connectedGraphSum W V []) •
        exp (connectedGraphSum W V) := by
    rw [← graphSum_nil_eq_exp, ← W.graphSum_eq_feynmanState V]
    exact funext (graphSum_eq_mul_exponential W V)
  rw [state, hs, mul_smul', exp_add (twist_residualAction W) hc]
  rfl

end FieldTheoryResults.BVBFV.ResidualSpace

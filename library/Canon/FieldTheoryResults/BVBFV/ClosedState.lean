/-
Solutions of the modified quantum master equation in the space of states.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.FieldTheoryResults.BVBFV.VertexSum

/-!
# Closed states

The states on a space of residual fields that solve the modified quantum master equation of a
theory, with the vertex variable set to one.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.IsClosedState`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- The functional `ψ` is a **closed state** of the theory `V` on `W`: it lies in the space of
states of the residual fields of `W` and of the boundary fields, and solves the modified quantum
master equation `(ħ² Δ + Ω) ψ = 0`. The normalised states of BF and split Chern–Simons theory are
closed, if the hidden faces contribute zero
(`QuantisationTheory.BVBFV.isClosedState_of_isNormalisedState`).

See more: cmr-perturbative-quantum-gauge p.22
Convention: the vertex variable is set to one, so `ħ² Δ + Ω` is applied order by order in `ħ`. -/
def ResidualSpace.IsClosedState {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
    (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
    (ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) : Prop :=
  ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation ∧
    IsFormalImage (W.masterOperator V) ψ 0

end FieldTheoryResults.BVBFV

/-
The boundary operator as a sum over graphs.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData
import Canon.FieldTheoryResults.BVBFV.QuantumTheory

/-!
# The boundary operator as a sum over graphs

The boundary operator `Ω` of gauge-fixing data comes from the faces of configuration spaces on
which vertices collapse at the boundary.  For a BF-like theory it is the sum over the graphs that
collapse there, and so is the operator `ħ² Δ + Ω` of the modified quantum master equation.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.perturbationOperator_eq`
* `FieldTheoryResults.BVBFV.ResidualSpace.omega_eq_boundaryOperator`
* `FieldTheoryResults.BVBFV.ResidualSpace.master_eq_masterOperator`
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV.ResidualSpace

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
  {W : ResidualSpace P} {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **The perturbation `Ω_pert` comes from the faces of configuration spaces**: the sum over the
graphs that collapse at the boundary is that over the faces on which their vertices do. -/
theorem perturbationOperator_eq
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι W.Res P.aPart W.deg) StateRing) :
    W.perturbationOperator V F =
      perturbativeBoundaryOperator V.toInteraction W.gaugeData P.boundaryOrientation F :=
  funext fun l => congrArg PowerSeries.mk (funext fun _ => Finset.sum_congr rfl fun k _ =>
    congrArg _ (W.collapseTerm_eq (hF.2.1 []) k l))

/-- **The boundary operator is the sum over the graphs that collapse at the boundary**, and the
quantised de Rham differential. -/
theorem omega_eq_boundaryOperator
    {F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι Empty P.aPart Empty.elim) StateRing) :
    W.omega V.toInteraction F = W.boundaryOperator V F :=
  (W.boundaryOperator_eq_of_mem V hF (fun r => r.elim) fun r => r.elim).symm

/-- **The operator of the modified quantum master equation in terms of graphs.** -/
theorem master_eq_masterOperator
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι W.Res P.aPart W.deg) StateRing) :
    W.master V.toInteraction F = W.masterOperator V F :=
  (masterOperator_eq hF.2.1).symm

end FieldTheoryResults.BVBFV.ResidualSpace

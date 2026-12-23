/-
The boundary operator and the operator of the master equation of gauge-fixing data.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# The modified quantum master equation of gauge-fixing data

A space of residual fields with its propagator gives the operator `Ω` on functionals of boundary
fields and the operator `ħ² Δ + Ω` on functionals of residual and boundary fields.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.omega`: the boundary operator `Ω`.
* `FieldTheoryResults.BVBFV.ResidualSpace.master`: the operator `ħ² Δ + Ω`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}

/-- The **boundary operator of gauge-fixing data** on functionals of the composite boundary
fields alone. It is `Ω₀` plus the sum over the graphs that collapse at the boundary
(`FieldTheoryResults.BVBFV.ResidualSpace.omega_eq_boundaryOperator`).

See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.63 -/
def ResidualSpace.omega (V : Interaction n P.M ι) (W : ResidualSpace P)
    (F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) :
    List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing :=
  _root_.BVBFV.boundaryOperator V (W.gaugeData.boundaryData W.propagator) P.boundaryOrientation F

/-- The **operator of the modified quantum master equation** `ħ² Δ + Ω` of gauge-fixing data, on
functionals of residual and boundary fields. It is `ħ² 1 ⊗ Δ + Ω ⊗ 1`: the Laplacian acts on the
residual fields and `Ω` on the boundary fields alone (`FieldTheoryResults.BVBFV.ResidualSpace.master_eq`).
Here `Ω` is `Ω₀` plus the sum over the graphs that collapse at the boundary
(`FieldTheoryResults.BVBFV.ResidualSpace.master_eq_masterOperator`). The Laplacian is the canonical one of the
odd symplectic space of residual fields, in coordinates of any Darboux basis
(`FieldTheoryResults.BVBFV.ResidualSpace.masterOperator_comap`).

See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.22 -/
def ResidualSpace.master (V : Interaction n P.M ι) (W : ResidualSpace P)
    (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing) :
    List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing :=
  _root_.BVBFV.masterOperator V W.gaugeData P.boundaryOrientation F

end FieldTheoryResults.BVBFV

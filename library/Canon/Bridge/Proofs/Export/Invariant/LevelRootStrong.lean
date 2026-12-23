/-
The roots of the levels in the set of roots of the invariant.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelColour
import Canon.Bridge.Proofs.QuantumLie.StrongKirbyRoot

/-!
# The roots of the levels are strong Kirby levels

## Main statements

* `Export.isStrongKirbyLevel_exp`
-/

noncomputable section

open QuantumGroup WRT.Lie

namespace Export

/-- At a multiple `ℓ` of the lacing number, at least that number times `h^∨`, the number
`exp (π i / (ℓ D))` is a strong Kirby level. -/
theorem isStrongKirbyLevel_exp {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) {ℓ : ℕ} (hℓd : C.rootLengthRatio ∣ ℓ)
    (hℓ : C.rootLengthRatio * C.dualCoxeterNumber ≤ ℓ) :
    IsStrongKirbyLevel C (Complex.exp (Real.pi * Complex.I / (ℓ * C.index))) := by
  rw [← coe_kirbyLevelRoot_toOther hC.1]
  refine isStrongKirbyLevel_kirbyLevelRoot hC ?_ ?_
  · rwa [CartanDatum.lacingNumber_toOther_eq_rootLengthRatio hC]
  · rwa [CartanDatum.lacingNumber_toOther_eq_rootLengthRatio hC,
      CartanDatum.dualCoxeterNumber_toOther hC]

end Export

end

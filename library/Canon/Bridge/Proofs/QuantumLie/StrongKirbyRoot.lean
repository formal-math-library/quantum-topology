/-
The roots of the levels are strong Kirby levels.
-/
import Canon.Bridge.Proofs.QuantumLie.StrongKirby
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.SUn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.WRTRoot

/-!
# The roots of the levels are strong Kirby levels

## Main statements

* `WRT.Lie.isStrongKirbyLevel_kirbyLevelRoot`: the root of a level `ℓ` of a simple Cartan datum,
  a multiple of the lacing number that is large enough, lies in `Z'_𝔤`.
* `WRT.Lie.isStrongKirbyLevel_typeA_exp`: so do the roots `exp (π i / ((m + 1) (k + m + 1)))` of
  the levels `k` of `SU(m + 1)`.
* `WRT.Lie.isStrongKirbyLevel_typeA_one_exp`: for `sl₂` the eighth root `exp (π i / 4)` is one,
  the level `0` of `SU(2)`.
-/

noncomputable section

open QuantumGroup

namespace WRT.Lie

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The root of a level is a strong Kirby level.** -/
theorem isStrongKirbyLevel_kirbyLevelRoot (hC : C.IsSimple) {ℓ : ℕ}
    (hℓd : C.toOther.lacingNumber ∣ ℓ)
    (hℓ : C.toOther.lacingNumber * C.toOther.dualCoxeterNumber ≤ ℓ) :
    IsStrongKirbyLevel C ((C.toOther.kirbyLevelRoot ℓ : ℂˣ) : ℂ) :=
  isStrongKirbyLevel_of_isWRTRoot hC
    ((C.isNormalisedSimple_toOther hC).isWRTRoot_kirbyLevelRoot hℓd hℓ)

/-- **The roots of the levels of `SU(m + 1)` are strong Kirby levels.** -/
theorem isStrongKirbyLevel_typeA_exp {m : ℕ} [NeZero m] (hC : (CartanDatum.typeA m).IsSimple)
    (k : ℕ) :
    IsStrongKirbyLevel (CartanDatum.typeA m) (Complex.exp (2 * Real.pi * Complex.I /
      (2 * (CartanDatum.typeA m).rootLengthRatio * (CartanDatum.typeA m).index *
        (k + (CartanDatum.typeA m).dualCoxeterNumber)))) := by
  rw [CartanDatum.exp_level_typeA hC k, ← Canon.CartanDatum.shiftedLevelRoot_typeA]
  refine isStrongKirbyLevel_of_isWRTRoot hC ?_
  rw [CartanDatum.toOther_typeA]
  exact Canon.CartanDatum.TypeA.isNormalisedSimple.isWRTRoot_kirbyLevelRoot
    (Dvd.intro _ rfl) (Canon.CartanDatum.le_shiftedLevel k)

/-- For `sl₂` the primitive eighth root of unity `exp (π i / 4)`, at which `ξ = -1`, is a strong
Kirby level. -/
theorem isStrongKirbyLevel_typeA_one_exp :
    IsStrongKirbyLevel (CartanDatum.typeA 1) (Complex.exp (Real.pi * Complex.I / 4)) := by
  have h := isStrongKirbyLevel_typeA_exp (m := 1) QuantumInvariant.isSimple_typeA_one 0
  rw [CartanDatum.rootLengthRatio_of_cartan_eq_A (C := CartanDatum.typeA 1) rfl,
    CartanDatum.typeA_dualCoxeterNumber, QuantumInvariant.index_typeA_one] at h
  convert h using 2
  norm_num
  ring

end WRT.Lie

end

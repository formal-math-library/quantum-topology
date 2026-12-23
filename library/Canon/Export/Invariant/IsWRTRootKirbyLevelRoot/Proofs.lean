import Canon.Export.Invariant.IsWRTRootKirbyLevelRoot.Statements
import Canon.Bridge.Proofs.Export.Invariant.LevelRootStrong

/-!
# The roots of unity of a level lie in `Z'_𝔤`: proof
-/

noncomputable section

namespace Export

/-- For a simple Cartan datum and a level `l > 0` divisible by the lacing number and at least
that number times `h^∨`, the root `exp (π i / (l D))` has a primitive `l`-th root of unity as its
power `2 D` and is a strong Kirby level.

Route: `Canon.CartanDatum.IsNormalisedSimple.isWRTRoot_kirbyLevelRoot` of the older part of the library gives
the strong Kirby colour `Ω_g` at the root (alcove reduction of coloured numbers, the slide lemma,
non-vanishing of the curl values); `WRT.Lie.isStrongKirbyLevel_of_isWRTRoot` carries it over, with
`QuantumGroup.CartanDatum.lacingNumber_toOther_eq_rootLengthRatio` and
`QuantumGroup.CartanDatum.dualCoxeterNumber_toOther` for the numerical data. The primitive root
is `Export.isPrimitiveRoot_kirbyLevelRoot_pow`. -/
theorem isStrongKirbyLevel_levelRoot_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I) (hC : C.IsSimple) (l : ℕ) (hl : 0 < l)
    (hdvd : C.rootLengthRatio ∣ l) (hle : C.rootLengthRatio * C.dualCoxeterNumber ≤ l) :
    IsPrimitiveRoot
        (Complex.exp (Real.pi * Complex.I / ((l : ℂ) * (C.index : ℂ))) ^ (2 * C.index)) l ∧
      WRT.Lie.IsStrongKirbyLevel C
        (Complex.exp (Real.pi * Complex.I / ((l : ℂ) * (C.index : ℂ)))) :=
  ⟨isPrimitiveRoot_kirbyLevelRoot_pow hC.1 hl, isStrongKirbyLevel_exp hC hdvd hle⟩

end Export

end

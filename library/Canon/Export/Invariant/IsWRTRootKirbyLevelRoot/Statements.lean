import Canon.QuantumInvariant.WRT
import Canon.RootSystem.LacingNumber

/-!
# The roots of unity of a level lie in `Z'_𝔤`
-/

noncomputable section

namespace Export

/-- For the Cartan datum of a simple Lie algebra in the standard normalisation, with lacing number
`d` and dual Coxeter number `h^∨`, and a level `ℓ > 0` divisible by `d` with `d h^∨ ≤ ℓ`, the root
`ζ = exp (π i / (ℓ D))`, `D` the determinant of the Cartan matrix, of the primitive `ℓ`-th root of
unity `ξ = ζ ^ (2 D)` is in `Z'_𝔤`: the Kirby colour at `v ^ (1 / D) = ζ` is a strong Kirby colour,
non-degenerate on the unknots with framing `±1`, so that `τ_M (ξ)` is defined.

Catalogue: qt-thm-w-export-isnormalisedsimple-iswrtroot-kirbylevelroot
Convention: the root attached to the level is the value `ζ = exp (π i / (ℓ D))` of `v ^ (1 / D)`, so that `q = v ^ 2` is `exp (2 π i / ℓ)`; the index type of the simple roots is a small type. -/
theorem isStrongKirbyLevel_levelRoot {I : Type} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I) (hC : C.IsSimple) (l : ℕ) (hl : 0 < l)
    (hdvd : C.rootLengthRatio ∣ l) (hle : C.rootLengthRatio * C.dualCoxeterNumber ≤ l) :
    IsPrimitiveRoot
        (Complex.exp (Real.pi * Complex.I / ((l : ℂ) * (C.index : ℂ))) ^ (2 * C.index)) l ∧
      WRT.Lie.IsStrongKirbyLevel C
        (Complex.exp (Real.pi * Complex.I / ((l : ℂ) * (C.index : ℂ)))) := by
  sorry

end Export

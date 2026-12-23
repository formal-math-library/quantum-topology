/-
The colour of the alcove of a level is a Kirby colour.
-/
import Canon.Export.Invariant.AlcoveColour
import Canon.RootSystem.LacingNumber

/-!
# The Kirby colour of a level
-/

open QuantumGroup

noncomputable section

namespace Export

/-- **The level-`k` alcove colour is a Kirby colour.**  Let `C` be the Cartan datum of a simple Lie
algebra, `h∨` its dual Coxeter number, `k` a natural number, and `Ω` the sum of `dim_q V_λ` times
`V_λ` over the weights of the alcove of level `k`.  At the root `q = exp (πi / (k + h∨))` of the
form with long roots of square length `2`, `Ω` is a Kirby colour: it is non-degenerate, colouring
every component by it gives an invariant under both Kirby moves' handle slides, and the coloured
invariant is unchanged by handle slides over a component of colour `Ω`, whatever the colours of
the other components.

Catalogue: qt-thm-w-export-isnormalisedsimple-iskirbycolour-alcovecolour
Convention: `C.IsSimple` gives short roots square length `2`; with `d` the ratio of square lengths and `D` the Cartan determinant, `v ^ (1 / D)` is `exp (2πi / (2 d D (k + h∨)))`, so `v = exp (πi / (d (k + h∨)))`: this is `exp (πi / (k + h∨))` when long roots have square length `2`. -/
theorem isStrongKirbyColor_alcoveColour {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) :
    WRT.Lie.IsStrongKirbyColor C
        (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber))))
        (alcoveColour C k) ∧
      IsSlideColour C
        (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber))))
        (alcoveColour C k) := sorry

end Export

end

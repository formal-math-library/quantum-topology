/-
The colour of the alcove of a level is a Kirby colour: proof.
-/
import Canon.Export.Invariant.AlcoveColourIsKirby.Statements
import Canon.Bridge.Proofs.Export.Invariant.AlcoveSlide

/-!
# The Kirby colour of a level: proof
-/

noncomputable section

open QuantumGroup

namespace Export

/-- The colour of the alcove of a level is a strong Kirby colour at the root of the level and
allows handle slides over its components, whatever colours the others carry.

Route: the coefficients are the quantum dimensions of a module with the weights of the level
(`Export.alcoveColour_eq_colour`), so the colour matches the colour of the alcove of the older
part of the library; that colour is a Kirby colour there, and `Export.isLinkColourValue_alcoveColour_slide`,
the reduction to the alcove, gives the slide with any colours on the other components. -/
theorem isStrongKirbyColor_alcoveColour_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) :
    WRT.Lie.IsStrongKirbyColor C
        (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber))))
        (alcoveColour C k) ∧
      IsSlideColour C
        (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber))))
        (alcoveColour C k) :=
  ⟨isStrongKirbyColor_alcoveColour_param hC k, isSlideColour_alcoveColour hC k⟩

end Export

end

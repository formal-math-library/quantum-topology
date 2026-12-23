/-
A link has Turaev genus zero if and only if it is alternating: proof.
-/
import Canon.Lemmas.FurtherTheorems.TuraevGenus
import Canon.FurtherTheorems.TuraevGenus.Statements

/-!
# Links of Turaev genus zero: proof

The genus of the all-`A` ribbon graph of a diagram is computed from its circles.  A link with a
diagram of Turaev genus zero has an alternating diagram, and an alternating diagram has Turaev
genus zero.
-/

open Diagram
open scoped Manifold

namespace FurtherTheorems.TuraevGenus

attribute [local instance 2000] chartedSpaceSelf in
/-- **A link has Turaev genus zero if and only if it is alternating**, proof of
`FurtherTheorems.TuraevGenus.turaevGenus_eq_zero_iff`.

Route: the published proof rests on two results.

* The all-`A` ribbon graph has the genus of the Turaev surface:
  `Diagram.PD.genus_allARibbonGraph`.
* A link has an alternating projection to its Turaev surface:
  `StandardForms.TuraevGenusZero.exists_alternating_of_turaevGenus_eq_zero`, for surfaces of genus
  zero.

For an alternating diagram the genus is computed in
`StandardForms.TuraevGenusZero.turaevGenus_eq_zero_of_isAlternating`.  Departure: the link is not
projected to the surface; Reidemeister moves lead from a diagram of genus zero to an alternating
one, and both draw the same links by
`Checks.CodeMoves.exists_isDiagramOf_iff_of_reidemeisterEquivalent`. -/
theorem turaevGenus_eq_zero_iff_proved :
    (∀ (D : PD) (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
      ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
      ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        L.turaevGenus = 0 ↔ L.IsAlternating :=
  ⟨fun D _ hχ => D.genus_allARibbonGraph hχ, fun _ L => turaevGenus_eq_zero_iff_isAlternating L⟩

end FurtherTheorems.TuraevGenus

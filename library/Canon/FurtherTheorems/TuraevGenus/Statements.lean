/-
Links of Turaev genus zero: statement.
-/
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Knot.Alternating
import Canon.Knot.TuraevGenus

/-!
# Links of Turaev genus zero: statement

* `FurtherTheorems.TuraevGenus.turaevGenus_eq_zero_iff`: a link has Turaev genus zero if and only if
  it is alternating (Dasbach, Futer, Kalfagianni, Lin and Stoltzfus).
-/

open Diagram
open scoped Manifold

namespace FurtherTheorems.TuraevGenus

/-- **A link has Turaev genus zero if and only if it is alternating.**  The all-`A` ribbon graph of
a diagram `D` has the genus of the Turaev surface of `D`, and the least of these numbers over all
diagrams of a link `L` is the Turaev genus of `L`.  A knot or link `L` has Turaev genus `0` if and
only if it has an alternating diagram.

Convention: a link of S³ is given, up to isotopy, as a smooth link L of ℝ³ = S³ minus a point; the ribbon graph of a diagram is built from any checkerboard colouring χ.

Catalogue: qt-thm-w-part-jones-ribbon-graph-turaev-genus-1 -/
theorem turaevGenus_eq_zero_iff :
    (∀ (D : PD) (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
      ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
      ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        L.turaevGenus = 0 ↔ L.IsAlternating :=
  sorry

end FurtherTheorems.TuraevGenus

/-
Fillings of a surface are connected by surgeries in the interior: statement.
-/
import Canon.Export.TQFT.BordismSurgery
import Mathlib.Logic.Relation

/-!
# The relative theorem of Lickorish and Wallace

* `Export.reflTransGen_isSurgeryRelBoundary`: two connected fillings of a non-empty closed
  oriented surface are joined by a chain of connected fillings, each obtained from the one before
  by surgery along a framed link in the interior, relative to the boundary.
-/

open scoped Manifold ContDiff

namespace Export

/-- Two connected fillings of a non-empty surface differ by surgeries relative to the boundary.

Let `S` be a non-empty closed oriented surface and let `W`, `W'` be connected oriented bordisms
from a surface `E` without points to `S`, that is connected compact oriented 3-manifolds with
boundary identified with `S`.  Then a finite chain of such fillings of `S`, all connected, leads
from `W` to `W'`, each obtained from the one before by surgery along finitely many framed solid tori
in the interior, with the identifications of the boundary with `S` kept.

Catalogue: qt-thm-w-export-bordism-refltransgen-issurgeryalong
Convention: the identification of the boundary is a collar, and the surgery keeps it near the boundary. -/
theorem reflTransGen_isSurgeryRelBoundary {E S : BordismB.ClosedOrientedManifold 2}
    [IsEmpty E.carrier] [Nonempty S.carrier] (W W' : BordismB E S)
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] :
    Relation.ReflTransGen
      (fun V V' : BordismB E S =>
        ConnectedSpace V.carrier ∧ ConnectedSpace V'.carrier ∧
        ∃ (n : ℕ) (κ : Fin n → ℝ × ℂ → V.carrier) (f : V.carrier → V'.carrier)
          (ν : Fin n → ℝ × ℂ → V'.carrier), IsSurgeryRelBoundary V V' κ f ν) W W' :=
  sorry

end Export

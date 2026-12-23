/-
Open stars of vertices.
-/
import Canon.DefectTQFT.Bord.Complex

/-!
# Open stars

* `DefectTQFT.StratifiedComplex.isOpen_star`: the open star of a vertex is open.
-/

universe u

namespace DefectTQFT.StratifiedComplex

/-- The open star of a vertex is open. -/
theorem isOpen_star {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} (v : ℕ) :
    IsOpen {x : P.Space | 0 < x.1 v} :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

end DefectTQFT.StratifiedComplex

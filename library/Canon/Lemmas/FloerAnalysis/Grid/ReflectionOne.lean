/-
The reflection of Alexander gradings with one pair of basepoints.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# The reflection of one Alexander grading

The Alexander gradings of a link are normalised by a reflection.  With one pair of basepoints it is
the negation.

## Main results

* `FloerAnalysis.Grid.alexanderReflection_id`
-/

open HeegaardFloer

namespace FloerAnalysis.Grid

/-- The reflection of one Alexander grading with one pair of basepoints is the negation. -/
theorem alexanderReflection_id (t : Fin 1 → ℚ) :
    alexanderReflection (id : Fin 1 → Fin 1) t = fun _ => -t 0 := by
  funext j
  rw [Subsingleton.elim j 0]
  have hcard : (Finset.univ.filter fun i : Fin 1 => id i = (0 : Fin 1)).card = 1 := by decide
  rw [alexanderReflection, hcard]
  simp

end FloerAnalysis.Grid

import Canon.ChordDiagram.Endpoints
import Mathlib.Data.Finset.Sort

/-!
# Subconfigurations of chords

The chords of a configuration named by a set of indices form a configuration of their own, whose
chord diagram is the diagram of these chords alone.
-/

noncomputable section

namespace ChordDiagram

variable {k m : ℕ}

/-- The configuration of the chords named by the set `J` of a configuration `e` of `m` chords,
numbered in increasing order of their names. -/
def subEndpoints (e : Fin m → Bool → Fin k × ℝ) (J : Finset (Fin m)) :
    Fin J.card → Bool → Fin k × ℝ :=
  fun l => e (J.orderEmbOfFin rfl l)

end ChordDiagram

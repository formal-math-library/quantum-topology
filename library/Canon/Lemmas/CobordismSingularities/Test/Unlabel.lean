import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.CobordismProgram.Fold.Graph

/-!
# Forgetting the labels of the open stratum

The graphs of the open stratum carry labels from a discrete space; forgetting the labels gives
graphs of framed bordisms.

## Main definitions

* `CobordismSingularities.Test.unlabel`: forgetting the label of a triple.
-/

open CategoryTheory Bundle HigherBord CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n l : ℕ} {L : Type}

/-- A triple of the regular stratum with the label forgotten. -/
def unlabel (z : StratumGraph (n + 1) 0 L l) : FrGraph n (n + 1) l :=
  (z.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit z.2.snd)

end CobordismSingularities.Test

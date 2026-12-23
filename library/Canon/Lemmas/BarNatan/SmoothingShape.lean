/-
The arcs and the numbers of loops of the smoothings of a diagram, read off its models.
-/
import Canon.Lemmas.BarNatan.ReidemeisterThreeReduction

/-!
# The shapes of smoothings

A smoothing of a tangle diagram joins the ends as its model does and has as many loops.

## Main results

* `BarNatan.TangleDiagram.IsModel.smoothing_shape`.
-/

namespace BarNatan

/-- A smoothing of a diagram has the arcs and the number of loops of its model. -/
theorem TangleDiagram.IsModel.smoothing_shape {k : ℕ} {T : TangleDiagram k}
    {V : T.State → Smoothing k} (hV : T.IsModel V) (s : T.State) :
    (T.smoothing s).pair = (V (T.overState s)).pair ∧
      Fintype.card (T.smoothing s).Loop = Fintype.card (V (T.overState s)).Loop := by
  rw [T.smoothing_eq_overState s]
  exact ⟨funext (hV _).1, (hV _).2⟩

end BarNatan

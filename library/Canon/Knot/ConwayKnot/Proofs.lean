/-
The Conway knot is not slice: proofs.
-/
import Canon.Knot.ConwayKnot.Statements
import Canon.Knot.ConwayKnot.Proofs.CompanionPolygon
import Canon.Knot.ConwayKnot.Proofs.CompanionInvariant
import Canon.Knot.ConwayKnot.Proofs.TraceCompanion

/-!
# The Conway knot is not slice: proofs

* `Knot.conwayKnot_exists_trace_companion_proved`: the companion with the same 0-trace.
* `Knot.conwayKnot_not_isSlice_proved`: the Conway knot is not slice.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The Conway knot is not smoothly slice.**

Route: as in the published proof.  Sliding and cancelling handles shows that the 0-trace is that
of a second knot `K'` (`Knot.CompanionChain.exists_trace_companion`), and `s(K') ≠ 0`
(`Knot.CompanionChain.rasmussenInvariant_finish_ne_zero`, from the value on the published diagram,
`Knot.piccirilloKnot_rasmussenInvariant_ne_zero_proved`; departure: a checked Lee cycle replaces the
Khovanov homology computed there).  By the trace embedding lemma
(`Knot.trace_embedding_lemma_proved`) sliceness would pass to `K'`, and `s` vanishes on slice knots
(`Knot.rasmussenInvariant_eq_zero_of_isSlice_proved`).  Both steps are
`Knot.not_isSlice_of_trace_companion`; the mirror image is slice only with the knot
(`Knot.isSlice_sphereMirror_iff`). -/
theorem conwayKnot_not_isSlice_proved :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C ∨ IsConwayKnot C.sphereMirror → ¬ IsSlice C :=
  (CompanionChain.statements_of_companion
    CompanionChain.rasmussenInvariant_finish_ne_zero).2

end Knot

import Canon.Knot.ConwayKnot.Statements
import Canon.Knot.ConwayKnot.Proofs.CompanionPolygon
import Canon.Knot.ConwayKnot.Proofs.CompanionInvariant

/-!
# The proof of `Knot.conwayKnot_exists_trace_companion_proved`

## Main results

* `Knot.conwayKnot_exists_trace_companion_proved`
-/

open scoped Manifold ContDiff

namespace Knot

/-- **A companion of the Conway knot with the same 0-trace.**

Route: the published proof slides and cancels handles to get `X(C) ≅ X(K')`, and reads
`s(K') ≠ 0` off the rational Khovanov homology of `K'` and the bidegrees of the differentials to
Lee homology.  The handle moves are a checked chain of polygons
(`CompanionChain.exists_trace_companion`, with the traces compared by
`Kirby.DualHandles.exists_diffeomorphic_zeroTraces_of_isMeridians`).  Departures: the end of the
chain is identified with the mirror image of the drawn diagram of `K'` by checked triangle moves
of both to drawings of one code with 55 crossings
(`CompanionChain.rasmussenInvariant_finish_ne_zero`); neither the Khovanov homology of `K'` nor the
differentials are computed, a checked Lee cycle takes their place
(`piccirilloKnot_rasmussenInvariant_ne_zero_proved`); the vanishing of `s` on `C`, its mirror image
and its reverse is certified by Lee cycles (`IsConwayKnot.rasmussenInvariant_eq_zero`) and gives
the three non-isotopies (`conwayKnot_exists_trace_companion_of`). -/
theorem conwayKnot_exists_trace_companion_proved :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      (rasmussenInvariant C = 0 ∧ rasmussenInvariant C.sphereMirror = 0 ∧
        rasmussenInvariant C.reverse = 0) ∧
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ¬ K'.IsotopicB C ∧ ¬ K'.IsotopicB C.sphereMirror ∧ ¬ K'.IsotopicB C.reverse ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsZeroTrace K' W o ∧ Kirby.IsZeroTrace C W' o' ∧ o.Diffeomorphic o' := by
  intro C hC
  obtain ⟨hs, K', h0, h1, h2, h3, W, _, _, _, o, W', _, _, _, o', h, h', ho⟩ :=
    (CompanionChain.statements_of_companion CompanionChain.rasmussenInvariant_finish_ne_zero).1 C hC
  exact ⟨hs, K', h0, h1, h2, h3, W, _, _, ‹_›, o, W', _, _, ‹_›, o', h.isZeroTrace, h'.isZeroTrace,
    ho⟩

end Knot

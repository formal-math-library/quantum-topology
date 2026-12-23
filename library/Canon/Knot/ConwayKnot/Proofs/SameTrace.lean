/-
The Conway knot and its companion have one 0-trace.
-/
import Canon.Knot.ConwayKnot.Proofs.CompanionInvariant
import Canon.Knot.ConwayKnot.Proofs.CompanionPolygon
import Canon.Lemmas.Kirby.SmoothZeroTrace.Unique

/-!
# The 0-trace of the Conway knot and of its companion

With its corner rounded smoothly the 0-trace of a knot is one manifold up to diffeomorphism, and
that of the Conway knot is also that of a knot of nonzero Rasmussen invariant.

## Main results

* `Knot.conwayKnot_exists_companion_same_trace`
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The Conway knot and its companion have the same 0-trace** `X`, the corner rounded smoothly:
the 0-traces of the Conway knot `C` and those of `K'` are exactly the oriented manifolds
diffeomorphic to `X`.
First proved or stated (we believe): Piccirillo (2020), The Conway knot is not slice. -/
theorem conwayKnot_exists_companion_same_trace :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ¬ K'.IsotopicB C ∧ ¬ K'.IsotopicB C.sphereMirror ∧ ¬ K'.IsotopicB C.reverse ∧
        ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
          (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X),
          ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
            [IsManifold (𝓡∂ 4) ∞ W] (o' : Manifold.Orientation (𝓡∂ 4) W),
            (Kirby.IsSmoothZeroTrace C W o' ↔ o.Diffeomorphic o') ∧
              (Kirby.IsSmoothZeroTrace K' W o' ↔ o.Diffeomorphic o') := by
  intro C hC
  obtain ⟨-, K', h0, h1, h2, h3, W, _, _, _, o, X, _, _, _, o', h, h', ho⟩ :=
    (CompanionChain.statements_of_companion CompanionChain.rasmussenInvariant_finish_ne_zero).1 C hC
  have h'' := h.of_diffeomorphic ho
  exact ⟨K', h0, h1, h2, h3, X, _, _, ‹_›, o', fun V _ _ _ oV =>
    ⟨⟨h'.orientedDiffeomorphic, h'.of_diffeomorphic⟩,
      ⟨h''.orientedDiffeomorphic, h''.of_diffeomorphic⟩⟩⟩

end Knot

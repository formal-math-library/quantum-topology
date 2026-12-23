/-
The statement about the companion of the Conway knot, from the diffeomorphism of the traces.
-/
import Canon.Knot.ConwayKnot.Proofs.Rasmussen
import Canon.Lemmas.Kirby.SmoothZeroTrace
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The companion of the Conway knot

A knot of nonzero Rasmussen invariant with the 0-trace of the Conway knot is isotopic neither to
it nor to its mirror image nor to its reverse, whose invariants vanish.

* `Knot.conwayKnot_exists_trace_companion_of`: the full statement, granted such a knot.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The companion of the Conway knot**, granted for each Conway knot a knot of nonzero
Rasmussen invariant with a diffeomorphic 0-trace. -/
theorem conwayKnot_exists_trace_companion_of
    (h : ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C W' o' ∧
            o.Diffeomorphic o') :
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
          Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C W' o' ∧
            o.Diffeomorphic o' := by
  intro C hC
  obtain ⟨K', hs, htr⟩ := h C hC
  obtain ⟨h0, h1, h2⟩ := hC.rasmussenInvariant_eq_zero
  exact ⟨⟨h0, h1, h2⟩, K', hs, fun e => hs (e.concordant.rasmussenInvariant_eq.trans h0),
    fun e => hs (e.concordant.rasmussenInvariant_eq.trans h1),
    fun e => hs (e.concordant.rasmussenInvariant_eq.trans h2), htr⟩

end Knot

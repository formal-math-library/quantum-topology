/-
The Conway knot is not slice, granted a companion with the same 0-trace.
-/
import Canon.Khovanov.SliceVanishing.Proofs
import Canon.Kirby.ZeroTrace.Proofs
import Canon.Knot.ConwayKnot
import Canon.Lemmas.Kirby.SmoothZeroTrace
import Canon.Lemmas.Knot.SliceRotate
import Canon.Manifold.OrientedDiffeomorphic

/-!
# A trace companion of nonzero invariant forbids sliceness

A knot that shares its 0-trace with a knot of nonzero Rasmussen invariant is not slice: the
trace embedding lemma would make the companion slice, and the invariant vanishes on slice knots.

* `Knot.not_isSlice_of_trace_companion`: this step.
* `Knot.conwayKnot_not_isSlice_of`: the Conway knot and its mirror image are not slice, granted
  a companion of the Conway knot.
-/

open scoped Manifold ContDiff

namespace Knot

/-- A knot with the 0-trace of a knot of nonzero Rasmussen invariant is not slice. -/
theorem not_isSlice_of_trace_companion
    {C K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hs : rasmussenInvariant K' ≠ 0)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
    [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}
    (h : Kirby.IsZeroTrace K' W o) (h' : Kirby.IsZeroTrace C W' o') (ho : o.Diffeomorphic o') :
    ¬ IsSlice C := fun hC =>
  hs (rasmussenInvariant_eq_zero_of_isSlice_proved K'
    ((trace_embedding_lemma_proved.2.2 K' C W o W' o' h h' ⟨ho.choose⟩).2 hC))

/-- **The Conway knot and its mirror image are not slice**, granted that every Conway knot has a
companion with the same 0-trace and nonzero Rasmussen invariant. -/
theorem conwayKnot_not_isSlice_of
    (hR1 : ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C W' o' ∧
            o.Diffeomorphic o') :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C ∨ IsConwayKnot C.sphereMirror → ¬ IsSlice C := by
  have key : ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C → ¬ IsSlice C := fun C hC => by
    obtain ⟨K', hs, W, _, _, _, o, W', _, _, _, o', h, h', ho⟩ := hR1 C hC
    exact not_isSlice_of_trace_companion hs h.isZeroTrace h'.isZeroTrace ho
  rintro C (hC | hC)
  · exact key C hC
  · exact fun hS => key _ hC (isSlice_sphereMirror_iff.2 hS)

end Knot

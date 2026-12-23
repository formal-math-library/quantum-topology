/-
Existence of compact Hausdorff 2-handlebodies of framed links, with their handle maps.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Kirby.Dotted.Witnesses.ClosedBall
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# 2-handlebodies of framed links exist

Every framed link of the 3-sphere, of any number of components, has a tube with its framings and
a compact Hausdorff smooth manifold that is the trace of that tube.

## Main results

* `Kirby.exists_compact_twoHandlebodyData_of_tube`: the trace of a given tube, with handle maps.
* `Kirby.exists_compact_twoHandlebodyData`: the manifold with the tube and the handle maps.
* `Kirby.exists_compact_isTwoHandlebody`: the manifold as a 2-handlebody of the framed link.
-/

noncomputable section

namespace Kirby

open scoped Manifold ContDiff
open Metric Set

/-- **Every tube of a link has a compact Hausdorff trace**, with maps of the 0-handle and of the
2-handles. -/
theorem exists_compact_twoHandlebodyData_of_tube {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube K) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
      haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
      ∃ φ, IsTwoHandlebodyData o T φ g η := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨Manifold.ClosedBall 4, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Manifold.ClosedBall.orientation 4, Manifold.ClosedBall.ofEuclidean,
      fun i => i.elim0, Trace.emptyHomeomorph (attachingMap T),
      fun p => ?_, fun i => i.elim0,
      fun p hp => Manifold.ClosedBall.isLocalDiffeomorphWithinAt_ofEuclidean
        (mem_closedBall_zero_iff.1 hp.1),
      fun i => i.elim0,
      fun p hp => Manifold.ClosedBall.preservesAt_ofEuclidean (mem_ball_zero_iff.1 hp)⟩
    exact (Manifold.ClosedBall.ext (y := p) (Manifold.ClosedBall.val_ofEuclidean
      (mem_closedBall_zero_iff.1 p.2))).trans
        (Trace.emptyHomeomorph_ball (attachingMap T) p).symm
  have : NeZero n := ⟨hn⟩
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  have := t2Space_roundedGluing T
  have : CompactSpace (Trace (attachingMap T)) := ⟨by
    rw [← (Trace.surjective_mk (attachingMap T)).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  have : CompactSpace (roundedGluing T).Space := (roundedTraceHomeomorph T).compactSpace
  refine ⟨(roundedGluing T).Space, inferInstance, inferInstance, inferInstance, inferInstance,
    isManifold_roundedGluing T, o, roundedBall T, roundedHandle T,
    roundedTraceHomeomorph T, fun p => rfl, fun i q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1 hp.2, fun i q hq => ?_, ho⟩
  exact isLocalDiffeomorphWithinAt_roundedHandle T i hq.1 fun h => hq.2
    ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩

/-- **Every framed link has a compact Hausdorff 2-handlebody**, with a tube of its framings and
maps of the 0-handle and of the 2-handles. -/
theorem exists_compact_twoHandlebodyData {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W) (T : Knot.Tube L.toLink)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
      haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        ∃ φ, IsTwoHandlebodyData o T φ g η := by
  obtain ⟨T, -, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨W, _, _, _, _, _, o, g, η, hφ⟩ := exists_compact_twoHandlebodyData_of_tube T
  exact ⟨W, _, inferInstance, inferInstance, _, inferInstance, o, T, g, η, hlk, hφ⟩

/-- Every framed link has a compact Hausdorff smooth 2-handlebody. -/
theorem exists_compact_isTwoHandlebody {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W),
      haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
      IsTwoHandlebody L W o := by
  obtain ⟨W, _, _, _, _, _, o, T, g, η, hlk, φ, hφ⟩ := exists_compact_twoHandlebodyData L
  exact ⟨W, _, inferInstance, inferInstance, _, inferInstance, o, inferInstance, T, hlk, φ, g, η,
    hφ⟩

end Kirby

end

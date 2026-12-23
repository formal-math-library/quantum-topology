/-
The two statements from the invariant of the knots rounding the last companion polygon.
-/
import Canon.Knot.ConwayKnot.Proofs.Companion
import Canon.Knot.ConwayKnot.Proofs.NotSlice
import Canon.Knot.ConwayKnot.Proofs.Related

/-!
# The last companion polygon

* `Knot.CompanionChain.embedded_companion`: the last companion polygon is embedded.
* `Knot.CompanionChain.statements_of_companion`: both statements about the Conway knot, granted
  that the knots rounding it have nonzero Rasmussen invariant.
-/

open scoped Manifold ContDiff
open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- **The last companion polygon is embedded.** -/
theorem embedded_companion : (realLink (stateLists 1 [finish.getD 1 []])).Embedded := by
  have hS := relatedStates_finish.embedded_right
  have h : ∀ k : Fin 1, realLink (stateLists 1 [finish.getD 1 []]) k =
      realLink (stateLists (3 + 1) finish) 1 := fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  exact ⟨fun k => h k ▸ hS.three_le 1, fun k => h k ▸ hS.nodup 1,
    fun k l hkl => absurd (Subsingleton.elim k l) hkl, fun e ⟨k, he⟩ e' ⟨l, he'⟩ =>
      hS.inter e ⟨1, h k ▸ he⟩ e' ⟨1, h l ▸ he'⟩⟩

/-- **The two statements from the last companion**: if the knots rounding the last companion
polygon have nonzero invariant, every Conway knot has a companion with the same trace, and neither
it nor its mirror image is slice. -/
theorem statements_of_companion
    (hK : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsRoundedBy (realLink (stateLists 1 [finish.getD 1 []])) K →
        rasmussenInvariant K.toSphere ≠ 0) :
    (∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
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
            o.Diffeomorphic o') ∧
    (∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C ∨ IsConwayKnot C.sphereMirror → ¬ IsSlice C) :=
  ⟨conwayKnot_exists_trace_companion_of (exists_trace_companion hK),
    conwayKnot_not_isSlice_of (exists_trace_companion hK)⟩

end Knot.CompanionChain

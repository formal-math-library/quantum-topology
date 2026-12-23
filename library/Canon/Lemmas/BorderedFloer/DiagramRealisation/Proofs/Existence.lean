/-
The bordered manifold of a diagram exists.
-/
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.MiddleAngles
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.Node

/-!
# The bordered manifold of a diagram

Every bordered diagram represents a bordered manifold.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.exists_borderedManifold_represents`.
-/

open scoped Manifold ContDiff
open FurtherProofs FurtherProofs.BorderedInvariance

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **Every diagram represents a bordered manifold.** -/
theorem exists_borderedManifold_represents (H : AnalyticBorderedDiagram Z) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Y) (_ : IsManifold (𝓡∂ 3) ∞ Y)
      (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y), H.Represents o φ := by
  obtain ⟨T⟩ := nonempty_endTurn H PointedMatchedCircle.strictMono_midAngle.neg neg_midAngle_mem
  obtain ⟨_, _, W, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := exists_node
    (T.diagram PointedMatchedCircle.strictMono_midAngle.neg) fun _ => rfl
  exact ⟨W.carrier, inferInstance, inferInstance, inferInstance, inferInstance, W.orientation, _,
    (T.represents_iff _).1 h⟩

end BorderedFloer.AnalyticBorderedDiagram

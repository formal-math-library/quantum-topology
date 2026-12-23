/-
The ends at the two infinite vertices of a rectangle in its own strip.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets

/-!
# A disc at an infinite end of a rectangle

In the strip of a rectangle the vertices `i` and `-i` are the two infinite ends.  A configuration
with a disc at one of them is read with it above: at `i` as it is, at `-i` after half turning
both maps.  Unlike the reading with a vertex on top this keeps the height, so it serves where the
turned height would bring the two punctures too close (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.frameTurn`: the identity at `i` and the half turn at `-i`.
* `FloerAnalysis.frameEndSet`: the neighbourhoods of the configuration.

## Main results

* `FloerAnalysis.frameEndSet_false`: at `i` they are those with the vertex `i` on top.
-/

open Set Filter Topology Complex

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

/-- The map read with the end `i` (`j = false`) or `-i` (`j = true`) above. -/
def frameTurn {X : Type*} [TopologicalSpace X] (j : Bool)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : C(Metric.closedBall (0 : ℂ) 1, X) :=
  bif j then Duality.halfTurn u else u

/-- Turning in the frame is an involution. -/
theorem frameTurn_frameTurn {X : Type*} [TopologicalSpace X] (j : Bool)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : frameTurn j (frameTurn j u) = u := by
  cases j <;> simp [frameTurn, Duality.halfTurn_halfTurn]

/-- Turning in the frame is continuous. -/
theorem continuous_frameTurn {X : Type*} [TopologicalSpace X] (j : Bool) :
    Continuous (frameTurn (X := X) j) := by
  cases j
  · exact continuous_id
  · exact ContinuousMap.continuous_precomp _

variable {A X : Type*} [MetricSpace X] (ev : A → C(Metric.closedBall (0 : ℂ) 1, X)) (ℓ : A → ℝ)

/-- The members near the rectangle `U` of height `h₀` with the disc `D` at the infinite end `j`,
both turned in the frame. -/
def frameEndSet (j : Bool) (h₀ : ℝ) (U D : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℝ) : Set A :=
  {a | |ℓ a - h₀| < ε ∧ IsNearVertex (fun s t => frameTurn j U (stripPointIn s t))
    (fun s t => frameTurn j D (stripPointIn s t)) ε
    fun s t => frameTurn j (ev a) (stripPointIn s t)}

/-- At `i` they are the neighbourhoods with the last vertex on top. -/
theorem frameEndSet_false (h₀ : ℝ) (U D : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℝ) :
    frameEndSet ev ℓ false h₀ U D ε = vertexEndSet ev ℓ 3 h₀ U D ε :=
  rfl

end FloerAnalysis

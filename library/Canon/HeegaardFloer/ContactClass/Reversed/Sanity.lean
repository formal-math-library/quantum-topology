/-
Tests of the based manifold with the opposite orientation.
-/
import Canon.FloerAnalysis.Naturality.Based.Sanity
import Canon.HeegaardFloer.ContactClass.Reversed

/-!
# Tests of `(-Y, w)`

* The based manifold `(-Y, w)` has the points of `Y`, the chosen one `w` and the opposite
  orientation; turning it twice gives back `(Y, w)`.
* The identity of `Y` is no based diffeomorphism of `(Y, w)` onto `(-Y, w)`, and on the three-sphere
  the two orientations differ at every point.
-/

namespace HeegaardFloer

namespace ReversedBasedSanity

open scoped Manifold ContDiff
open FloerAnalysis

/-- The based manifold `(-Y, w)` has the orientation opposite at every point, which is not that of
`Y`, the same chosen point, and reversing twice gives back `(Y, w)`. -/
theorem reversedBased_spec {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (w q : Y) :
    (reversedBased o w).basepoint = w ∧
      (reversedBased o w).orientation.toFun q ≠ o.toFun q ∧
      reversedBased (-o) w = (⟨Y, o, w⟩ : BasedThreeManifold) := by
  refine ⟨rfl, ?_, ?_⟩
  · show -(o.toFun q) ≠ o.toFun q
    exact (Module.Ray.ne_neg_self _).symm
  · rw [reversedBased, Manifold.Orientation.neg_neg]

/-- The identity of `Y` is no based diffeomorphism of `(Y, w)` onto `(-Y, w)`. -/
theorem not_exists_id_reversedBased (X : BasedThreeManifold) :
    ¬ ∃ d : BasedDiffeomorphism X (reversedBased X.orientation X.basepoint), ∀ x, d x = x :=
  BasedDiffeomorphism.not_exists_id_reversed X

/-- The opposite of the three-sphere at the pole `w` has the orientation opposite to that of the
sphere as the boundary of the ball, and the pole `w`. -/
theorem reversedBased_sphere3 (w q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let Z := BasedThreeManifold.sphere3 w
    let R := reversedBased Z.orientation Z.basepoint
    R.orientation.toFun q = -(Manifold.sphereOrientation 3).toFun q ∧ R.basepoint = w :=
  ⟨rfl, rfl⟩

end ReversedBasedSanity

end HeegaardFloer

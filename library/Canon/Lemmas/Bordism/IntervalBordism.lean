/-
The negative point, and the interval as a bordism from the positive point to itself.
-/
import Canon.Bordism.PositivePoint
import Canon.Lemmas.Bordism.Interval

/-!
# The negative point and the interval

The two oriented points are the simplest closed oriented manifolds, and the interval `[0, 1]`
is the simplest bordism with nonempty ends, a bordism from the positive point `BordismB.point`
to itself.  The negative point and the interval are defined here, in a lemma file, so that tests
and counter-proofs for notions over bordisms can name them.

## Main definitions

* `BordismB.negPoint`: the negative point, a closed oriented manifold of dimension zero.
* `BordismB.interval`: the segment `[0, 1]` with its standard orientation, as a bordism from the
  positive point to the positive point.  Its collars are `(t, *) ↦ t / (1 + 2 t)` at the end
  point `0` and `(t, *) ↦ 1 - t / (1 + 2 t)` at the end point `1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The negative point: the one-point manifold `ℝ⁰` of dimension zero with the opposite of its
standard orientation, the negative sign. -/
def negPoint : ClosedOrientedManifold 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  orientation := -Manifold.Orientation.euclidean 0

/-- The interval: the segment `[0, 1]` with its standard orientation, as a bordism from the
positive point to the positive point.  The incoming end is the end point `0`, with collar
`(t, *) ↦ t / (1 + 2 t)`, and the outgoing end is the end point `1`, with collar
`(t, *) ↦ 1 - t / (1 + 2 t)`. -/
def interval : BordismB point point :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1
    orientation := Manifold.Orientation.icc 0 1
    inCollar := fun p => (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1
    outCollar := fun p => (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1
    isLocalDiffeomorph_inCollar := isLocalDiffeomorph_intervalInCollar
    injective_inCollar := injective_intervalInCollar
    preserves_inCollar := preserves_intervalInCollar
    isLocalDiffeomorph_outCollar := isLocalDiffeomorph_intervalOutCollar
    injective_outCollar := injective_intervalOutCollar
    reverses_outCollar := reverses_intervalOutCollar
    disjoint_range := disjoint_range_intervalCollars
    boundary_eq := boundary_interval }

end BordismB

/-
Bridge number of a knot in Euclidean 3-space, in its Morse form.
-/
import Canon.Knot.Morse
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LocalExtr

/-!
# Bridge number

The bridge number of a knot in `ℝ³` is the least number of maxima of the height (the third
coordinate) on a Morse knot of the same isotopy class.

## Main definitions

* `Knot.heightMaxima K`: the points of the knot `K` at which the height has a local maximum along
  the knot.
* `Knot.bridgeNumber K`: the bridge number of `K`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The maxima of the height on a parametrized knot in `ℝ³`: the points of the knot at whose
parameter the height along the knot has a local maximum. -/
def heightMaxima (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ t, K 0 t = p ∧ IsLocalMax (K.height 0) t}

/-- The bridge number of a knot `K` in `ℝ³`: the least number of maxima of the height on a Morse
knot isotopic to `K`.

See more: scharlemann-thin-position p.5
See more: schultens-additivity-bridge p.1
Convention: knots are parametrized knots in `ℝ³` (not `S³`) up to isotopy; the height is the third coordinate; maxima are points of the knot where the height along it has a local maximum; critical values may coincide, and asking that they differ gives the same minimum; the empty infimum `0` never occurs. -/
noncomputable def bridgeNumber
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : ℕ :=
  sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = n}

end Knot

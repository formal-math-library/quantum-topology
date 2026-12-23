/-
The torsion order and the bridge index: statement.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.Sphere
import Canon.KnotFloer.TorsionOrder

/-!
# The torsion order is less than the bridge index

* `KnotFloer.torsionOrder_le_bridgeNumber_sub_one`: `Ord_v(K) ≤ br(K) - 1`.
-/

open scoped Manifold

namespace KnotFloer

/-- **The torsion order is at most the bridge index minus one.**  Every knot `K` of the 3-sphere
is isotopic to a knot `K'` of `ℝ³`, seen in the sphere, and for every such `K'` the torsion order
of the minus knot Floer homology of `K` is at most one less than the bridge number of `K'`, the
least number of maxima of the height on a Morse knot of `ℝ³` isotopic to it; in particular it is
finite.

Catalogue: qt-thm-w-knot-floer-torsion-order-is-at-most-bridge-index
Convention: minus knot Floer homology is minus grid homology modulo two, as in `KnotFloer.torsionOrder`; the bridge index of `K` is the bridge number of a knot of `ℝ³` isotopic to it, and the claim is made for each of them.
First proved or stated (we believe): Juhász, Miller, Zemke (2019), Knot cobordisms, bridge index, and torsion in Floer homology. -/
theorem torsionOrder_le_bridgeNumber_sub_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K'.toSphere.IsotopicB K) ∧
      ∀ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K'.toSphere.IsotopicB K →
        torsionOrder K ≤ ((Knot.bridgeNumber K' - 1 : ℕ) : ℕ∞) :=
  sorry

end KnotFloer

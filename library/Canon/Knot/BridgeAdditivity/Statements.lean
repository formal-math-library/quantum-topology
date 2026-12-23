/-
Additivity of the bridge number of knots under connected sum: statement.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.ConnectedSum

/-!
# The bridge number of a connected sum

Schubert's theorem on bridge numbers: the bridge number minus one is additive under the connected
sum of knots.
-/

open scoped Manifold

namespace Knot

/-- **Schubert's theorem on the bridge number**.  If the knot `K` in `ℝ³` is a connected sum of
the knots `K₁` and `K₂`, then the bridge number of `K` is one less than the sum of the bridge
numbers of `K₁` and `K₂`: `b(K) + 1 = b(K₁) + b(K₂)`.

Catalogue: qt-thm-additivity-of-bridge-number-under-connected-sum
First proved or stated (we believe): Schubert (1954), Über eine numerische Knoteninvariante. -/
theorem bridgeNumber_add_one_of_isConnectedSum
    (K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsConnectedSum K₁ K₂ K) :
    bridgeNumber K + 1 = bridgeNumber K₁ + bridgeNumber K₂ :=
  sorry

end Knot

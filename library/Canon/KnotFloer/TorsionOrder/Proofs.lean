/-
The torsion order is at most the bridge index minus one.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.RibbonBound
import Canon.KnotFloer.TorsionOrder.Proofs.BridgeEnds
import Canon.KnotFloer.TorsionOrder.Statements

/-!
# The torsion order and the bridge index

* `KnotFloer.torsionOrder_le_bridgeNumber_sub_one_proved`: proof of
  `KnotFloer.torsionOrder_le_bridgeNumber_sub_one`.
-/

open scoped Manifold

attribute [local instance 2000] chartedSpaceSelf

namespace KnotFloer

/-- Proof of `KnotFloer.torsionOrder_le_bridgeNumber_sub_one`.

Route: as in the source, a knot with bridge number `b` has a ribbon concordance with `b - 1`
saddles from the unknot to its sum with its mirror image.  The band picture of the source is
replaced by the spun annulus of a Morse knot put in top-standard position
(`Knot.exists_planeMovie_of_heightMaxima`).  The source bounds the torsion order of the sum by its
corollary on the number of bands that give an unlink.  Here the maps on collapsed grid homology
along the movie (`exists_maps_of_ribbonMovie`) bound the torsion distance of its ends by `b - 1`,
and so the torsion order of the sum (`max_torsionOrder_le_torsionDistance`), as that of the unknot
is zero (`torsionOrder_unknot_eq_zero`).  In place of the Künneth formula, which the source cites
to pass from the sum to the knot, the homology of a grid diagram of a knot embeds into that of a
block sum presenting the connected sum (`torsionOrder_le_of_isConnectedSum`). -/
theorem torsionOrder_le_bridgeNumber_sub_one_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K'.toSphere.IsotopicB K) ∧
      ∀ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K'.toSphere.IsotopicB K →
        torsionOrder K ≤ ((Knot.bridgeNumber K' - 1 : ℕ) : ℕ∞) :=
  torsionOrder_le_bridgeNumber_sub_one_of_forall
    (fun M _ _ _ _ _ _ _ _ _ _ h0 h1 hD₀ hD₁ heuler hdeath hG hG' =>
      exists_maps_of_ribbonMovie M hdeath heuler h0 h1 hD₀ hD₁ hG hG') K

end KnotFloer

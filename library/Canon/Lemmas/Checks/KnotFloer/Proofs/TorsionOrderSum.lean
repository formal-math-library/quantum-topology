/-
The torsion order of a connected sum.
-/
import Canon.KnotFloer.TorsionOrder.Proofs.SummandBound
import Canon.Lemmas.Checks.KnotFloer.BlockSumTorsionOrder
import Canon.Lemmas.Checks.KnotFloer.TorsionOrderMirror
import Canon.Lemmas.Knot.ConnectedSum

/-!
# The torsion order of a connected sum

## Main results

* `Checks.torsionOrder_isConnectedSum`: the torsion order of a connected sum of two knots is the
  larger one of their torsion orders.
* `Checks.torsionOrder_isConnectedSum_mirror`: the torsion order of the connected sum of a knot and
  its mirror image is that of the knot.
-/

open scoped Manifold

namespace Checks

/-- **The torsion order of a connected sum is the larger one of the two torsion orders.** -/
theorem torsionOrder_isConnectedSum {K J S : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsConnectedSum K J S) :
    KnotFloer.torsionOrder S.toSphere =
      max (KnotFloer.torsionOrder K.toSphere) (KnotFloer.torsionOrder J.toSphere) := by
  refine le_antisymm ?_ (max_le (KnotFloer.torsionOrder_le_of_isConnectedSum h)
    (KnotFloer.torsionOrder_le_of_isConnectedSum h.comm))
  obtain ⟨n, G, c, hG⟩ := KnotFloer.exists_presentsAt K.toSphere
  obtain ⟨o, G₁, c₁, hG₁b, hG₁⟩ := hG.exists_isBlockLeft
  obtain ⟨n', G', c', hG'⟩ := KnotFloer.exists_presentsAt J.toSphere
  obtain ⟨G₂, c₂, hG₂b, hG₂⟩ := hG'.exists_isBlockRight
  obtain ⟨S', cS, hS', hGS⟩ :=
    Grid.Diagram.PresentsAt.exists_isConnectedSum_blockSum hG₁b hG₂b hG₁ hG₂
  exact torsionOrder_blockSum_le hG₁b hG₂b hG₁ hG₂
    (hGS.of_isotopic (Knot.Link.isotopic_toSphere_iff.2 (hS'.isotopic h)))

/-- **The connected sum of a knot and its mirror image** has the torsion order of the knot. -/
theorem torsionOrder_isConnectedSum_mirror
    {K S : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : Knot.IsConnectedSum K K.mirror S) :
    KnotFloer.torsionOrder S.toSphere = KnotFloer.torsionOrder K.toSphere := by
  rw [torsionOrder_isConnectedSum h, LinkPoly.MortonCromwell.toSphere_mirror,
    torsionOrder_sphereMirror, max_self]

end Checks

/-
The torsion order of a summand from the block sum of two grid diagrams.
-/
import Canon.Lemmas.Grid.Torsion.BlockNormalForm
import Canon.Lemmas.Grid.Torsion.BlockSumKnot
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.KnotFloer.BlockSumTorsion

/-!
# The torsion order of a summand

Every knot has presentations in the two normal forms of the block sum, the block sum presents a
connected sum, and the homology of the left diagram embeds into that of the block sum.  So the
torsion order of a summand is at most that of the sum.

## Main results

* `KnotFloer.torsionOrder_le_of_isConnectedSum`: the bound.
-/

open scoped Manifold

namespace KnotFloer

/-- **The torsion order of a summand is at most that of a connected sum.** -/
theorem torsionOrder_le_of_isConnectedSum
    {K J S : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : Knot.IsConnectedSum K J S) :
    torsionOrder K.toSphere ≤ torsionOrder S.toSphere := by
  obtain ⟨n, G, c, hG⟩ := exists_presentsAt K.toSphere
  obtain ⟨o, G₁, c₁, hG₁b, hG₁⟩ := hG.exists_isBlockLeft
  obtain ⟨n', G', c', hG'⟩ := exists_presentsAt J.toSphere
  obtain ⟨G₂, c₂, hG₂b, hG₂⟩ := hG'.exists_isBlockRight
  obtain ⟨S', cS, hS', hGS⟩ :=
    Grid.Diagram.PresentsAt.exists_isConnectedSum_blockSum hG₁b hG₂b hG₁ hG₂
  have hS : S'.toSphere.IsotopicB S.toSphere :=
    Knot.Link.isotopic_toSphere_iff.2 (hS'.isotopic h)
  exact (torsionOrder_le_of_presentsAt_blockSum hG₁b hG₂b hG₁ hG₂ hGS).trans_eq
    (by rw [torsionOrder_eq_of_presentsAt hGS, torsionOrder_eq_of_presentsAt (hGS.of_isotopic hS)])

end KnotFloer

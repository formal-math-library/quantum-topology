/-
The hat homology of nice diagrams is the hat Heegaard Floer homology of holomorphic disks.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.TotalHat
import Canon.Lemmas.HeegaardFloer.Proofs.HolomorphicHat

/-!
# The two definitions of hat Heegaard Floer homology

`HeegaardFloer.IsHatHomology` counts bigons and squares in a nice Heegaard diagram, and
`HeegaardFloer.IsTotalHatHomology` counts holomorphic disks in the symmetric product of the
Heegaard surface of any admissible diagram.  For closed connected oriented smooth three-manifolds
the two relations are the same.

## Main result

* `HeegaardFloer.isHatHomology_iff_isTotalHatHomology`
-/

open FloerAnalysis FurtherTheorems.HatHomology
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

/-- **The two definitions agree**: a vector space over the field with two elements is the homology
of the bigons and squares of a nice diagram of a closed connected oriented three-manifold if and
only if it is the hat Heegaard Floer homology of the manifold that counts holomorphic disks. -/
theorem isHatHomology_iff_isTotalHatHomology {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (V : ModuleCat.{0} (ZMod 2)) :
    IsHatHomology M V ↔ IsTotalHatHomology o V := by
  obtain ⟨W, hW, ⟨D, hD, U, hU, hj, G, hG, hd, h⟩, huniq⟩ :=
    FlavourLevels.exists_isTotalHatHomology BDC.moveInputs o
  constructor
  · intro hV
    obtain ⟨e⟩ := nonempty_linearEquiv hV hW
    exact ⟨D, hD, U, hU, hj, G, hG, hd, fun J hJ => (h J hJ).map (·.trans e.symm)⟩
  · intro hV
    obtain ⟨e⟩ := huniq V hV
    refine ((isHatHomology_tfae o (Homeomorph.refl M)).out 0 1).2 fun D hk hDo hA A => ?_
    obtain ⟨G, hG, hd, h⟩ := hW _ D rfl hk hDo hA A
    exact ⟨G, hG, hd, fun J hJ => (h J hJ).map fun f => e.trans f.symm⟩

end HeegaardFloer

end

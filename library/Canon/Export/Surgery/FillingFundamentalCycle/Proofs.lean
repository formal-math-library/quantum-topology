import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Export.Surgery.FillingFundamentalCycle.Statements

/-!
# Fundamental cycles of fillings: proof
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- A filling of a three-manifold has a fundamental cycle.

Route: for the existence of the relative fundamental class, which the cited books prove by gluing
local generators, `Manifold.exists_isFundamentalCycle_halfSpace` on the four-manifold, which
needs only compactness, the Hausdorff property and the orientation; the boundary identification
is not used. -/
theorem exists_isFundamentalCycle_filling_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M)
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (oW : Manifold.Orientation (𝓡∂ 4) W) (j : M → W) (hW : oM.IsBoundary j oW) :
    ∃ c : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of W)).X 4,
      Manifold.IsFundamentalCycle oW c := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W
  exact Manifold.exists_isFundamentalCycle_halfSpace oW

end Export

/-
A planar minimal split has no cyclic filling along its circles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.PositiveGenus
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.SwapData
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.BasePoint
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.TubeTree
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Genus0.Capped
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Genus0.TwoStrands
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Neighbours

/-!
# Planar splits

If the filling along the circles of a planar split with fewest circles, at least two strands and
in the setting of the two sides, had cyclic groups, the circles would normally generate the group
of one piece, and no piece has that, by the tube trees of its side in either order of the pieces.

## Main results

* `CyclicSurgery.Split.IsSideSetting.false_of_planar_capped`: no capped side.
* `CyclicSurgery.Split.IsSideSetting.false_of_planar`: no cyclic filling along the circles.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
  (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)

include hM hvol in
/-- **No capped side.** -/
theorem IsSideSetting.false_of_planar_capped {a b : ℤ} {S : Split M}
    (hS : IsSideSetting (T.torus 0) a b S) [PathConnectedSpace S.surface]
    (hplanar : Surface.IsOfType S.surface 0 (2 * S.num) 0) (hnum : 2 ≤ S.num) (x₀ : S.surface)
    (hx₀ : ∀ q, S.collar q = (x₀ : M) → 2 ≤ q.2)
    (htop : S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) univ = ⊤) :
    False := by
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  obtain ⟨Ψ, hP, hΨ⟩ := hS.coordinates
  obtain ⟨hper, hmal⟩ := S.periodHom_malnormal x₀ hM T C hvol Ψ hP
  obtain ⟨g, hg, hb⟩ := S.exists_isOfType_surface hor hS.range_torus hS.isPathConnected_surface
    hS.flat
  have hinj := hS.isPi1Injective x₀
  refine S.false_of_planar_capped hor hS.range_torus x₀ hS.isPathConnected_pieceOne
    hS.isPathConnected_pieceTwo hS.flat hM T C hvol hP hΨ hS.parallel_pieceOne hinj
    (fun k hk => S.sideStrand_notMem_range_of_isOfType x₀ hg hb (Or.inr hnum) hinj hk)
    (hmal _ fun h => ?_) (fun h => ?_) hplanar hnum htop
    (fun L hL i hi hiL hF hn => ?_)
  · simpa using congrArg (fun v => (Multiplicative.toAdd v).1) h
  · simpa using congrArg (fun v => (Multiplicative.toAdd v).1) (hper (h.trans (map_one _).symm))
  · obtain ⟨V, act, Tr, W, u, v, hT, hWc, hGW, huv, hu, hv, hone, hW, hloc, hmov, -, hstep, hfix⟩ :=
      S.exists_tubeTree_of_far hor hS.range_torus x₀ hS.isPathConnected_pieceOne hS.flat hx₀ hL hi
        hiL hF hn
    exact ⟨hstep, V, act, Tr, W, u, v, hT, hWc, hGW, huv, hu, hv, hone, hW, hloc, hmov, hfix⟩

include hM hvol in
/-- **No cyclic filling along the circles** of a planar minimal split with two strands or more. -/
theorem IsSideSetting.false_of_planar {a b : ℤ} {S : Split M}
    (hS : IsSideSetting (T.torus 0) a b S)
    (hplanar : Surface.IsOfType S.surface 0 (2 * S.num) 0) (hnum : 2 ≤ S.num)
    {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u, 1)) W)
    (hcyc : ∀ w : W, IsCyclic (FundamentalGroup W w)) : False := by
  have : PathConnectedSpace S.surface :=
    isPathConnected_iff_pathConnectedSpace.1 hS.isPathConnected_surface
  obtain ⟨x₀, hx₀⟩ := S.exists_two_le_collar
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  rcases S.exists_capped_eq_top hor hS.range_torus hS.flat x₀ hplanar
    hS.isPathConnected_pieceOne hS.isPathConnected_pieceTwo hW hcyc with h | h
  · exact hS.false_of_planar_capped hM T C hvol hplanar hnum x₀ hx₀ h
  · exact hS.swap.false_of_planar_capped hM T C hvol (by rw [S.swap_surface]; exact hplanar)
      hnum (S.swapIncl x₀) (fun q hq => (hx₀ _ hq :)) ((S.swap_circleKernel _).trans h)

end CyclicSurgery.Split

end

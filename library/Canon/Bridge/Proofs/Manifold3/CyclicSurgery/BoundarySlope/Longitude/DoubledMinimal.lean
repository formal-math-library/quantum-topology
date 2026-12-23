/-
What compressing leaves in a piece of a doubled split is boundary parallel.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSetting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.FewCircles

/-!
# Compressed surfaces of a doubled split

The class takes the value `±k` on a curve meeting the slope once, for the `2 k` circles of the
doubled split.  So what compressing leaves with fewer circles separates, and it is boundary
parallel when the separating surfaces with fewer than `2 k` circles are.  This is the minimality
that the pairing of the circles of a tubed surface asks for.

## Main results

* `CyclicSurgery.Split.IsDoubled.isBoundaryParallel_of_compressed`
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold3 (slopeDistance)

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Minimality of the doubled split.**  If the separating surfaces of the slope with fewer
circles than the doubled split are boundary parallel, so is what compressing leaves with fewer. -/
theorem Split.IsDoubled.isBoundaryParallel_of_compressed (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (B : Manifold3.BoundaryTori M 1) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hrank : ∀ x y : FundamentalGroup M (B.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      x ^ m * y ^ n ∈ commutator (FundamentalGroup M (B.torus 0 (1, 1))))
    {φ : FundamentalGroup M (B.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
    {E : Canon.TwoSidedCut M} {f : C(M, Circle)} {R : C(M, M)}
    {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}
    (h : P.IsDoubled ⟨B.torus 0, (B.isEmbedding 0).continuous⟩ r φ E f R Ψ)
    (hsmall : HasNoSmallSeparating (B.torus 0) r P.num)
    {Y : Set M} :
    ∀ G : Set M, Canon.IsSmoothTwoSidedSurface G → IsConnected G →
      (G ∩ range (B.torus 0)).Nonempty → HasSlope (B.torus 0) r.1 r.2 G →
      Manifold3.IsPi1Injective G → IsCompressedWithin (B.torus 0) r.1 r.2 G Y (2 * P.num) →
      Nat.card (ConnectedComponents (B.torus 0 ⁻¹' G)) < 2 * P.num →
      Manifold3.IsBoundaryParallel G := by
  intro G hG hGc hne hs hi hin hlt
  refine hsmall G hG hGc hne hs hi ?_ hlt
  obtain ⟨q, hqG, hqT⟩ := hne
  obtain ⟨T, hT, -, hslope, hcol, hcard, p, -, rfl⟩ := hin.2
  rw [connectedComponentIn_eq hqG]
  obtain ⟨u, v, huv⟩ := hr
  have ht : slopeDistance r (-v, u) = 1 := by
    rw [slopeDistance, show r.1 * u - r.2 * -v = 1 by linarith]
    rfl
  have hbd : range (B.torus 0) = TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← B.iUnion_range]
    exact (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]).symm
  refine not_isPreconnected_compl_component_of_card_lt hM B hbd hrank ⟨u, v, huv⟩ ht hφ hT hslope
    hcol ?_ ⟨connectedComponentIn_subset _ _ hqG, hqT⟩
  rw [h.natAbs_slopeClass (-v, u), ht, one_mul]
  exact hcard

end CyclicSurgery

end

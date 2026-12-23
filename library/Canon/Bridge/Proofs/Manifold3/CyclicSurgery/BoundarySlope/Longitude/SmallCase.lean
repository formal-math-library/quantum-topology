/-
The case of a separating surface with fewer circles than twice the value of the class.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Export
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSetting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.FewCircles

/-!
# The case of a small separating surface

With first Betti number one and a class taking `±n` on the curves meeting the slope once, let a
separating injective surface of the slope with fewer than `2 n` circles not be boundary parallel.
What a compression leaves in a piece of a split with no more circles separates, so the bound for
separating slopes holds.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_not_hasNoSmallSeparating`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

open _root_.CyclicSurgery (HasSlope HasNoSmallSeparating)

/-- **The case of a small separating surface.**  The distance is at most one if a separating
π₁-injective surface of the first slope with fewer circles than twice the value of the class on a
curve meeting it once is not boundary parallel. -/
theorem slopeDistance_le_one_of_not_hasNoSmallSeparating {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) (T : BoundaryTori M 1)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ) {n : ℕ}
    (hvalue : ∀ t : ℤ × ℤ, (φ (FundamentalGroup.map
      (⟨T.torus 0, (T.isEmbedding 0).continuous⟩ : C(Circle × Circle, M)) (1, 1)
      (slopeClass t))).toAdd.natAbs = slopeDistance r₁ t * n)
    (hsmall : ¬ HasNoSmallSeparating (T.torus 0) r₁ n) :
    slopeDistance r₁ r₂ ≤ 1 := by
  unfold HasNoSmallSeparating at hsmall
  push Not at hsmall
  obtain ⟨F, hF, hFc, hne, hs, hi, hsep, hlt, hpar⟩ := hsmall
  have hbd : range (T.torus 0) = TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]).symm
  obtain ⟨u, v, huv⟩ := id h₁
  have ht : slopeDistance r₁ (-v, u) = 1 := by
    rw [slopeDistance, show r₁.1 * u - r₁.2 * -v = 1 by linarith]
    rfl
  refine slopeDistance_le_one_of_surface hM hirr T C hvol h₁ h₂ hW₁ hW₂ x₁ x₂
    hF.isProperlyEmbeddedSurface.isProperSubmanifold hFc hne hs hi
    hpar hsep fun P g _ hnum _ _ _ _ _ _ _ G _ _ hGne _ _ hin => ?_
  obtain ⟨r, hrG, hrT⟩ := hGne
  obtain ⟨T', hT', -, hslope, hcol, hcard, p, -, rfl⟩ := hin.elim And.right And.right
  rw [connectedComponentIn_eq hrG]
  refine _root_.CyclicSurgery.not_isPreconnected_compl_component_of_card_lt hM T hbd hrank h₁ ht hφ
    hT' hslope hcol ?_ ⟨connectedComponentIn_subset _ _ hrG, hrT⟩
  rw [hvalue (-v, u), ht, one_mul]
  omega

end Manifold3.CyclicSurgery

end

/-
The toroidal case of the cyclic surgery theorem.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Main
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.HyperbolicCase
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Induction
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertPiece

/-!
# The toroidal case

The distance bound for all manifolds, from the bound for geometrically atoroidal ones and
hyperbolisation: two cyclic fillings bound the first Betti number, and the piece at the boundary
torus is either Seifert fibred or has a hyperbolic interior.

Route: the far sides are replaced by solid tori, with the isotropy of the boundary classes in
place of the homotopy sphere arguments, so neither the Poincaré conjecture nor the knot complement
theorem is used.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_atoroidalBound`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

/-- **The toroidal case.** Two slopes with cyclic fillings of an irreducible manifold without
Seifert fibration, bounded by one torus, are at distance at most one, if this holds for
geometrically atoroidal manifolds. -/
theorem slopeDistance_le_one_of_atoroidalBound
    (hyp : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 N)ᶜ)
    (hbase : AtoroidalBound) {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (TM : BoundaryTori M 1)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ W₂ : Type) [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (TM.torus 0))
      (fun _ => TM.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (TM.torus 0))
      (fun _ => TM.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) (hc₁ : IsCyclic (FundamentalGroup W₁ x₁))
    (x₂ : W₂) (hc₂ : IsCyclic (FundamentalGroup W₂ x₂)) :
    slopeDistance r₁ r₂ ≤ 1 := by
  rcases Nat.eq_zero_or_pos (slopeDistance r₁ r₂) with h0 | hpos
  · omega
  have hrank := exists_zpow_mul_zpow_mem_commutator_of_isCyclic hor hirr TM h₁ h₂ hpos.ne' hW₁ hW₂
    x₁ x₂
  refine (boundsCyclicSlopes_of_core hbase ?_ hor hirr TM hrank r₁ r₂ h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ x₂
    hc₁ hc₂).resolve_right fun ⟨F⟩ => hsf.false F
  intro M _ _ _ _ _ _ _ hor _ hsf TM P _ _ _ _ _ _ _ k T S hk horP hP hat hfar
  by_cases hPsf : Nonempty (SeifertFibration P)
  · intro r₁ r₂ h₁ h₂ W₁ W₂ _ _ hW₁ hW₂ x₁ x₂ hc₁ hc₂
    obtain ⟨SP⟩ := hPsf
    refine Or.inl (not_lt.1 fun hlt => ?_)
    exact false_of_seifertPiece hor hsf hP SP S hk hfar h₁ h₂ hlt hW₁ hW₂ x₁ x₂ hc₁ hc₂
  · exact boundsCyclicSlopes_of_hyperbolicPiece hyp hbase hor S horP hP hat
      (not_nonempty_iff.1 hPsf) hfar

end Manifold3.CyclicSurgery

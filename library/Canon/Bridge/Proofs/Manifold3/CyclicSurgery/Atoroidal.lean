/-
The cyclic surgery bound for atoroidal manifolds, from the bound at boundary slopes.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Hyperbolic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Ideal.IdealPoints
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.IdealRegular
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Main

/-!
# The cyclic surgery bound for atoroidal manifolds

Two different slopes with cyclic fillings make the first Betti number at most one.  The interior
of a geometrically atoroidal manifold without Seifert fibration then has a complete structure of
finite volume, given hyperbolisation, and at an ideal point of the curve of the norm at which the
bound fails both kinds of action give an essential system with curves of one of the two slopes
that is no fibre.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_isGeomAtoroidal`
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

/-- **Cyclic surgery for atoroidal manifolds.** Given hyperbolisation, the distance bound follows
once it follows from an essential system that meets the torus in curves of one of the two slopes
and is no fibre. -/
theorem slopeDistance_le_one_of_isGeomAtoroidal
    (hyp : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 N)ᶜ)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (hat : IsGeomAtoroidal M) (T : BoundaryTori M 1)
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ W₂ : Type) [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)]
    (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    (hboundary : ∀ r : ℤ × ℤ, r = r₁ ∨ r = r₂ → ∀ S : Set M, IsEssentialSystem S → ∀ p : S,
      (p : M) ∈ range (T.torus 0) →
      (∀ f : C(Circle, Circle × Circle), Function.Injective f → (∀ z, T.torus 0 (f z) ∈ S) →
        f.Homotopic ⟨fun z => (z ^ r.1, z ^ r.2), by fun_prop⟩ ∨
          f.Homotopic ⟨fun z => (z ^ (-r.1), z ^ (-r.2)), by fun_prop⟩) →
      (∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
        IsCyclic (FundamentalGroup M p ⧸ N) →
        ¬ N ≤ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (p : M), M))
          ⟨p, mem_connectedComponentIn p.2⟩).range) →
      slopeDistance r₁ r₂ ≤ 1) :
    slopeDistance r₁ r₂ ≤ 1 := by
  rcases Nat.eq_zero_or_pos (slopeDistance r₁ r₂) with h0 | hpos
  · omega
  have hrank := exists_zpow_mul_zpow_mem_commutator_of_isCyclic hM hirr T h₁ h₂ hpos.ne' hW₁ hW₂
    x₁ x₂
  obtain ⟨S, hS⟩ := exists_completeStructure_interior hyp hM hirr hsf T hat
  refine slopeDistance_le_one_of_completeStructure hM hirr T S hS hrank h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ x₂
    hboundary fun r hr V G hG act hadj hinv hfix hvert hstar hN => ?_
  rcases hr with hr | hr <;> subst hr
  · obtain ⟨S', hS', p, hp, hf, hnf⟩ := exists_essentialSystem_of_peripheralAction hM hirr T h₁
      hW₁ x₁ hG act hadj hinv hfix hvert hstar hN
    exact hboundary _ (Or.inl rfl) S' hS' p hp hf hnf
  · obtain ⟨S', hS', p, hp, hf, hnf⟩ := exists_essentialSystem_of_peripheralAction hM hirr T h₂
      hW₂ x₂ hG act hadj hinv hfix hvert hstar hN
    exact hboundary _ (Or.inr rfl) S' hS' p hp hf hnf

end Manifold3.CyclicSurgery

end

/-
The cyclic surgery bound from hyperbolisation and the bound at a boundary slope.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.AtoroidalBound
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.ExceptionalBoundary
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.LowestUniverse
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Main

/-!
# The cyclic surgery theorem from its inputs

Two inputs remain: the hyperbolisation of irreducible manifolds bounded by tori whose rank two
abelian subgroups are peripheral, and the bound at a boundary slope of a surface that is no fibre.
The manifolds of the trichotomy that are not hyperbolic have a boundary group of finite index, so
the atoroidal case follows, and with it the toroidal one and the distance bound.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_inputs`: the distance bound.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

universe u

variable
  (hhyp : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
    [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
    HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
    IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
    (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
    Nonempty (N ≃ₜ (Circle × Circle) × unitInterval) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : N → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 N)ᶜ)
  (hboundary : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
    IsEmpty (SeifertFibration M) → IsAtoroidal M → ∀ T : BoundaryTori M 1,
    ∀ C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M), C.volume < ⊤ →
    (∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1)))) →
    ∀ {r₁ r₂ : ℤ × ℤ}, IsCoprime r₁.1 r₁.2 → IsCoprime r₂.1 r₂.2 →
    ∀ (W₁ W₂ : Type) [TopologicalSpace W₁] [TopologicalSpace W₂],
    IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁ →
    IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂ →
    ∀ (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂)
      [IsCyclic (FundamentalGroup W₂ x₂)] (S : Set M), IsEssentialSystem S → ∀ p : S,
    (p : M) ∈ range (T.torus 0) →
    (∀ f : C(Circle, Circle × Circle), Function.Injective f → (∀ z, T.torus 0 (f z) ∈ S) →
      f.Homotopic ⟨fun z => (z ^ r₁.1, z ^ r₁.2), by fun_prop⟩ ∨
        f.Homotopic ⟨fun z => (z ^ (-r₁.1), z ^ (-r₁.2)), by fun_prop⟩) →
    (∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
      IsCyclic (FundamentalGroup M p ⧸ N) →
      ¬ N ≤ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (p : M), M))
        ⟨p, mem_connectedComponentIn p.2⟩).range) →
    slopeDistance r₁ r₂ ≤ 1)

include hhyp hboundary

/-- **The distance bound** in the lowest universe. -/
theorem slopeDistance_le_one_of_inputs_type {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ)
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ : Type) [TopologicalSpace W₁] (W₂ : Type) [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) (hc₁ : IsCyclic (FundamentalGroup W₁ x₁))
    (x₂ : W₂) (hc₂ : IsCyclic (FundamentalGroup W₂ x₂)) :
    slopeDistance r₁ r₂ ≤ 1 := by
  have hyp : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 N)ᶜ :=
    fun N _ _ _ _ _ _ _ hor hirr htori hne hinj x hp hv =>
      carriesFiniteVolumeStructure_of_hyperbolisation hor hirr htori hne hinj hv
        (hhyp N hor hirr htori hne hinj x hp)
  exact slopeDistance_le_one_of_atoroidalBound hyp
    (atoroidalBound_of_boundarySlope hyp hboundary) hM hirr hsf T h₁ h₂ W₁ W₂ hW₁ hW₂
    x₁ hc₁ x₂ hc₂

/-- **The distance bound**, in every universe. -/
theorem slopeDistance_le_one_of_inputs {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ)
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ : Type u) [TopologicalSpace W₁] (W₂ : Type u) [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) (hc₁ : IsCyclic (FundamentalGroup W₁ x₁))
    (x₂ : W₂) (hc₂ : IsCyclic (FundamentalGroup W₂ x₂)) :
    slopeDistance r₁ r₂ ≤ 1 :=
  slopeDistance_le_one_of_forall (slopeDistance_le_one_of_inputs_type hhyp @hboundary) hM hirr hsf T
    r₁ r₂
    h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ hc₁ x₂ hc₂

end Manifold3.CyclicSurgery

end

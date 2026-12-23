/-
The hyperbolic structure of a toral piece that is atoroidal and has no Seifert fibration.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.TorusTheorem.Fibre.VirtuallyBoundary
import Canon.Bridge.Proofs.TorusTheorem.Homology.Main
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.Manifold3.AtoroidalPeripheral
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.ToroidalBoundary

/-!
# Hyperbolic pieces with several boundary tori

A smooth toral piece, with any number of boundary tori, that is geometrically atoroidal and has no
Seifert fibration meets the hypotheses of hyperbolisation: by the torus theorem its subgroups `ℤ²`
are peripheral, and no boundary group has finite index.

## Main results

* `Manifold3.CyclicSurgery.exists_completeStructure_interior_of_isToralPiece`
-/

open Set Function Topology
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

/-- **Hyperbolic pieces.** The interior of a geometrically atoroidal toral piece without Seifert
fibration has a complete structure of finite volume, if the manifolds with injective toroidal
boundary, peripheral subgroups `ℤ²` and no boundary group of finite index have one. -/
theorem exists_completeStructure_interior_of_isToralPiece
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
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hX : IsToralPiece M) (hat : IsGeomAtoroidal M)
    (hsf : IsEmpty (SeifertFibration M)) :
    ∃ S : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M), S.volume < ⊤ := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have hbd := hM.boundary_eq_other
  have hne : (TopManifold.boundary 3 M).Nonempty := hbd ▸ hX.boundary_nonempty
  have htori : HasToroidalBoundary M := hasToroidalBoundary_of_forall_component hM fun x hx => by
    rw [hbd] at hx ⊢
    exact hX.nonempty_torus x hx
  have hinj : IsPi1Injective (TopManifold.boundary 3 M) := hbd ▸ hX.isPi1Injective
  have hnv : ¬ IsVirtuallyBoundary M := fun h =>
    hsf.false (TorusTheorem.nonempty_seifertFibration_of_isVirtuallyBoundary hX
      (TorusTheorem.manifold3_isOrientableManifold hX) h).some
  obtain ⟨S, -, -, -, hv⟩ := hyp M hor ((isIrreducible_iff_other hM).2 hX.isIrreducible) htori hne
    hinj hne.some
    (exists_peripheral_of_isAtoroidal (TorusTheorem.isAtoroidal_of_isGeomAtoroidal hX hat hsf) _)
    hnv
  rw [← ModelWithCorners.compl_boundary, ← TopManifold.boundary_eq_modelBoundary]
  exact ⟨S, hv⟩

end Manifold3.CyclicSurgery

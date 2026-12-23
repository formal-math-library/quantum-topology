/-
Residual finiteness of the groups of compact oriented 3-manifolds bounded by tori.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.ClosedSeifert
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Irreducible
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Reducible
import Canon.Lemmas.Manifold3.ToroidalBoundaryTori

/-!
# Residual finiteness from geometrisation

Compact oriented 3-manifolds with empty or toral boundary have residually finite groups, given
hyperbolisation with torus boundary and geometrisation of closed manifolds: the irreducible ones
by cutting along tori, or being closed and Seifert fibred, and so all by decomposing into prime
ones.  This is the residual finiteness used in the theorem of Friedl and
Vidussi.

## Main results

* `Manifold3.residuallyFinite_of_geometrisation`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- **Residual finiteness of 3-manifold groups from geometrisation.** -/
theorem residuallyFinite_of_geometrisation
    (hhyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 M) → ∀ y : M,
      (∀ H : Subgroup (FundamentalGroup M y), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M y, ∃ L ∈ C, H ≤ L) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          IsPi1Injective (range fun p => c (p, 0)))
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (hbd : HasToroidalBoundary N) (x₀ : N) :
    Group.ResiduallyFinite (FundamentalGroup N x₀) := by
  refine residuallyFinite_of_irreducible (fun M _ _ _ _ _ _ _ hM hirr hb x => ?_) o hbd x₀
  have hcomp : ∀ y ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) y) ≃ₜ Circle × Circle) := by
    have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact fun y hy => hb.nonempty_homeomorph_torus hy
  rcases residuallyFinite_or_seifertFibration_of_isIrreducible hhyp hgeo hM hirr hcomp x with
    h | ⟨hempty, -, ⟨S⟩, -⟩
  · exact h
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 3) M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hempty
  let e : M ≃ₜ Manifold.OverEuclidean 3 M :=
    (Manifold.OverEuclidean.diffeomorph 3 M ∞).toHomeomorph
  have : CompactSpace (Manifold.OverEuclidean 3 M) := e.compactSpace
  have : T2Space (Manifold.OverEuclidean 3 M) := e.t2Space
  have : ConnectedSpace (Manifold.OverEuclidean 3 M) := e.surjective.connectedSpace e.continuous
  have := (S.map e).residuallyFinite_fundamentalGroup
    (hM.map fun o => Manifold.OverEuclidean.orientation 3 o) (e x)
  exact Group.residuallyFinite_of_mulEquiv
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).symm

end Manifold3

end

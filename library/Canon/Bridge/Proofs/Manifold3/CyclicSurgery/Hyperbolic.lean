/-
The hyperbolic structure of an atoroidal manifold bounded by tori without Seifert fibration.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.HyperbolicPiece
import Canon.Manifold3.CyclicSurgery.Proofs.Reduction.BoundaryTorus
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece

/-!
# The reduction to a hyperbolic manifold

An irreducible manifold bounded by tori without Seifert fibration is no solid torus, so its
boundary is `π₁`-injective and it is a toral piece.  When it is geometrically atoroidal, its
interior therefore has a complete structure of finite volume, given hyperbolisation of the
manifolds without boundary group of finite index.

## Main results

* `Manifold3.CyclicSurgery.exists_completeStructure_interior`
-/

open Set Function Topology
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

/-- Every component of the boundary of a manifold bounded by tori is a torus. -/
theorem nonempty_component_homeomorph_torus {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (T : BoundaryTori M k) {y : M}
    (hy : y ∈ TopManifold.boundary 3 M) :
    Nonempty (connectedComponentIn (TopManifold.boundary 3 M) y ≃ₜ Circle × Circle) := by
  rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range] at hy
  obtain ⟨l, hl⟩ := mem_iUnion.1 hy
  rw [T.connectedComponentIn_eq hl]
  exact ⟨(T.isEmbedding l).toHomeomorph.symm⟩

/-- The boundary of an irreducible manifold bounded by tori without Seifert fibration is
injective on fundamental groups, the solid torus being Seifert fibred. -/
theorem isPi1Injective_boundary {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hirr : IsIrreducible M) (hsf : IsEmpty (SeifertFibration M)) {k : ℕ} (T : BoundaryTori M k) :
    IsPi1Injective (TopManifold.boundary 3 M) := by
  rw [TopManifold.boundary_eq_other_of_chartedSpace]
  refine (NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary_or_solidTorus
    (hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace) fun y hy => ?_).resolve_right
    fun ⟨e⟩ => hsf.false (nonempty_seifertFibration_solidTorus.some.map
      ((Homeomorph.prodComm _ _).trans e.symm))
  rw [← TopManifold.boundary_eq_other_of_chartedSpace] at hy ⊢
  exact nonempty_component_homeomorph_torus T hy

/-- **The reduction to a hyperbolic manifold.** An irreducible, geometrically atoroidal manifold
bounded by tori without Seifert fibration has a complete structure of finite volume on its
interior, if the manifolds with injective toroidal boundary, peripheral subgroups `ℤ²` and no
boundary group of finite index have one. -/
theorem exists_completeStructure_interior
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
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) {k : ℕ} [NeZero k] (T : BoundaryTori M k)
    (hat : IsGeomAtoroidal M) :
    ∃ S : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M), S.volume < ⊤ := by
  have hinj := isPi1Injective_boundary hirr hsf T
  have htori : HasToroidalBoundary M :=
    hasToroidalBoundary_of_forall_component TopManifold.IsTopologicalManifold.of_chartedSpace
      fun y hy => nonempty_component_homeomorph_torus T hy
  have ha : T.torus 0 (1, 1) ∈ TopManifold.boundary 3 M := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact mem_iUnion.2 ⟨0, mem_range_self _⟩
  exact exists_completeStructure_interior_of_isToralPiece hyp hor
    (isToralPiece_of_hasToroidalBoundary hor hirr htori ⟨_, ha⟩ hinj) hat hsf

end Manifold3.CyclicSurgery

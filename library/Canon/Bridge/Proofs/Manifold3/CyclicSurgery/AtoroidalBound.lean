/-
The base of the toroidal induction from hyperbolisation and the bound at boundary slopes.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Atoroidal
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Core
import Canon.Bridge.Proofs.TorusTheorem.Homology.Main

/-!
# The bound for atoroidal manifolds

An essential system whose curves on the torus have the first of two slopes with cyclic fillings,
and which is no fibre, bounds their distance by one when the interior is hyperbolic.  By symmetry this may be used for either
slope, and the atoroidal case follows.

## Main results

* `Manifold3.CyclicSurgery.atoroidalBound_of_boundarySlope`
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

namespace Manifold3.CyclicSurgery

/-- **The base of the induction.** Hyperbolisation and the bound at a boundary slope of a surface
that is no fibre give the distance bound for geometrically atoroidal manifolds. -/
theorem atoroidalBound_of_boundarySlope
    (hyp : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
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
      slopeDistance r₁ r₂ ≤ 1) :
    AtoroidalBound := by
  intro M _ _ _ _ _ _ _ hM hirr hsf hat T r₁ r₂ h₁ h₂ W₁ W₂ _ _ hW₁ hW₂ x₁ x₂ hc₁ hc₂
  refine Or.inl ?_
  rcases Nat.eq_zero_or_pos (slopeDistance r₁ r₂) with h0 | hpos
  · omega
  have hinj := isPi1Injective_boundary hirr hsf T
  have htori : HasToroidalBoundary M :=
    hasToroidalBoundary_of_forall_component TopManifold.IsTopologicalManifold.of_chartedSpace
      fun y hy => nonempty_component_homeomorph_torus T hy
  have hne : (TopManifold.boundary 3 M).Nonempty :=
    ⟨T.torus 0 (1, 1), by
      rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
      exact mem_iUnion.2 ⟨0, mem_range_self _⟩⟩
  have hat' : IsAtoroidal M := TorusTheorem.isAtoroidal_of_isGeomAtoroidal
    (isToralPiece_of_hasToroidalBoundary hM hirr htori hne hinj) hat hsf
  have hrank := exists_zpow_mul_zpow_mem_commutator_of_isCyclic hM hirr T h₁ h₂ hpos.ne' hW₁ hW₂
    x₁ x₂
  obtain ⟨C, hC⟩ := exists_completeStructure_interior hyp hM hirr hsf T hat
  refine slopeDistance_le_one_of_isGeomAtoroidal hyp hM hirr hsf hat T h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ x₂
    fun r hr S hS p hp hf hnf => ?_
  rcases hr with rfl | rfl
  · exact hboundary hM hirr hsf hat' T C hC hrank h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ x₂ S hS p hp hf hnf
  · refine (show slopeDistance r₁ r = slopeDistance r r₁ from
      Int.natAbs_eq_natAbs_iff.2 (Or.inr (by ring))).trans_le ?_
    exact hboundary hM hirr hsf hat' T C hC hrank h₂ h₁ W₂ W₁ hW₂ hW₁ x₂ x₁ S hS p hp hf hnf

end Manifold3.CyclicSurgery

end

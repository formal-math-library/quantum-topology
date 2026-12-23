/-
The shadow formula reduces to spaces of finite dimension.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Descent.StateSum
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.GaussSum
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Reduction

/-!
# Descent of the shadow formula to spaces of finite dimension

A manifold lies in the span of its vertices, and its signature, Euler characteristic, smoothings
of the boundary and state sums are those of the manifold seen there.

## Main results

* `Canon.ShadowRow.isInvariant_of_finiteDimensional`: the descent.
-/

open Set Function Geometry Geometry.SimplicialComplex CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

noncomputable section

namespace Canon.ShadowRow

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {r : TensorCat.SimpleClass C → k} [IsFusion k C]

/-- **The value of the normalised state sums reduces to spaces of finite dimension.** -/
theorem isInvariant_of_finiteDimensional (hC : IsModular k θ)
    (h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [DecidableEq E] (W : SimplicialComplex ℝ E) (oW : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 → ∀ X : Set E,
        IsFlatSimpleSubpolyhedron X W.space → PolyhedronCollapses W.space X →
          ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
            [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
            (h : (W.boundary 4).space ≃ₜ M) (z : k), oW.IsBoundarySmoothing h o →
              IsShadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r oW X z →
                ReshetikhinTuraev.IsInvariant k θ D M o
                  (TensorCat.gaussSum k θ (-1) ^ oW.signature *
                    D ^ (-oW.signature - W.eulerChar) * z))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M)
    (hM : (W.boundary 4).space ≃ₜ M) (z : k) (hs : oW.IsBoundarySmoothing hM o)
    (hz : IsShadowStateSum k θ (TensorCat.SimpleClass.out (C := C)) r oW X z) :
    ReshetikhinTuraev.IsInvariant k θ D M o
      (TensorCat.gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) * z) := by
  have hF : TensorCat.IsFusion k C := hC.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨F, _, _, π, W₀, oW₀, hfaces, hJ, hπ, hW₀, hoW⟩ :=
    HandleCalculus.exists_finiteDimensional_model W oW hW
  obtain ⟨hfin₀, hback, hJ'⟩ := HandleCalculus.transport_symm hW.1 hfaces hJ
  obtain ⟨hXc, hXW⟩ := HandleCalculus.isCompact_and_subset hX
  have hω : ∀ u, W₀.IsOrderedFace u → oW.toFun (F.subtypeL ∘ u) = oW₀.toFun u := fun u hu =>
    HandleCalculus.toFun_image_symm hW.1 hfaces hJ hoW hu
  have hcol : PolyhedronCollapses W₀.space (π '' X) := by
    rw [HandleCalculus.space_image hfaces]
    exact HandleCalculus.polyhedronCollapses_image (HandleCalculus.isPLEmbeddingOn_linear hW.1 hJ)
      subset_rfl hWX
  obtain ⟨h₀, hs₀⟩ := exists_isBoundarySmoothing_pullback hπ hback hfin₀ hω hs
  rw [signature_image hπ hback hfin₀ hω, eulerChar_image hπ.injective hback]
  exact h W₀ oW₀ hW₀ (π '' X) (HandleCalculus.isFlatSimpleSubpolyhedron_image hW.1 hfaces hJ hX)
    hcol M o h₀ z hs₀ (isShadowStateSum_pullback hπ hback hfin₀ hω hz)

end Canon.ShadowRow

end

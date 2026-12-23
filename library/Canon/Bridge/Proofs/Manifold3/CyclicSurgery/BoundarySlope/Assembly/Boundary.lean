/-
The bound at a boundary slope in the form the atoroidal case uses.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Cases
import Canon.Manifold3.Atoroidal

/-!
# The bound at a boundary slope

A cyclic filling slope of an essential system whose component through the torus carries no normal
subgroup with cyclic quotient has distance at most one from every other cyclic filling slope,
given this when a class whose kernel is not finitely generated kills the slope.

## Main results

* `Manifold3.CyclicSurgery.slopeDistance_le_one_of_essentialSystem`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

/-- **The bound at a boundary slope**, given the bound when a class whose kernel is not finitely
generated kills the slope. -/
theorem slopeDistance_le_one_of_essentialSystem
    (hlongitude : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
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
      ∀ φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ, Function.Surjective φ →
      φ (FundamentalGroup.map
        (⟨T.torus 0, (T.isEmbedding 0).continuous⟩ : C(Circle × Circle, M)) (1, 1)
        (slopeClass r₁)) = 1 →
      ¬ φ.ker.FG → slopeDistance r₁ r₂ ≤ 1)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (hat : IsAtoroidal M) (T : BoundaryTori M 1)
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    {r₁ r₂ : ℤ × ℤ} (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ W₂ : Type) [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    (S : Set M) (hS : IsEssentialSystem S) (p : S) (hp : (p : M) ∈ range (T.torus 0))
    (hf : ∀ f : C(Circle, Circle × Circle), Function.Injective f →
      (∀ z, T.torus 0 (f z) ∈ S) →
      f.Homotopic ⟨fun z => (z ^ r₁.1, z ^ r₁.2), by fun_prop⟩ ∨
        f.Homotopic ⟨fun z => (z ^ (-r₁.1), z ^ (-r₁.2)), by fun_prop⟩)
    (hnf : ∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
      IsCyclic (FundamentalGroup M p ⧸ N) →
      ¬ N ≤ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (p : M), M))
        ⟨p, mem_connectedComponentIn p.2⟩).range) :
    slopeDistance r₁ r₂ ≤ 1 :=
  slopeDistance_le_one_of_cases hM hirr T hrank C hvol h₁ h₂ hW₁ hW₂ x₁ x₂ hS p hp
    (fun f hinj hfS => hf f hinj fun z => connectedComponentIn_subset _ _ (hfS z)) hnf
    (hlongitude hM hirr hsf hat T C hvol hrank h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ x₂ S hS p hp hf hnf)

end Manifold3.CyclicSurgery

end

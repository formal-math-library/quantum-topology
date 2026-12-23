/-
The weights of composite decorated cobordisms, read in homology.
-/
import Canon.CGP.CobordismGluing
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# Weights of composites in homology

The decorated cobordisms of the library carry Lagrangian subspaces of the first real cohomology of
their ends.  Blanchet, Costantino, Geer and Patureau-Mirand and De Renzi, Gainutdinov, Geer,
Patureau-Mirand and Runkel take them in the first real homology, where a cobordism `M` with the
inclusions `f₋` and `f₊` of its ends carries `L` forwards to `(f₊)⁻¹ (f₋ (L))` and backwards to
`(f₋)⁻¹ (f₊ (L))`.  The composites of the two sources are those of the library.

## Main results

* `CGP.DecoratedCobordism.isGluing_iff_maslovIndex_homology`: with the cohomology class.
* `DGGPR.DecoratedCobordism.isGluing_iff_weight_homology`: without it.
-/

open AlgebraicTopology BordismB Checks Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable {M N P : ClosedOrientedManifold 2}
  {DM : singularCohomologyB ℝ M.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne M.carrier}
  {DN : singularCohomologyB ℝ N.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne N.carrier}
  {DP : singularCohomologyB ℝ P.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne P.carrier}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}

/-- The Maslov index of three subspaces of the cohomology of the middle surface, two of them carried
through bordisms, is that of their Poincaré duals in homology. -/
theorem exists_maslovIndexB_iff (hM : IsDuality M DM) (hN : IsDuality N DN) (hP : IsDuality P DP)
    (hβ : N.IsCupPairing (p := 1) (q := 1) ℝ β) (W₁ : BordismB M N) (W₂ : BordismB N P)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1))
    (L'' : Submodule ℝ (singularCohomologyB ℝ P.carrier ℝ 1)) (n m : ℤ) :
    (∃ β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1),
      N.IsCupPairing (p := 1) (q := 1) ℝ β' ∧
        n = m - β'.maslovIndexB (W₁.pushLagrangian L) L' (W₂.pullLagrangian L'')) ↔
      n = m - (homologyForm DN β).maslovIndexB
        (((L.map DM.toLinearMap).map (HomologyOne.map W₁.inEnd)).comap (HomologyOne.map W₁.outEnd))
        (L'.map DN.toLinearMap)
        (((L''.map DP.toLinearMap).map (HomologyOne.map W₂.outEnd)).comap
          (HomologyOne.map W₂.inEnd)) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (HomologyOne N.carrier) := DN.finiteDimensional
  rw [← map_pushLagrangian _ hM hN, ← map_pullLagrangian _ hN hP,
    LinearMap.BilinForm.maslovIndexB_map (α := β) homologyForm_apply fun v hv => by
      rw [show v = 0 from DN.injective (hv.trans (map_zero _).symm)]
      exact zero_mem _]
  exact ⟨fun ⟨β', hβ', h⟩ => by rwa [hβ'.eq hβ] at h, fun h => ⟨β, hβ, h⟩⟩

end Checks

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r}
  {D : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.surface.carrier}
  {D' : singularCohomologyB ℝ S'.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S'.surface.carrier}
  {D'' : singularCohomologyB ℝ S''.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S''.surface.carrier}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}

/-- **Composites of decorated cobordisms, in homology**: the manifolds are glued along the middle
surface and the graphs along its marked points, the class is the restriction of the one class that
restricts to the two given ones, and the weight is `n₁ + n₂ - μ (M₁_* L, L', M₂^* L'')` for the
intersection form and the Lagrangian subspaces of the first homology of the middle surface. -/
theorem isGluing_iff_maslovIndex_homology (hD : IsDuality S.surface D)
    (hD' : IsDuality S'.surface D') (hD'' : IsDuality S''.surface D'')
    (hβ : @ClosedOrientedManifold.IsCupPairing 1 1 S'.surface ℝ _ β)
    (M₁ : DecoratedCobordism S S') (M₂ : DecoratedCobordism S' S'') (X : DecoratedCobordism S S'') :
    M₁.IsGluing M₂ X ↔ ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
        (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 ∧
      X.graph.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2 ∧
      (∃ c : relativeCohomology ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (X.graph.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S'.base)) 1,
        relativeCohomology.IsPullbackOn ℤ _ 1 j₁ M₁.cohomologyClass c ∧
        relativeCohomology.IsPullbackOn ℤ _ 1 j₂ M₂.cohomologyClass c ∧
        relativeCohomology.IsPullbackOn ℤ _ 1 id X.cohomologyClass c) ∧
      X.weight = M₁.weight + M₂.weight - (homologyForm D' β).maslovIndexB
        (((S.lagrangian.map D.toLinearMap).map (HomologyOne.map M₁.toBordismB.inEnd)).comap
          (HomologyOne.map M₁.toBordismB.outEnd))
        (S'.lagrangian.map D'.toLinearMap)
        (((S''.lagrangian.map D''.toLinearMap).map (HomologyOne.map M₂.toBordismB.outEnd)).comap
          (HomologyOne.map M₂.toBordismB.inEnd)) := by
  simp_rw [← exists_maslovIndexB_iff hD hD' hD'' hβ]
  exact Iff.rfl

end CGP.DecoratedCobordism

namespace DGGPR.DecoratedCobordism

universe v u

variable {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C] {S S' S'' : DecoratedSurface C}
  {D : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.surface.carrier}
  {D' : singularCohomologyB ℝ S'.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S'.surface.carrier}
  {D'' : singularCohomologyB ℝ S''.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S''.surface.carrier}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}

/-- **Composites of decorated cobordisms, in homology**: the manifolds are glued along the middle
surface and the graphs along its marked points, and the weight is
`n₁ + n₂ - μ (M₁_* L, L', M₂^* L'')` for the intersection form and the Lagrangian subspaces of the
first homology of the middle surface. -/
theorem isGluing_iff_weight_homology (hD : IsDuality S.surface D) (hD' : IsDuality S'.surface D')
    (hD'' : IsDuality S''.surface D'')
    (hβ : @ClosedOrientedManifold.IsCupPairing 1 1 S'.surface ℝ _ β)
    (M₁ : DecoratedCobordism S S') (M₂ : DecoratedCobordism S' S'') (X : DecoratedCobordism S S'') :
    M₁.IsGluing M₂ X ↔ ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
        (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 ∧
      X.graph.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2 ∧
      X.weight = M₁.weight + M₂.weight - (homologyForm D' β).maslovIndexB
        (((S.lagrangian.map D.toLinearMap).map (HomologyOne.map M₁.toBordismB.inEnd)).comap
          (HomologyOne.map M₁.toBordismB.outEnd))
        (S'.lagrangian.map D'.toLinearMap)
        (((S''.lagrangian.map D''.toLinearMap).map (HomologyOne.map M₂.toBordismB.outEnd)).comap
          (HomologyOne.map M₂.toBordismB.inEnd)) := by
  simp_rw [← exists_maslovIndexB_iff hD hD' hD'' hβ]
  exact Iff.rfl

end DGGPR.DecoratedCobordism

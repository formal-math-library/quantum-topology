/-
Poincaré–Lefschetz duals in a topological 3-manifold and in a smooth one.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.SmoothOrientation
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Agreement
import Canon.Manifold3.ThurstonSeminorm.LefschetzDual

/-!
# Dual surfaces of a topological 3-manifold and of a smooth structure

The Poincaré–Lefschetz dual of a class of degree one of a compact connected topological 3-manifold
is that of a smooth structure on it, with the orientation of the tangent spaces that belongs to the
given orientation in local homology.  So the surfaces dual to the class are the same.

## Main results

* `ComparisonTheorems.ThurstonNorm.exists_orientation_isHomologicalDualSurface_iff`: the dual surfaces.
-/

open AlgebraicTopology Set Topology TopManifold Manifold3 Checks.HomologicalDual
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.ThurstonNorm

variable {M : Type} [TopologicalSpace M] {x₀ : M}

/-- Cohomologous cocycles of degree one have the same values on loops. -/
theorem apply_ofPath_eq_of_mk_eq {α β : singularCocyclesB ℤ M ℤ 1}
    (h : (Submodule.Quotient.mk α : singularCohomologyB ℤ M ℤ 1) = Submodule.Quotient.mk β)
    (γ : Path x₀ x₀) : (α : singularCochain M ℤ 1) (SingularSimplex.ofPath γ) =
      (β : singularCochain M ℤ 1) (SingularSimplex.ofPath γ) := by
  obtain ⟨f, hf⟩ := (Submodule.Quotient.eq _).1 h
  have h1 := congrFun hf (SingularSimplex.ofPath γ)
  rw [singularCoboundary_zero_ofPath, sub_self] at h1
  exact sub_eq_zero.1 h1.symm

/-- The Poincaré–Lefschetz dual of a class of `Hom(π₁(M), ℤ)` by a chain that represents the
fundamental class and a cocycle, which may be evaluated on front faces instead of back faces. -/
theorem exists_isPoincareLefschetzDual_iff {μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ}
    {φ : IntegralFirstCohomology M x₀}
    {y : relativeHomology ℤ (univ : Set M) (boundary 3 M) (subset_univ _) 2} :
    (∃ α : singularCocyclesB ℤ M ℤ 1,
      (∀ γ : Path x₀ x₀, (α : singularCochain M ℤ 1) (SingularSimplex.ofPath γ) =
        (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) ∧
      IsPoincareLefschetzDual (p := 2) (q := 1) μ (Submodule.Quotient.mk α) y) ↔
    ∃ (z : singularChain M 3) (α : singularCochain M ℤ 1),
      (singularChainBoundary M 3 z ∈ singularChainsIn M (boundary 3 M) 2 ∧
        IsRelativeFundamentalClass (n := 3) μ (relChainClass (boundary 3 M) 3 z)) ∧
      singularCoboundary ℤ M ℤ 1 α = 0 ∧
      (∀ γ : Path x₀ x₀, α (SingularSimplex.ofPath γ) =
        (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) ∧
      relChainClass (boundary 3 M) 2 (frontCapChain 1 2 3 α z) = y := by
  have key : ∀ (z : singularChain M 3) (α : singularCochain M ℤ 1),
      singularChainBoundary M 3 z ∈ singularChainsIn M (boundary 3 M) 2 →
      singularCoboundary ℤ M ℤ 1 α = 0 → relChainClass (boundary 3 M) 2 (capChain 2 1 3 α z) =
        relChainClass (boundary 3 M) 2 (frontCapChain 1 2 3 α z) := fun z α hz hα => by
    have h := homologousRel_capChain_frontCapChain hα (n := 2) hz
    rw [neg_one_sq, one_smul] at h
    exact (relChainClass_eq_of_homologousRel (n := 2)
      (singularChainBoundary_frontCapChain_mem (n := 1) hα hz) h.symm).symm
  constructor
  · rintro ⟨β, hβ, w, hw, α, z, hα, hz, rfl, rfl⟩
    exact ⟨z, α, ⟨hz, hw⟩, α.2, fun γ => (apply_ofPath_eq_of_mk_eq hα γ).trans (hβ γ),
      (key z α hz α.2).symm⟩
  · rintro ⟨z, α, ⟨hz, hw⟩, hα, hφ, rfl⟩
    exact ⟨⟨α, hα⟩, hφ, _, hw, ⟨α, hα⟩, z, rfl, hz, rfl, key z α hz hα⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The image in `H₂(M, ∂M; ℤ)` of a class of a surface is an integral Poincaré–Lefschetz dual,
whichever way the boundary of `M` is written. -/
theorem isIntegralLefschetzDual_map_iff [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {φ : IntegralFirstCohomology M x₀} {S B : Set M} (hB : B = (𝓡∂ 3).boundary M)
    (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (boundary 2 ↥S) B)
    (ζ : relativeHomology ℤ (univ : Set ↥S) (boundary 2 ↥S) (subset_univ _) 2) :
    (∃ (z : singularChain M 3) (α : singularCochain M ℤ 1), Manifold.IsFundamentalCycle o z ∧
      singularCoboundary ℤ M ℤ 1 α = 0 ∧
      (∀ γ : Path x₀ x₀, α (SingularSimplex.ofPath γ) =
        (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) ∧
      relChainClass B 2 (frontCapChain 1 2 3 α z) = (relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (subset_univ _)
        (subset_univ B) (mapsTo_univ _ _) hS 2).hom ζ) ↔
    IsIntegralLefschetzDual o φ ((relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (subset_univ _)
        (subset_univ ((𝓡∂ 3).boundary M)) (mapsTo_univ _ _) (hB ▸ hS) 2).hom ζ) := by
  subst hB
  rfl

/-- **Dual surfaces by a smooth structure.**  For an orientation `μ` of the interior of a compact
connected smooth 3-manifold in local homology there is an orientation of the tangent spaces for
which the surfaces dual to a class of degree one are those dual to it for `μ`. -/
theorem exists_orientation_isHomologicalDualSurface_iff [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M] (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) :
    ∃ o : Manifold.Orientation (𝓡∂ 3) M, ∀ (x₀ : M) (φ : IntegralFirstCohomology M x₀) (S : Set M),
      IsHomologicalDualSurface μ φ S ↔ IsHomologicalDual o φ S := by
  obtain ⟨o, ho⟩ := exists_orientation_isFundamentalCycle_iff μ
  have hB : boundary 3 M = (𝓡∂ 3).boundary M := boundary_eq_modelBoundary
  refine ⟨o, fun x₀ φ S => ⟨?_, ?_⟩⟩
  · rintro ⟨-, hSp, hS, ν, ζ, α, hζ, h⟩
    obtain ⟨z, α, hz, hα⟩ := exists_isPoincareLefschetzDual_iff.1 ⟨α, h⟩
    exact ⟨hSp, hB ▸ hS, ν, ζ, hζ,
      (isIntegralLefschetzDual_map_iff hB hS ζ).1 ⟨z, α, (ho z).2 hz, hα⟩⟩
  · rintro ⟨hSp, hS, ν, ζ, hζ, h⟩
    obtain ⟨z, α, hz, hα⟩ := (isIntegralLefschetzDual_map_iff hB (hB ▸ hS) ζ).2 h
    obtain ⟨α, h⟩ := exists_isPoincareLefschetzDual_iff.2 ⟨z, α, (ho z).1 hz, hα⟩
    exact ⟨hSp.2.1.isCompact, hSp, hB ▸ hS, ν, ζ, α, hζ, h⟩

end ComparisonTheorems.ThurstonNorm

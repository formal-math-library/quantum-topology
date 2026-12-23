/-
Integral Poincaré duality on a closed manifold, for a given fundamental cycle.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.MixedLemmas.Duality.All

/-!
# Integral duality on a closed manifold

Let `μ` be a fundamental cycle of a closed oriented manifold of dimension `n`.  Every integral cycle
is homologous to the cap product of a cocycle with `μ`, and a cocycle whose cap product with `μ` is
a boundary is a coboundary.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_cocycle_capChain_sub_eq`: duality is onto.
* `ComparisonTheorems.QuadraticLinking.exists_singularCoboundary_eq`: duality is injective.
-/

open AlgebraicTopology Set MixedLemmas.Duality
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {o : Manifold.Orientation (𝓡 n) M} {μ : singularChain M n}
  (hμ : Manifold.IsFundamentalCycle o μ)

include hμ

/-- A fundamental cycle of a closed manifold is a fundamental chain of the whole manifold. -/
private theorem isOrientedFundamentalChain :
    IsOrientedFundamentalChain (fun z x => Manifold.IsLocalCycleAt o z x) univ μ := by
  refine ⟨?_, fun x _ => hμ.2.2 x BoundarylessManifold.isInteriorPoint⟩
  rw [compl_univ, ← ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 n) (M := M)]
  exact hμ.2.1

variable [NeZero n] [T2Space M] [CompactSpace M]

/-- **Integral duality on a closed manifold, onto.**  Every integral cycle is homologous to the cap
product of a cocycle with the fundamental cycle. -/
theorem exists_cocycle_capChain_sub_eq {p q : ℕ} (hpq : p + q = n) {z : singularChain M p}
    (hz : singularChainBoundary M p z = 0) :
    ∃ α : singularCochain M ℤ q, singularCoboundary ℤ M ℤ q α = 0 ∧
      ∃ f : singularChain M (p + 1),
        singularChainBoundary M (p + 1) f = capChain p q n α μ - z := by
  have hO := Manifold.isOrientation_isLocalCycleAt o finrank_euclideanSpace_fin (NeZero.ne n)
    fun _ => BoundarylessManifold.isInteriorPoint
  have hmem : ∀ {k : ℕ} (c : singularChain M k), c ∈ singularChainsIn M univ k := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  obtain ⟨α, hα⟩ := (hasDuality_of_isOpen hO (NeZero.ne n) isOpen_univ).exists_isDual hpq z
    (hmem z) hz
  obtain ⟨K, hK, -, hαK, -⟩ := id hα
  obtain ⟨f, -, hf⟩ := hα.sub_mem_boundariesIn hO isOpen_univ hpq isCompact_univ subset_rfl
    (relativeCocycles_compl_mono (subset_univ K) hαK) (hmem μ) (isOrientedFundamentalChain hμ)
  exact ⟨α, hαK.2, f, hf⟩

/-- **Integral duality on a closed manifold, injective.**  A cocycle whose cap product with the
fundamental cycle is a boundary is a coboundary. -/
theorem exists_singularCoboundary_eq {p q : ℕ} (hpq : p + (q + 1) = n)
    {β : singularCochain M ℤ (q + 1)} (hβ : singularCoboundary ℤ M ℤ (q + 1) β = 0)
    {f : singularChain M (p + 1)}
    (hf : singularChainBoundary M (p + 1) f = capChain p (q + 1) n β μ) :
    ∃ α : singularCochain M ℤ q, singularCoboundary ℤ M ℤ q α = β := by
  have hO := Manifold.isOrientation_isLocalCycleAt o finrank_euclideanSpace_fin (NeZero.ne n)
    fun _ => BoundarylessManifold.isInteriorPoint
  have hmem : ∀ {k : ℕ} (c : singularChain M k), c ∈ singularChainsIn M univ k := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  obtain ⟨K, -, -, hK⟩ := (hasDuality_of_isOpen hO (NeZero.ne n) isOpen_univ).isCompactCoboundary
    hpq (α := β) ⟨univ, isCompact_univ, subset_rfl, ⟨compl_univ (α := M) ▸
      mem_relativeCochains_empty β, hβ⟩, μ, hmem μ, isOrientedFundamentalChain hμ, f, hmem f,
      hf.trans (sub_zero _).symm⟩
  obtain ⟨α, -, h⟩ := mem_relativeCoboundaries_iff.1 hK
  exact ⟨α, h⟩

end ComparisonTheorems.QuadraticLinking

end

/-
Capping with a fundamental cycle of a closed oriented smooth manifold.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed
import Canon.Bridge.Proofs.Manifold.PoincareDualityClosed.Core

/-!
# Integral Poincaré duality of a closed oriented manifold

On a closed oriented manifold of dimension at least two, capping with a fundamental cycle is
injective on the integral cohomology of positive degree, and reaches every homology class of
positive degree.

## Main results

* `Manifold.IsFundamentalCycle.exists_capChain_sub_eq_boundary`: surjectivity.
-/

open CategoryTheory Simplicial Opposite Finsupp AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
  {o : Orientation (𝓡 n) M} {μ : singularChain M n}

/-- **Surjectivity of Poincaré duality**: every cycle of positive degree of a closed oriented
manifold is homologous to the cap product of a cocycle with a fundamental cycle. -/
theorem IsFundamentalCycle.exists_capChain_sub_eq_boundary
    (hμ : IsFundamentalCycle o μ) {p q : ℕ} (h : q + 1 + (p + 1) = n)
    {z : singularChain M (q + 1)} (hz : singularChainBoundary M (q + 1) z = 0) :
    ∃ α ∈ singularCocyclesB ℤ M ℤ (p + 1), ∃ a,
      singularChainBoundary M (q + 2) a = capChain (q + 1) (p + 1) n α μ - z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨q + p, by omega⟩
  obtain ⟨hμb, hB, hW, hac⟩ := hμ.boundary_eq_zero_and_isAcyclicOn
  have hμ0 : (Canon.EdgeTwist.trivial M ℤ).boundary (m + 1) (mapChain (m + 2) μ) = 0 := by
    rw [← mapChain_boundary, hμb, map_zero]
  set s : ℤ := (-1 : ℤ) ^ ((q + 1) * (p + 1))
  have hs : s * s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  obtain ⟨φ, hφ, u, hu⟩ := Canon.EdgeTwist.exists_cap_sub_eq_boundary (k := p + 1) (j := q) hμ0
    hac (show p + 1 + (q + 1) = m + 1 + 1 by omega) hB (z := s • mapChain (q + 1) z)
    (by rw [map_zsmul, ← mapChain_boundary, hz, map_zero, smul_zero])
  set α : singularCochain M ℤ (p + 1) := fun x => φ (SingularSimplex.toMap x) with hα'
  have hα : α ∈ singularCocyclesB ℤ M ℤ (p + 1) := by
    refine mem_singularCocycles_iff.2 (funext fun x => ?_)
    have h := congrFun (coboundary_comp_ofMap (R := ℤ) α) (SingularSimplex.toMap x)
    simp only [α, SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h
    rw [← h, hφ]
    rfl
  refine ⟨α, hα, ?_⟩
  obtain ⟨v, hv⟩ := exists_boundary_eq_mapChain_capChain_sub (m := m + 1) (q := q)
    (show q + (p + 1) + 1 = m + 1 + 1 by omega) hμb hα
  obtain ⟨ψ, hψ⟩ :=
    mem_singularCoboundaries_succ_iff.1 (reversal_sub_mem_singularCoboundaries hα)
  have hrev : (fun σ => reversal (p + 1) α (SingularSimplex.ofMap σ)) =
      φ + (Canon.EdgeTwist.trivial M ℤ).coboundary p fun σ => ψ (SingularSimplex.ofMap σ) := by
    rw [coboundary_comp_ofMap, hψ]
    funext σ
    simp [α]
  obtain rfl : m = p + q := by omega
  have hb := (Canon.EdgeTwist.trivial M ℤ).boundary_cap (k := p) (m := q + 1)
    (fun σ => ψ (SingularSimplex.ofMap σ)) (mapChain (p + q + 2) μ)
  rw [Canon.EdgeTwist.trivial_inv,
    show (Canon.EdgeTwist.trivial M ℤ).boundary (p + (q + 1)) (mapChain (p + q + 2) μ) = 0
      from hμ0, map_zero, zero_sub] at hb
  obtain ⟨b, hb'⟩ : ∃ b, (Canon.EdgeTwist.trivial M ℤ).boundary (q + 1) b =
      (Canon.EdgeTwist.trivial M ℤ).cap (show p + 1 + (q + 1) = p + q + 1 + 1 by omega)
        ((Canon.EdgeTwist.trivial M ℤ).coboundary p fun σ => ψ (SingularSimplex.ofMap σ))
        (mapChain (p + q + 2) μ) := by
    refine ⟨(-1 : ℤ) ^ (p + 1) • (Canon.EdgeTwist.trivial M ℤ).cap
      (show p + (q + 1 + 1) = p + (q + 1) + 1 from rfl) (fun σ => ψ (SingularSimplex.ofMap σ))
      (mapChain (p + q + 2) μ), ?_⟩
    rw [map_zsmul, hb, smul_smul, ← pow_add, smul_neg, ← neg_smul,
      show p + 1 + p = 2 * p + 1 by omega, pow_succ, pow_mul]
    simp
  refine ⟨(mapChain (q + 2)).symm (v + s • (u + b)), (mapChain (q + 1)).injective ?_⟩
  rw [mapChain_boundary, LinearEquiv.apply_symm_apply, map_add, map_zsmul, map_add, hv, hu, hb',
    hrev, map_add, LinearMap.add_apply, map_sub, smul_add, smul_add, smul_sub, smul_smul, hs,
    one_smul]
  abel

end Manifold

end

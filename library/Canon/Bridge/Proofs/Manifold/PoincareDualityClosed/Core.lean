/-
Integral Poincaré duality of a closed oriented smooth manifold.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Bridge.Proofs.Manifold.SurfaceCapSurjective

/-!
# Integral Poincaré duality of a closed oriented manifold

On a closed oriented manifold of dimension at least two, capping with a fundamental cycle is
injective on the integral cohomology of positive degree, and reaches every homology class of
positive degree.  So the Poincaré duality map is bijective in these degrees, and the cohomology of
these degrees is finitely generated.

## Main results

* `Manifold.IsFundamentalCycle.mem_singularCoboundaries_of_capChain_eq_boundary`: injectivity.
-/

open CategoryTheory Simplicial Opposite Finsupp AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A cochain on maps of the standard simplex which is the coboundary of a cochain is, read on
singular simplices, a coboundary. -/
theorem mem_singularCoboundariesB_of_coboundary_eq {k : ℕ} {φ : singularCochain X ℤ (k + 1)}
    {g : Canon.SingularSimplex X k → ℤ}
    (h : (Canon.EdgeTwist.trivial X ℤ).coboundary k g = fun σ => φ (SingularSimplex.ofMap σ)) :
    φ ∈ singularCoboundariesB ℤ X ℤ (k + 1) := by
  refine mem_singularCoboundaries_succ_iff.2 ⟨fun s => g (SingularSimplex.toMap s), funext fun s => ?_⟩
  have h' := congrFun (coboundary_comp_ofMap (R := ℤ)
    (fun s => g (SingularSimplex.toMap s))) (SingularSimplex.toMap s)
  simp only [SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h'
  exact (h'.symm.trans (congrFun h _)).trans (congrArg φ (SingularSimplex.ofMap_toMap s))

/-- The cap product of a cocycle by back faces is, up to a boundary, the cap product on maps of
the standard simplex with the reversed cocycle, with the sign of the two degrees. -/
theorem exists_boundary_eq_mapChain_capChain_sub {m p q : ℕ} (h : q + p + 1 = m + 1)
    {μ : singularChain X (m + 1)} (hμ : singularChainBoundary X (m + 1) μ = 0)
    {α : singularCochain X ℤ p} (hα : α ∈ singularCocyclesB ℤ X ℤ p) :
    ∃ v, (Canon.EdgeTwist.trivial X ℤ).boundary (q + 1) v =
      mapChain (q + 1) (capChain (q + 1) p (m + 1) α μ) -
        (-1 : ℤ) ^ ((q + 1) * p) • (Canon.EdgeTwist.trivial X ℤ).cap
          (show p + (q + 1) = m + 1 by omega)
          (fun σ => reversal p α (SingularSimplex.ofMap σ)) (mapChain (m + 1) μ) := by
  have hrev : (Canon.EdgeTwist.trivial X ℤ).coboundary p
      (fun σ => reversal p α (SingularSimplex.ofMap σ)) = 0 := by
    rw [coboundary_comp_ofMap]
    exact funext fun σ =>
      congrFun (mem_singularCocycles_iff.1 (reversal_mem_singularCocycles hα)) _
  obtain rfl : m = p + q := by omega
  have hμ' : (Canon.EdgeTwist.trivial X ℤ).boundary (p + q) (mapChain (p + q + 1) μ) = 0 := by
    rw [← mapChain_boundary, hμ, map_zero]
  have hf : singularChainBoundary X (q + 1)
      (frontCapChain p (q + 1) (p + q + 1) (reversal p α) μ) = 0 := by
    refine (mapChain q).injective ?_
    rw [mapChain_boundary, mapChain_frontCapChain (show p + (q + 1) = p + q + 1 from rfl),
      map_zero]
    have h := (Canon.EdgeTwist.trivial X ℤ).boundary_cap (k := p) (m := q)
      (fun σ => reversal p α (SingularSimplex.ofMap σ)) (mapChain (p + q + 1) μ)
    rw [Canon.EdgeTwist.trivial_inv, hrev, map_zero, LinearMap.zero_apply, hμ', map_zero,
      sub_zero, smul_zero] at h
    exact h
  obtain ⟨v, hv⟩ := exists_boundary_eq_capChain_sub_frontCap q p (p + q) (by omega)
    (mem_singularCocycles.1 hα) hμ hf
  refine ⟨mapChain (q + 2) v, ?_⟩
  rw [← mapChain_boundary, hv, map_sub, map_zsmul,
    mapChain_frontCapChain (show p + (q + 1) = p + q + 1 from rfl)]

end AlgebraicTopology

namespace Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
  {o : Orientation (𝓡 n) M} {μ : singularChain M n}

/-- A fundamental cycle of a closed manifold is a cycle, and capping with it is acyclic. -/
theorem IsFundamentalCycle.boundary_eq_zero_and_isAcyclicOn {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M] [IsManifold (𝓡 (m + 2)) 1 M]
    {o : Orientation (𝓡 (m + 2)) M} {μ : singularChain M (m + 2)}
    (hμ : IsFundamentalCycle o μ) :
    singularChainBoundary M (m + 2) μ = 0 ∧
      Canon.manifoldBoundary (m + 2) M = ∅ ∧
      ∃ hW : (Canon.EdgeTwist.trivial M ℤ).boundary (m + 1) (mapChain (m + 2) μ) ∈
          Canon.twistedWithin ℤ (Canon.manifoldBoundary (m + 2) M) (m + 1),
        ((Canon.EdgeTwist.trivial (Set.univ : Set M) ℤ).capTheory (mapChain (m + 2) μ)
          isOpen_univ hW).IsAcyclicOn Set.univ := by
  refine ⟨?_, Canon.manifoldBoundary_eq_empty_iff.2
    Canon.manifoldInterior_eq_univ_of_chartedSpace, ?_⟩
  · have h := hμ.2.1
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set M))) h h
  · obtain ⟨hW, hac⟩ := hμ.toOther.isAcyclicOn_capTheory (m := m) ℤ
    simp only [← mapChain_eq_scalarChain] at hW hac
    exact ⟨hW, hac⟩

/-- **Injectivity of Poincaré duality**: a cocycle of positive degree whose cap product with a
fundamental cycle of a closed oriented manifold is a boundary of positive degree is a
coboundary. -/
theorem IsFundamentalCycle.mem_singularCoboundaries_of_capChain_eq_boundary
    (hμ : IsFundamentalCycle o μ) {p q : ℕ} (h : q + 1 + (p + 1) = n)
    {α : singularCochain M ℤ (p + 1)} (hα : α ∈ singularCocyclesB ℤ M ℤ (p + 1))
    (hb : ∃ a, singularChainBoundary M (q + 2) a = capChain (q + 1) (p + 1) n α μ) :
    α ∈ singularCoboundariesB ℤ M ℤ (p + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨q + p, by omega⟩
  obtain ⟨hμb, -, hW, hac⟩ := hμ.boundary_eq_zero_and_isAcyclicOn
  have hμ0 : (Canon.EdgeTwist.trivial M ℤ).boundary (m + 1) (mapChain (m + 2) μ) = 0 := by
    rw [← mapChain_boundary, hμb, map_zero]
  obtain ⟨v, hv⟩ := exists_boundary_eq_mapChain_capChain_sub (m := m + 1) (q := q)
    (show q + (p + 1) + 1 = m + 1 + 1 by omega) hμb hα
  obtain ⟨a, ha⟩ := hb
  have hrev : reversal (p + 1) α ∈ singularCocyclesB ℤ M ℤ (p + 1) :=
    reversal_mem_singularCocycles hα
  obtain ⟨g, hg⟩ := Canon.EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary (k := p)
    (j := q + 1) hμ0 hac (show p + 1 + (q + 1) = m + 1 + 1 by omega)
    (φ := fun σ => reversal (p + 1) α (SingularSimplex.ofMap σ))
    (by
      rw [coboundary_comp_ofMap]
      exact funext fun σ => congrFun (mem_singularCocycles_iff.1 hrev) _)
    ⟨(-1 : ℤ) ^ ((q + 1) * (p + 1)) • (mapChain (q + 2) a - v), by
      rw [map_zsmul, map_sub, hv, ← mapChain_boundary, ha, sub_sub_cancel, smul_smul, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul]⟩
  have h1 := Submodule.sub_mem _ (mem_singularCoboundariesB_of_coboundary_eq hg)
    (reversal_sub_mem_singularCoboundaries hα)
  rwa [sub_sub_cancel] at h1

end Manifold

end

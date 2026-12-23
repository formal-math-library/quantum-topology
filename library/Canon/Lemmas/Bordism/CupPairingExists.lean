/-
The cup product pairing of a closed oriented manifold exists and is unique.
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Existence and uniqueness of the cup product pairing

The value `⟨φ ∪ ψ, z⟩` of two cocycles on a fundamental cycle depends only on the classes of `φ`,
`ψ` and `z`.

## Main results

* `BordismB.ClosedOrientedManifold.existsUnique_cupPairing`: a closed oriented manifold has exactly
  one cup product pairing in each pair of complementary degrees.
-/

open AlgebraicTopology Module

namespace BordismB.ClosedOrientedManifold

/-- **A closed oriented manifold has exactly one cup product pairing** in each pair of complementary
degrees, with coefficients in any commutative ring: the choice of the fundamental cycle does not
matter. -/
theorem existsUnique_cupPairing {p q : ℕ} (M : ClosedOrientedManifold (p + q)) (R : Type*)
    [CommRing R] : ∃! β, M.IsCupPairing R β := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace M.orientation
    finrank_euclideanSpace_fin
  have h0 : ∀ θ ∈ singularCoboundariesB R M.carrier R (p + q),
      Finsupp.linearCombination ℤ θ z = 0 := by
    have h : ∀ (n : ℕ) (c : singularChain M.carrier n), singularChainBoundary M.carrier n c = 0 →
        ∀ θ ∈ singularCoboundariesB R M.carrier R n, Finsupp.linearCombination ℤ θ c = 0 := by
      rintro (- | n) c hc θ hθ
      · rw [mem_singularCoboundaries_zero.mp hθ, Finsupp.linearCombination_zero,
          LinearMap.zero_apply]
      · obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hθ
        rw [linearCombination_singularCoboundary_eq, hc, map_zero]
    exact h _ z hz.boundary_eq_zero
  let E : singularCochain M.carrier R (p + q) →ₗ[R] R :=
    { toFun := fun θ => Finsupp.linearCombination ℤ θ z
      map_add' := fun θ θ' => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
          Finset.sum_add_distrib]
      map_smul' := fun r θ => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, RingHom.id_apply,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _ }
  let P : singularCocyclesB R M.carrier R p →ₗ[R] singularCocyclesB R M.carrier R q →ₗ[R] R :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of M.carrier)) (LinearMap.mul R R) p q).compr₂
      E).domRestrict₁₂ _ _
  refine ⟨P.liftQ₂ _ _ (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      h0 _ (cochainCup_mem_singularCoboundaries_left (LinearMap.mul R R) hφ ψ.2)))
    (fun ψ hψ => LinearMap.mem_ker.2 (LinearMap.ext fun φ =>
      h0 _ (cochainCup_mem_singularCoboundaries_right (LinearMap.mul R R) φ.2 hψ))),
    ⟨z, hz, fun φ ψ => rfl⟩, ?_⟩
  rintro β ⟨z', hz', hβ⟩
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  refine (hβ φ ψ).trans (sub_eq_zero.1 ?_)
  change _ - Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z = 0
  rw [← map_sub, ← hw, ← linearCombination_singularCoboundary_eq (R := R),
    mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul R R) φ.2 ψ.2),
    Finsupp.linearCombination_zero, LinearMap.zero_apply]

end BordismB.ClosedOrientedManifold

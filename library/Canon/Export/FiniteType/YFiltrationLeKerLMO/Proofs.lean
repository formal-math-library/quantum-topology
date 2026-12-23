/-
Proof that the parts of the LMO invariant are of finite type.
-/
import Canon.Export.FiniteType.YFiltrationLeKerLMO.Statements
import Canon.LMO.Universal.Proofs

/-!
# The parts of the LMO invariant are of finite type: proof

The first half of universality, read at the single degree `N`.
-/

open scoped Manifold

namespace Export

open Jacobi

/-- The LMO invariant exists as a linear map, and its part of degree `N` vanishes on the Y-graph
filtration above `2 N`.

Route: Le's degree bound, `Canon.yGraphFiltration_le_ker_lmo`, entering through the first clause
of `LMO.omegaSeries_universal_proved` at the degree `d - 1`; a linear form on the truncation
separates the part of degree `N`. The existence and the uniqueness of values come from the same
theorem. -/
theorem yFiltration_le_ker_lmo_proved :
    (∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
        LMO.IsValue M (Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)))) ∧
      ∀ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
        (∀ (M : BordismB.ClosedOrientedManifold 3)
          (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
          LMO.IsValue M (Space.Completed.baseChange (algebraMap ℚ ℂ)
            (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)))) →
        ∀ N d : ℕ, 2 * N < d → Manifold3.yFiltration ℚ d ≤
          LinearMap.ker (GradedCompletion.component (Space.degreePart ℚ) N ∘ₗ Z) := by
  refine ⟨?_, fun Z hZ N d hd => ?_⟩
  · obtain ⟨hex, ⟨W, hW⟩, -⟩ := LMO.omegaSeries_universal_proved
    refine ⟨W, fun M hM => ?_⟩
    obtain ⟨z, hz⟩ := hex M hM
    rwa [hW M hM z hz]
  have hZ' : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
      LMO.IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
        (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z := by
    obtain ⟨-, ⟨W, hW⟩, -⟩ := LMO.omegaSeries_universal_proved
    exact fun M hM z hz => (hW M hM _ (hZ M hM)).symm.trans (hW M hM z hz)
  intro x hx
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun g => ?_
  let D := GradedCompletion.degreeGE (Space.degreePart ℚ) (e / 2 + 1)
  have hD : D ≤ LinearMap.ker (g ∘ₗ GradedCompletion.component (Space.degreePart ℚ) N) := by
    intro y hy
    simp only [D, GradedCompletion.degreeGE, Submodule.mem_iInf, LinearMap.mem_ker] at hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hy N (Finset.mem_range.2 (by omega)), map_zero]
  exact ((LMO.omegaSeries_universal_proved.2.2 Z hZ' e).1 (D.liftQ _ hD)).2 hx

end Export

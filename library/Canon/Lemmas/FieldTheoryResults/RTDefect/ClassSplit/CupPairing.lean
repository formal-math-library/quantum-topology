/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# Intersection forms of surfaces

## Main results

* `FieldTheoryResults.RTDefect.exists_isCupPairing`: every closed surface has an intersection form.
-/

open scoped Manifold ContDiff
open BordismB AlgebraicTopology

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- A closed oriented surface has an intersection form. -/
theorem exists_isCupPairing (S : ClosedOrientedManifold 2) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      S.IsCupPairing (p := 1) (q := 1) ℝ β := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  have hexact : ∀ θ ∈ singularCoboundariesB ℝ S.carrier ℝ (1 + 1),
      Finsupp.linearCombination ℤ θ z = 0 := by
    intro θ hθ
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hθ
    rw [linearCombination_singularCoboundary_eq, Manifold.IsFundamentalCycle.boundary_eq_zero hz,
      map_zero]
  let Q : singularCocyclesB ℝ S.carrier ℝ 1 →ₗ[ℝ] singularCocyclesB ℝ S.carrier ℝ 1 →ₗ[ℝ] ℝ :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of S.carrier)) (LinearMap.mul ℝ ℝ) 1 1).compr₂
      (Manifold.IntersectionForm.chainEval z)).domRestrict₁₂ _ _
  exact ⟨Q.liftQ₂ _ _
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hexact _ (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℝ ℝ) hφ ψ.2)))
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hexact _ (cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℝ ℝ) ψ.2 hφ))),
    z, hz, fun φ ψ => rfl⟩

end FieldTheoryResults.RTDefect

end

import Canon.Bridge.Proofs.HigherBord.Families.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Tuples over a space of parameters in finitely many coordinates

The vertical tangent spaces of a family with heights in the first `N` coordinates are the images
of its tangent spaces there, so being submersive over the intervals is checked in `ℝ^N × ℝ^d`.

## Main results

* `HigherBord.paramTangent_paramIncl`
-/

open Set Canon.Bordism

namespace HigherBord

variable {n d N : ℕ} {P : Type}

theorem paramIncl_eq (q : ((Fin N → ℝ) × (Fin d → ℝ)) × P) :
    paramIncl N q = (inclLinear d N q.1, q.2) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
  by_cases h : j < N <;> simp [paramIncl, inclLinear, h]

/-- Points with heights in the first `N` coordinates are included from there. -/
theorem paramIncl_projLinear {p : Canon.Bordism.Ambient d × P}
    (h : ∀ j, N ≤ j → p.1.1 j = 0) : paramIncl N (projLinear d N p.1, p.2) = p := by
  obtain ⟨q, rfl⟩ := exists_paramIncl h
  rw [paramIncl_eq, paramIncl_eq, projLinear_inclLinear]

/-- The vertical tangent spaces of a set with heights in the first `N` coordinates are the images
of its tangent spaces there. -/
theorem paramTangent_paramIncl {M : Set (Canon.Bordism.Ambient d × P)}
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) (q : ((Fin N → ℝ) × (Fin d → ℝ)) × P) :
    paramTangent M (paramIncl N q) = (Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q.2) ∈ paramIncl N ⁻¹' M} q.1)).map
        (inclLinear d N).toLinearMap := by
  have hfib : {e | (e, (paramIncl N q).2) ∈ M} =
      inclLinear d N '' {v | (v, q.2) ∈ paramIncl N ⁻¹' M} := by
    refine subset_antisymm (fun e he ↦ ?_) (image_subset_iff.2 fun v hv ↦ ?_)
    · have he' : (e, q.2) ∈ M := he
      refine ⟨projLinear d N e, ?_, ?_⟩
      · show paramIncl N (projLinear d N e, q.2) ∈ M
        rwa [paramIncl_projLinear (hN _ he')]
      · have := congrArg Prod.fst (paramIncl_projLinear (N := N) (hN _ he'))
        rwa [paramIncl_eq] at this
    · have hv' : paramIncl N (v, q.2) ∈ M := hv
      rw [paramIncl_eq] at hv'
      exact hv'
  rw [paramTangent, hfib, show (paramIncl N q).1 = inclLinear d N q.1 by rw [paramIncl_eq],
    tangentConeAt_image _ _ projLinear_inclLinear, Submodule.map_span]
  rfl

end HigherBord

/-
Closed forms on pairs of points with small integrals over small spheres.
-/
import Canon.Lemmas.FieldTheoryResults.BV.BlownGlue
import Canon.Lemmas.FieldTheoryResults.BV.PropagatorFacts

/-!
# Splitting closed forms on pairs of points

## Main results

* `FieldTheoryResults.BV.exists_eq_regular_add_extDeriv`: a closed form on the pairs of distinct points whose
  integrals over small spheres tend to zero is a smooth closed form plus an exact form.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)}

/-- The difference less the products splits. -/
theorem exists_eq_regular_add_extDeriv {δ : P.PairForm (m + 1)} (hδ : IsAdmissible P univ δ)
    (hδd : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) δ z = 0)
    (hlim : ∀ y, (𝓡∂ (m + 1 + 1)).IsInteriorPoint y → Tendsto (fun s => chartSign P y *
      Manifold.integral (𝓡 (m + 1)) (Manifold.sphereOrientation (m + 1))
        (Manifold.pullback (𝓡 (m + 1)) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
          (spherePair P y s) δ)) (𝓝[>] 0) (𝓝 0)) :
    ∃ σ ∈ pairForms P (m + 1), Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) σ = 0 ∧
      ∃ β, IsAdmissible P univ β ∧ ∀ z : P.M × P.M, z.1 ≠ z.2 →
        δ z = σ z + Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) β z := by
  set II := (𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))
  obtain ⟨O, -, hO, -, σ, hσ, β, hβ, he⟩ := exists_splitsOn_of_tendsto (τ := 0) isOpen_univ hδ
    ⟨isSmoothFormOn_zero,
      vanishesOnParts_iff.2 ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩⟩
    (fun z _ hne => hδd z hne) (fun y hy _ => hlim y hy) isCompact_univ subset_rfl
  obtain rfl : O = univ := univ_subset_iff.1 hO
  have hU : IsOpen (univ ∩ {z : P.M × P.M | z.1 ≠ z.2}) := isOpen_inter_offDiagonal isOpen_univ
  refine ⟨σ, hσ.mem_pairForms, funext fun z => ?_, β, hβ, fun z hne => he z (mem_univ z) hne⟩
  refine eq_of_eq_offDiagonal isOpen_univ (hσ.smooth.extDeriv isOpen_univ) isSmoothFormOn_zero
    (fun z _ hne => ?_) (mem_univ z)
  have heq : ∀ y ∈ univ ∩ {z : P.M × P.M | z.1 ≠ z.2},
      σ y = (δ - Manifold.extDeriv II β) y := fun y hy => by
    rw [Pi.sub_apply, he y hy.1 hy.2, add_sub_cancel_right]
  rw [Manifold.extDeriv_congr_of_eqOn hU heq ⟨mem_univ z, hne⟩,
    hδ.smooth.1.extDeriv_sub (hβ.smooth.1.extDeriv hU) ⟨mem_univ z, hne⟩, hδd z hne,
    Manifold.extDeriv_extDeriv_apply hU hβ.smooth.1 ⟨mem_univ z, hne⟩, sub_self]
  rfl

end FieldTheoryResults.BV

end

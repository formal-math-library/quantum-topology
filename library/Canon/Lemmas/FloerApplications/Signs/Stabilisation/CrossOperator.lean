/-
The constant normal form of a crossing is bijective on decaying sections.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends

/-!
# The normal form of a crossing

The operator `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + i diag c ξ` with constant angles, none a multiple of `π`, is
injective with index zero, so it carries the decaying sections with real values on the edges
bijectively onto the decaying right-hand sides.

## Main results

* `FarFloer.Signs.isPotential_const`: a constant is a potential.
* `FarFloer.Signs.existsUnique_modelOperator_const`: the equation has one solution.
-/

open scoped ContDiff ENNReal
open Set HeegaardFloer MeasureTheory FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {c : Fin d → ℝ}

/-- A constant is a potential. -/
theorem isPotential_const (c : Fin d → ℝ) : IsPotential c c fun _ => diagI c :=
  isPotential_of_endLimits contDiffOn_const (EndLimit.const _ _) (EndLimit.const _ _)

/-- **The normal form of a crossing is bijective.** -/
theorem existsUnique_modelOperator_const (hc : IsGeneric c) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) :
    ∃! ξ, ξ ∈ stripSections d ∧ modelOperator (fun _ => diagI c) ξ = f := by
  have hS := isPotential_const c
  have hR := (stripModel d).realises c c _ hc hc hS
  have hL := (stripModel d).isFredholm c c _ hc hc hS
  set L := modelMap d (fun _ => diagI c)
  have hinj : Function.Injective L := by
    obtain ⟨C, hC⟩ := CR.exists_norm_le_crOperator_const two_lt_four four_ne_top c hc
    refine (injective_iff_map_eq_zero L).2 fun ξ hξ => norm_le_zero_iff.1 ?_
    have e : L = CR.crOperator (fun _ => diagI c) :=
      TR.linOperator_eq_crOperator (fun x _ v => by simp [Gauge.mulI])
        hS.contDiffOn.continuousOn ⟨‖diagI c‖, fun x _ => le_rfl⟩
    refine (hC ξ).trans (le_of_eq ?_)
    rw [show CR.crOperator (CR.diagTerm fun k _ => c k) ξ = L ξ by rw [e]; rfl, hξ, norm_zero,
      mul_zero]
  have hsurj : Function.Surjective L := by
    have hi : L.toLinearMap.index = 0 :=
      ((isFredholm_index_modelOperator two_lt_four four_ne_top hc hc hS).2).trans (sub_self _)
    have := hL.finite_coker
    rw [LinearMap.index_of_injective (f := L.toLinearMap) hinj, neg_eq_zero,
      Int.natCast_eq_zero, Module.finrank_zero_iff] at hi
    exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hi)
  obtain ⟨w, hw⟩ := hsurj ((realisation d).tgt ⟨f, hf⟩)
  obtain ⟨u, rfl⟩ := hR.regular w ⟨f, hf⟩ hw
  have hu : modelOperator (fun _ => diagI c) (u : ℝ × ℝ → Fin d → ℂ) = f := by
    have h := (hR.comm u).symm.trans hw
    exact congrArg Subtype.val ((realisation d).tgt_injective h)
  refine ⟨u, ⟨u.2, hu⟩, fun η ⟨hη, he⟩ => ?_⟩
  have h : L ((realisation d).emb ⟨η, hη⟩) = L ((realisation d).emb u) := by
    rw [hR.comm, hR.comm]
    exact congrArg _ (Subtype.ext (he.trans hu.symm))
  exact congrArg Subtype.val ((realisation d).emb_injective (hinj h))

end FarFloer.Signs

end

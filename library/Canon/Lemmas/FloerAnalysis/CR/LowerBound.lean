/-
A lower bound of a Cauchy-Riemann operator on smooth maps passes to the whole space of sections.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space

/-!
# Lower bounds by density

If the jets of a class of maps are dense in a space of sections and the Cauchy-Riemann operator is
bounded below on that class, it is bounded below on the space.

## Main results

* `FloerAnalysis.CR.norm_le_crOperator_of_dense`.
-/

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- A bound `‖(u, ∂u)‖ ≤ C ‖∂u/∂s + i ∂u/∂t + A u‖` in `L^p` of the strip for a class of maps
whose jets are dense among the sections is a bound `‖ξ‖ ≤ C ‖D ξ‖` for all sections. -/
theorem norm_le_crOperator_of_dense {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hAb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ C)
    {𝒮 : Set (ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))} {C : ℝ≥0}
    (hmem : ∀ j ∈ 𝒮, MemLp j p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hbound : ∀ j ∈ 𝒮, eLpNorm j p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≤
      C * eLpNorm (fun x => (j x).2.1 + Complex.I • (j x).2.2 + A x (j x).1) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (ξ : stripBoundarySpace F₀ F₁ p)
    (hdense : ∃ j : ℕ → ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ), (∀ n, j n ∈ 𝒮) ∧
      Tendsto (fun n => eLpNorm (j n - ⇑(jet ξ)) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) atTop (𝓝 0)) :
    ‖ξ‖ ≤ C * ‖crOperator A ξ‖ := by
  obtain ⟨j, hj, hlim⟩ := hdense
  set f := fun n => (hmem _ (hj n)).toLp (j n) with hf
  have hfl : Tendsto f atTop (𝓝 (jet ξ)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlim.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hmem _ (hj n)).coeFn_toLp] with x hx
    simp [hf, hx]
  have hle : ∀ n, ‖f n‖ ≤ C * ‖coeffMap (fun x => crJet (A x)) (f n)‖ := fun n => by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal C, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) ?_
    rw [eLpNorm_congr_ae (hmem _ (hj n)).coeFn_toLp]
    refine (hbound _ (hj n)).trans (le_of_eq ?_)
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeffMap_ae_eq (continuousOn_crJet hA) (exists_bound_crJet hAb) (f n),
      (hmem _ (hj n)).coeFn_toLp] with x h₁ h₂
    rw [h₁, crJet_apply, h₂]
  exact le_of_tendsto_of_tendsto' hfl.norm
    ((((coeffMap fun x => crJet (A x)).continuous.tendsto _).comp hfl).norm.const_mul _) hle

end FloerAnalysis.CR

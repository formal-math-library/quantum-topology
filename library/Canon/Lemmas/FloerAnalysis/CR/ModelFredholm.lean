/-
The diagonal model operators are Fredholm, given their bound at constant coefficients.
-/
import Canon.Lemmas.FloerAnalysis.CR.EndsEstimate
import Canon.Lemmas.FloerAnalysis.CR.ModelIndex
import Canon.Lemmas.FloerAnalysis.CR.ModelTerm
import Canon.Lemmas.FloerAnalysis.LP.StripMember

/-!
# The diagonal models are Fredholm

If the operators with constant coefficients outside `π ℤ` are bounded below, cutting off to the two
ends gives the closed range that the mode count needs.

## Main results

* `FloerAnalysis.CR.exists_norm_le_dbar_add`: the estimate of the strip for sections.
* `FloerAnalysis.CR.isFredholm_index_diagTerm_of_bound`: the models are Fredholm with their index.
-/

open scoped ENNReal ContDiff
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The norm of a section with real boundary values is bounded by `∂/∂s + i ∂/∂t` and by the
section itself in `L^p`. -/
theorem exists_norm_le_dbar_add (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ C, ∀ ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p,
      ‖ξ‖ ≤ C * (‖crOperator (fun _ => 0) ξ‖ +
        ‖zeroOrder (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ‖) := by
  obtain ⟨ε, hε, K, hK⟩ := LP.exists_eLpNorm_realStrip_le hp hp' d (le_refl (0 : ℝ))
  refine ⟨K, fun ξ => ?_⟩
  have h := hK (fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (fun _ => 0)
    continuousOn_const continuousOn_const (fun x _ v => by simp; positivity)
    (fun x _ => norm_zero.le) (jet ξ) ξ.2
  have e₁ : eLpNorm (fun x => (jet ξ x).2.1 +
      (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (jet ξ x).2.2 +
        (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (jet ξ x).1) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) =
      ENNReal.ofReal ‖crOperator (fun _ => 0) ξ‖ := by
    rw [ofReal_norm, Lp.enorm_def]
    refine eLpNorm_congr_ae (((isCauchyRiemannOperator_crOperator continuousOn_const
      ⟨0, fun _ _ => norm_zero.le⟩ ξ).trans ?_).symm)
    exact Filter.Eventually.of_forall fun x => by simp
  have e₂ : eLpNorm (fun x => (jet ξ x).1) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) =
      ENNReal.ofReal ‖zeroOrder (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ‖ := by
    rw [ofReal_norm, Lp.enorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [zeroOrder_ae_eq continuousOn_const
      ⟨1, fun _ _ => ContinuousLinearMap.norm_id_le⟩ ξ, rep_ae_eq ξ] with x h₁ h₂
    rw [h₁, ← h₂]
    rfl
  rw [e₁, e₂, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg, ← Lp.enorm_def, ← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The diagonal models are Fredholm, with the index that counts the multiples of `π` crossed,
given that those with constant coefficients outside `π ℤ` are bounded below. -/
theorem isFredholm_index_diagTerm_of_bound
    [CompleteSpace
      (stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hrep : HasEquicontinuousReps (fun _ => realSubspace d) (fun _ => realSubspace d) p)
    (hconst : ∀ c : Fin d → ℝ, (∀ k, ∀ n : ℤ, c k ≠ n * Real.pi) →
      ∃ C, ∀ ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p,
        ‖ξ‖ ≤ C * ‖crOperator (diagTerm fun k _ => c k) ξ‖)
    {κ : Fin d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ} (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T) (ha : ∀ k, ∀ n : ℤ, a k ≠ n * Real.pi)
    (hb : ∀ k, ∀ n : ℤ, b k ≠ n * Real.pi) :
    (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
        (diagTerm κ)).IsFredholm ∧
      (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
        (diagTerm κ)).toLinearMap.index =
          ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ := by
  obtain ⟨hc, hcb⟩ := diagTerm_props hend
  refine isFredholm_index_diagTerm_of_isClosed_range hp' hrep hκ hend ha hb
    (semiFredholm_of_ends (Sp := fun _ => diagTerm (fun k _ => b k) (0, 0))
      (Sm := fun _ => diagTerm (fun k _ => a k) (0, 0)) hc hcb continuousOn_const
      continuousOn_const (fun ε hε => ⟨T, fun x _ hxT => ?_⟩)
      (fun ε hε => ⟨-T, fun x _ hxT => ?_⟩) (exists_norm_le_dbar_add hp.le hp') ?_ ?_
      fun B hB hBb hB0 => isCompactOperator_zeroOrder hrep hB hBb hB0).2
  · have e : diagTerm κ x = diagTerm (fun k _ => b k) (0, 0) :=
      ContinuousLinearMap.ext fun v => funext fun k => by simp [(hend k).right _ hxT]
    simp [e, hε.le]
  · have e : diagTerm κ x = diagTerm (fun k _ => a k) (0, 0) :=
      ContinuousLinearMap.ext fun v => funext fun k => by simp [(hend k).left _ hxT]
    simp [e, hε.le]
  · exact hconst b hb
  · exact hconst a ha

end FloerAnalysis.CR

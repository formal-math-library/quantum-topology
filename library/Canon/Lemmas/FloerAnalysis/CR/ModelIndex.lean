/-
The index of a diagonal Cauchy-Riemann operator on the strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.ModelCokernel
import Canon.Lemmas.FloerAnalysis.CR.ModelTerm
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# The index of the diagonal models

The operator `∂/∂s + i ∂/∂t + i diag (κ_k t)` with real boundary values, with `κ_k` equal to `a_k`
near `-∞` and to `b_k` near `+∞`, none in `π ℤ`, is Fredholm of index
`∑ ⌊b_k / π⌋ - ∑ ⌊a_k / π⌋` as soon as its range is closed.

## Main result

* `FloerAnalysis.CR.isFredholm_index_diagTerm_of_isClosed_range`.
-/

open scoped ENNReal ContDiff
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A diagonal model with closed range is Fredholm, and its index counts the multiples of `π`
crossed by the coefficients. -/
theorem isFredholm_index_diagTerm_of_isClosed_range
    [CompleteSpace
      (stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p)]
    (hp' : p ≠ ⊤)
    (hrep : HasEquicontinuousReps (fun _ => realSubspace d) (fun _ => realSubspace d) p)
    {κ : Fin d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ} (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T) (ha : ∀ k, ∀ n : ℤ, a k ≠ n * Real.pi)
    (hb : ∀ k, ∀ n : ℤ, b k ≠ n * Real.pi)
    (hclosed : IsClosed ((crOperator (F₀ := fun _ => realSubspace d)
      (F₁ := fun _ => realSubspace d) (p := p) (diagTerm κ)).range :
        Set (Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))))) :
    (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
        (diagTerm κ)).IsFredholm ∧
      (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
        (diagTerm κ)).toLinearMap.index =
          ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ := by
  obtain ⟨hc, hbound⟩ := diagTerm_props hend
  have hD := isCauchyRiemannOperator_crOperator (F₀ := fun _ => realSubspace d)
    (F₁ := fun _ => realSubspace d) (p := p) hc hbound
  have hA : ∀ x v k, diagTerm κ x v k = Complex.I * (κ k x.2 : ℂ) * v k := fun x v k => by
    rw [diagTerm_apply, mul_comm Complex.I]
  have hR : ∀ v, v ∈ realSubspace d ↔ ∀ k, (v k).im = 0 := fun v => mem_realSubspace
  have ha' : ∀ k (n : ℤ), Real.pi * n + a k ≠ 0 := fun k n h => ha k (-n) (by push_cast; linarith)
  have hb' : ∀ k (n : ℤ), Real.pi * n + b k ≠ 0 := fun k n h => hb k (-n) (by push_cast; linarith)
  have hbd : ∀ (ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p)
      (u : ℝ × ℝ → Fin d → ℂ), ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u →
      ∃ M, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖u x‖ ≤ M := fun ξ u hu he => by
    obtain ⟨⟨C, hC⟩, -⟩ := hrep
    exact ⟨C * ‖ξ‖, fun x hx => by rw [← rep_eqOn ξ hu he hx]; exact hC ξ x hx⟩
  obtain ⟨hkf, hk⟩ := finrank_ker_diagonal hκ hend ha' hb' hA hD hR hbd
  obtain ⟨hqf, hq⟩ := finrank_quotient_range_diagonal hp' hκ hend ha' hb' hA hD hR hbd hclosed
  refine ⟨isFredholm_of_semiFredholm hkf hclosed hqf, ?_⟩
  rw [LinearMap.index_eq_finrank_sub, hk, hq, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  omega

end FloerAnalysis.CR

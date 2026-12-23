/-
Reduction of the index theorem for Cauchy-Riemann operators on the strip to the diagonal models.
-/
import Canon.Lemmas.FloerAnalysis.CR.CompactOperator
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.CR.GaugeField
import Canon.Lemmas.FloerAnalysis.CR.GaugeIso
import Canon.Lemmas.FloerAnalysis.CR.ModelTerm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# From the diagonal models to general Cauchy-Riemann operators on the strip

A change of frame turns the operator with moving totally real boundary conditions into one with
real boundary values whose term of order zero tends to diagonal ones at the ends; the latter
differs from a diagonal model by a compact operator.

## Main results

* `FloerAnalysis.CR.exists_isFredholm_index_of_models`: the index theorem, given the model
  operators.
-/

open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The coefficient that moves smoothly from `a` on the left of `-1` to `b` on the right of `1`. -/
theorem hasEndValues_ramp (a b : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    HasEndValues (fun t => a + Real.smoothTransition ((t + 1) / 2) * (b - a)) a b T where
  continuous := continuous_const.add ((Real.smoothTransition.continuous.comp
    ((continuous_id.add continuous_const).div_const 2)).mul continuous_const)
  nonneg := zero_le_one.trans hT
  left t ht := by
    simp [Real.smoothTransition.zero_of_nonpos (show (t + 1) / 2 ≤ 0 by linarith)]
  right t ht := by
    simp [Real.smoothTransition.one_of_one_le (show 1 ≤ (t + 1) / 2 by linarith)]

/-- The index theorem for Cauchy-Riemann operators on the strip, given that the model operators
`∂/∂s + i ∂/∂t + i diag (κ k t)` with real boundary values are Fredholm with the index that
counts the multiples of `π` crossed. -/
theorem exists_isFredholm_index_of_models (hd : 1 ≤ d)
    [CompleteSpace
      (stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p)]
    (hrep : HasEquicontinuousReps (fun _ => realSubspace d) (fun _ => realSubspace d) p)
    (hmodel : ∀ (κ : Fin d → ℝ → ℝ) (a b : Fin d → ℝ) (T : ℝ),
      (∀ k, ContDiff ℝ ∞ (κ k)) → (∀ k, HasEndValues (κ k) (a k) (b k) T) →
      (∀ k, ∀ n : ℤ, a k ≠ n * Real.pi) →
      (∀ k, ∀ n : ℤ, b k ≠ n * Real.pi) →
      (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
          (diagTerm κ)).IsFredholm ∧
        (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
          (diagTerm κ)).toLinearMap.index =
            ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋)
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₀ : IsTotallyRealPath F₀) (h₁ : IsTotallyRealPath F₁) {θp θm : Fin d → ℝ}
    (hθp : HasEndAngles F₀ F₁ atTop θp) (hθm : HasEndAngles F₀ F₁ atBot θm)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hA' : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ C)
    (hA₀ : ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| → ‖A x‖ ≤ ε) :
    ∃ (a₀ a₁ : ℝ) (D : stripBoundarySpace F₀ F₁ p →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      IsArgumentChange F₀ a₀ ∧ IsArgumentChange F₁ a₁ ∧ IsCauchyRiemannOperator A D ∧
        D.IsFredholm ∧
        (D.toLinearMap.index : ℝ) = (a₁ - a₀ - ∑ k, θp k + ∑ k, θm k) / Real.pi := by
  obtain ⟨a₀, a₁, φm, φp, G, G', C, T, ha₀, ha₁, hφm, hφp, hind, hG, hG', hinv, hinv', hI, hb,
    hb', hG0, hG1, hTp, hTm⟩ := exists_gauge_field hd h₀ h₁ hθp hθm
  obtain ⟨e, e', S, hS, hSb, hSeq, hconj⟩ := exists_gaugeEquiv (p := p)
    (F₀ := F₀) (F₁ := F₁) (F₀' := fun _ => realSubspace d) (F₁' := fun _ => realSubspace d)
    hG hG' hinv hinv' hI hb hb' hG0 hG1 hA hA'
  set T' := max T 1 with hT'
  set κ : Fin d → ℝ → ℝ :=
    fun k t => φm k + Real.smoothTransition ((t + 1) / 2) * (φp k - φm k) with hκ
  have hends : ∀ k, HasEndValues (κ k) (φm k) (φp k) T' := fun k =>
    hasEndValues_ramp _ _ (le_max_right _ _)
  obtain ⟨hκc, hκb⟩ := diagTerm_props hends
  obtain ⟨hF, hFi⟩ := hmodel κ φm φp T' (fun k => contDiff_const.add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).mul
      contDiff_const)) hends hφm hφp
  -- at both ends the conjugated term differs from the model by the conjugate of `A`
  have hdiff : ∀ x : ℝ × ℝ, T' ≤ |x.2| → ∀ v, (S x - diagTerm κ x) v = G' x (A x (G x v)) := by
    intro x hx v
    have key : G' x (fderiv ℝ G x (1, 0) v + Complex.I • fderiv ℝ G x (0, 1) v) =
        fun k => (κ k x.2 * Complex.I) * v k := by
      rcases le_abs.1 hx with h | h
      · rw [hTp x ((le_max_left _ _).trans h)]
        funext k
        rw [(hends k).right _ h]
      · rw [hTm x (by linarith [le_max_left T 1])]
        funext k
        rw [(hends k).left _ (by linarith)]
    rw [sub_apply, hSeq, map_add, key, diagTerm_apply]
    abel
  have h0 : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| →
      ‖S x - diagTerm κ x‖ ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hA₀ (ε / ((|C| + 1) * (|C| + 1))) (by positivity)
    refine ⟨max T' R, fun x hx hxR => ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_⟩
    rw [hdiff x ((le_max_left _ _).trans hxR) v]
    have hg : ∀ w, ‖G x w‖ ≤ (|C| + 1) * ‖w‖ := fun w => ((G x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hb x hx).1.trans (by linarith [le_abs_self C]))
        (norm_nonneg _))
    have hg' : ‖G' x‖ ≤ |C| + 1 := (hb' x hx).1.trans (by linarith [le_abs_self C])
    calc ‖G' x (A x (G x v))‖
        ≤ (|C| + 1) * (ε / ((|C| + 1) * (|C| + 1)) * ((|C| + 1) * ‖v‖)) :=
          ((G' x).le_opNorm _).trans (mul_le_mul hg' (((A x).le_opNorm _).trans
            (mul_le_mul (hR x hx ((le_max_right _ _).trans hxR)) (hg v) (norm_nonneg _)
              (by positivity))) (norm_nonneg _) (by positivity))
      _ = ε * ‖v‖ := by field_simp
  obtain ⟨hSF, hSi⟩ := isFredholm_index_eq_of_sub_tendsto hrep hS hSb hκc hκb h0 hF
  have hD : crOperator A = ((e' : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))).comp
        ((crOperator S).comp (e.symm : stripBoundarySpace F₀ F₁ p →L[ℝ]
          stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p))) := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    simpa using hconj (e.symm ξ)
  obtain ⟨hDF, hDi⟩ := isFredholm_equiv_comp hSF e.symm e'
  refine ⟨a₀, a₁, crOperator A, ha₀, ha₁, isCauchyRiemannOperator_crOperator hA hA', ?_, ?_⟩
  · rw [hD]
    exact hDF
  · rw [hD, hDi, hSi, hFi]
    exact hind

end FloerAnalysis.CR

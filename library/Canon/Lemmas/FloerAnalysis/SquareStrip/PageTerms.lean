/-
The terms of potentials on the pages of a strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalFrames
import Canon.Lemmas.FloerAnalysis.SquareStrip.SquareRealisation
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip

/-!
# Terms of potentials

A potential on the pages `[0, 1] × ℝ` gives operators on the functions on the interval in two ways:
as it stands (`IsSliceTerm`), and as a bounded function on the strip (`pageStripTerm`).

## Main results

* `FloerAnalysis.Orientation.isSliceTerm_pageStripTerm_of_eq`: **they are the same operators.**
* `FloerAnalysis.Orientation.pageStripTerm_congr`: they see the potential on the pages only.
-/

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- **The terms of a potential** are those of this potential as a bounded function. -/
theorem isSliceTerm_pageStripTerm_of_eq {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)} {t : ℝ}
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, Q (s, t) = -(I • onHermitian (A s))) :
    IsSliceTerm A (pageStripTerm 0 1 Q t) := by
  intro f g hf
  have h1 (f : IntervalFunctions d 0 1) :
      changeInterval 0 1 0 1 f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f := by
    filter_upwards [coeFn_changeInterval (α := 0) (β := 1) f, ae_restrict_mem measurableSet_Icc]
      with s h hs
    rw [h, indicator_of_mem hs]
  have h2 : pageStripTerm 0 1 Q t f =
      changeInterval 0 1 0 1 (sliceTerm 0 1 Q t f) - intervalMass 0 1 • f := by
    rw [pageStripTerm_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Lp.ext (h1 f)]
    rfl
  rw [h2]
  filter_upwards [hf, h1 (sliceTerm 0 1 Q t f), coeFn_fibreMul (timeSlice Q t) f,
    Lp.coeFn_sub (changeInterval 0 1 0 1 (sliceTerm 0 1 Q t f)) (intervalMass 0 1 • f),
    Lp.coeFn_smul (intervalMass 0 1) f, ae_restrict_mem measurableSet_Icc]
    with s h3 h4 h5 h6 h7 hs
  have h8 : Q (s, t) (hermitian d (g s)) = hermitian d (-(I • A s (g s))) := by
    rw [hQ s hs]
    change -(I • onHermitian (A s) (hermitian d (g s))) = _
    rw [onHermitian_hermitian]
    rfl
  rw [h6, Pi.sub_apply, h4, h7, Pi.smul_apply, h3, sliceTerm_apply, h5, timeSlice_apply, h3, h8,
    squarePotential_apply, ← map_smul (hermitian d), ← map_sub]
  refine congrArg _ (funext fun k => ?_)
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, real_smul]
  linear_combination -(intervalMass 0 1 : ℂ) * g s k * I_sq

/-- The terms depend on the potential on the pages only. -/
theorem pageStripTerm_congr {α β : ℝ}
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)} {t t' : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, S (s, t) = S' (s, t')) :
    pageStripTerm α β S t = pageStripTerm α β S' t' := by
  have h1 : (sliceTerm 0 1 S t : IntervalFunctions d 0 1 →L[ℝ] _) = sliceTerm 0 1 S' t' := by
    rw [← sub_eq_zero, ← norm_le_zero_iff, sliceTerm_apply, sliceTerm_apply, ← map_sub]
    exact norm_fibreMul_restrict_le le_rfl fun s hs =>
      (congrArg norm (sub_eq_zero.2 (h s hs))).trans_le norm_zero.le
  rw [pageStripTerm_apply, pageStripTerm_apply, h1]

end FloerAnalysis.Orientation

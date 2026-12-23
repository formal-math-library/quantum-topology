/-
Restriction and continuation by zero of functions on intervals.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalInverse

/-!
# Functions on two intervals

Functions on an interval are continued by zero to larger intervals and restricted to smaller ones.

## Main definition

* `FloerAnalysis.changeInterval a b α β`: from functions on `[a, b]` to functions on `[α, β]`.

## Main result

* `FloerAnalysis.changeInterval_intervalInverse`: the inverse of the derivative on `[a, b]`, for
  functions on `[α, β]`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {a b α β : ℝ}

private theorem memLp_indicator (f : IntervalFunctions d a b) :
    MemLp ((Icc a b).indicator f) 2 (volume.restrict (Icc α β)) :=
  ((memLp_indicator_iff_restrict measurableSet_Icc).2 (Lp.memLp f)).restrict _

private theorem indicator_ae_eq {f g : ℝ → EuclideanSpace ℂ (Fin d)}
    (h : f =ᵐ[volume.restrict (Icc a b)] g) :
    (Icc a b).indicator f =ᵐ[volume.restrict (Icc α β)] (Icc a b).indicator g := by
  refine ae_restrict_of_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 h] with s h1
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs, indicator_of_mem hs, h1 hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

variable (a b α β) in
/-- **Functions on `[a, b]` as functions on `[α, β]`**, zero off `[a, b]`. -/
def changeInterval : IntervalFunctions d a b →L[ℝ] IntervalFunctions d α β :=
  LinearMap.mkContinuous
    { toFun f := (memLp_indicator f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((indicator_ae_eq (Lp.coeFn_add f g)).trans
          (.of_forall fun s => congrFun (indicator_add (Icc a b) _ _) s))
      map_smul' r f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((indicator_ae_eq (Lp.coeFn_smul r f)).trans
          (.of_forall fun s => congrFun (indicator_const_smul (Icc a b) r _) s)) }
    1 fun f => by
      rw [one_mul]
      refine (Lp.norm_toLp _ (memLp_indicator (α := α) (β := β) f)).trans_le
        (ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_)
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
      exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc

theorem norm_changeInterval_le :
    ‖(changeInterval a b α β : IntervalFunctions d a b →L[ℝ] _)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem coeFn_changeInterval (f : IntervalFunctions d a b) :
    changeInterval a b α β f =ᵐ[volume.restrict (Icc α β)] (Icc a b).indicator f :=
  (memLp_indicator f).coeFn_toLp

/-- Continued functions restrict to the functions themselves. -/
theorem changeInterval_changeInterval (hI : Icc a b ⊆ Icc α β) (f : IntervalFunctions d a b) :
    changeInterval α β a b (changeInterval a b α β f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeInterval (α := a) (β := b) (changeInterval a b α β f),
    ae_restrict_of_ae_restrict_of_subset hI (coeFn_changeInterval (α := α) (β := β) f),
    ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
  rw [h1, indicator_of_mem (hI hs), h2, indicator_of_mem hs]

/-- The inverse of the derivative on `[a, b]`, for functions on larger intervals. -/
theorem changeInterval_intervalInverse_of_subset {a' b' : ℝ} (h : Icc a b ⊆ Icc a' b')
    (hI : Icc a' b' ⊆ Icc α β) (f : IntervalFunctions d α β) :
    changeInterval a' b' α β (intervalInverse a b (changeInterval α β a' b' f)) =
      intervalInverse a b f := by
  have h1 {s : ℝ} (hs : s ∈ Icc a b) :
      phaseIntegral a b s (changeInterval α β a' b' f) = phaseIntegral a b s f := by
    have h2 := (ae_restrict_iff' measurableSet_Icc).1
      (coeFn_changeInterval (α := a') (β := b') f)
    rw [phaseIntegral_eq h (g := f) (h2.mono fun s h3 hs => by
      rw [h3 (h hs), indicator_of_mem (hI (h hs))]) hs,
      phaseIntegral_eq (h.trans hI) (.of_forall fun _ _ => rfl) hs]
  refine Lp.ext ?_
  filter_upwards [coeFn_changeInterval (α := α) (β := β)
      (intervalInverse a b (changeInterval α β a' b' f)), coeFn_intervalInverse a b f,
    indicator_ae_eq (α := α) (β := β) (coeFn_intervalInverse a b (changeInterval α β a' b' f))]
    with s h2 h3 h4
  rw [h2, h3, h4]
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem (h hs), indicator_of_mem hs, indicator_of_mem hs, intervalSolution_apply,
      intervalSolution_apply, h1 hs, h1 (right_mem_Icc.2 (hs.1.trans hs.2))]
  · rw [indicator_of_notMem hs, indicator_apply, indicator_of_notMem hs, ite_self]

/-- **The inverse of the derivative** on `[a, b]`, for functions on `[α, β]`. -/
theorem changeInterval_intervalInverse (hI : Icc a b ⊆ Icc α β) (f : IntervalFunctions d α β) :
    changeInterval a b α β (intervalInverse a b (changeInterval α β a b f)) =
      intervalInverse a b f :=
  changeInterval_intervalInverse_of_subset subset_rfl hI f

end FloerAnalysis

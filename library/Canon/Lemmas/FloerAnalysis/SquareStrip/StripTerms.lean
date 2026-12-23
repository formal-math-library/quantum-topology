/-
Multiplication by functions on the strip, as terms of operators on paths.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalInverse
import Canon.Lemmas.FloerAnalysis.TR.Superposition

/-!
# Terms given by functions on the strip

A bounded continuous function `S` of the place and the time, with values in the linear maps of
`ℂ^d`, gives bounded operators on the square integrable functions on an interval, which depend
continuously on the time.

## Main definition

* `FloerAnalysis.sliceTerm α β S`: multiplication by `S`, for functions on `[α, β]`.

## Main result

* `FloerAnalysis.hasDerivAt_sliceTerm`: derivatives in the time.
-/

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

section Slice

variable {F : Type*} [NormedAddCommGroup F] {α β : ℝ} (S : ℝ × ℝ →ᵇ F)

/-- A function on the strip at one time. -/
def timeSlice (t : ℝ) : ℝ →ᵇ F :=
  S.compContinuous ⟨fun s => (s, t), by fun_prop⟩

@[simp]
theorem timeSlice_apply (t s : ℝ) : timeSlice S t s = S (s, t) := rfl

/-- A continuous function on the strip changes little in a short time. -/
private theorem eventually_norm_timeSlice_sub_lt (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t' in 𝓝 t, ∀ s ∈ Icc α β, ‖(timeSlice S t' - timeSlice S t) s‖ < ε := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
  have h1 : Continuous fun z : ℝ × ℝ => ‖S (z.2, z.1) - S (z.2, t)‖ := by fun_prop
  exact h1.continuousAt.eventually_lt_const (by simpa using hε)

/-- A function on the strip is near its tangents in a short time. -/
private theorem eventually_norm_timeSlice_sub_sub_le [NormedSpace ℝ F] {S S' : ℝ × ℝ →ᵇ F}
    (h : ∀ s ∈ Icc α β, ∀ t, HasDerivAt (fun t => S (s, t)) (S' (s, t)) t) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t' in 𝓝 t, ∀ s ∈ Icc α β,
      ‖(timeSlice S t' - timeSlice S t - (t' - t) • timeSlice S' t) s‖ ≤ ε * ‖t' - t‖ := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_norm_timeSlice_sub_lt (α := α) (β := β) S' t hε)
  filter_upwards [Metric.ball_mem_nhds t hδ] with t' ht' s hs
  have h2 (x : ℝ) : HasDerivAt (fun x => S (s, x) - x • S' (s, t)) (S' (s, x) - S' (s, t)) x := by
    simpa using (h s hs x).fun_sub ((hasDerivAt_id x).smul_const (S' (s, t)))
  have h3 := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (h2 x).hasDerivWithinAt) (fun x hx => (h1 x hx s hs).le)
    (Metric.mem_ball_self hδ) ht'
  refine (congrArg norm ?_).trans_le h3
  change S (s, t') - S (s, t) - (t' - t) • S' (s, t) = _
  module

end Slice

variable {d : ℕ} {α β : ℝ}

/-- Multiplication by a small function is small. -/
theorem norm_fibreMul_restrict_le {M : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ s ∈ Icc α β, ‖M s‖ ≤ C) :
    ‖fibreMul (volume.restrict (Icc α β)) 2 M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_fibreMul M f, ae_restrict_mem measurableSet_Icc] with s h1 h2
  rw [h1]
  exact (M s).le_of_opNorm_le (h s h2) _

variable (α β) in
/-- **Multiplication by functions on the strip**, at each time. -/
def sliceTerm (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  .ofNormedAddCommGroup (fun t => fibreMul (volume.restrict (Icc α β)) 2 (timeSlice S t))
    (by
      refine continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [eventually_norm_timeSlice_sub_lt (α := α) (β := β) S t (half_pos hε)]
        with t' h
      have h1 := norm_fibreMul_restrict_le (half_pos hε).le fun s hs => (h s hs).le
      rw [map_sub] at h1
      rw [dist_eq_norm]
      exact h1.trans_lt (half_lt_self hε))
    ‖S‖ fun t => norm_fibreMul_restrict_le (norm_nonneg S) fun s _ => S.norm_coe_le_norm (s, t)

variable {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}

theorem sliceTerm_apply (t : ℝ) :
    sliceTerm α β S t = fibreMul (volume.restrict (Icc α β)) 2 (timeSlice S t) := rfl

/-- **Derivatives in the time.** -/
theorem hasDerivAt_sliceTerm
    (h : ∀ s ∈ Icc α β, ∀ t, HasDerivAt (fun t => S (s, t)) (S' (s, t)) t) (t : ℝ) :
    HasDerivAt (sliceTerm α β S) (sliceTerm α β S' t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_norm_timeSlice_sub_sub_le h t hε] with t' h1
  have h2 := norm_fibreMul_restrict_le (by positivity) h1
  rwa [map_sub, map_sub, map_smul] at h2

end FloerAnalysis

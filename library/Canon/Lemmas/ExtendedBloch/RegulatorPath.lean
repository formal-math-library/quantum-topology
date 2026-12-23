/-
The change of the regulator along a smooth path of flattenings.
-/
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The regulator along paths

Along a differentiable path of flattenings `(a, b)` parametrised by a real number the value
modulo `4π²` changes by the integral of `(a db - b da) / 2`.

## Main results

* `RogersSheets.value_sub_value`: the change of the value along a path.
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real

namespace RogersSheets

variable {a b a' b' : ℝ → ℂ}

/-- Near a time at which the first logarithm is off the cut the sheet along the path has
derivative `(a b' - b a') / 2`. -/
theorem eventually_hasDerivAt_sheet_path (ha : ∀ u, HasDerivAt a (a' u) u)
    (hb : ∀ u, HasDerivAt b (b' u) u) (hab : ∀ u, exp (a u) + exp (b u) = 1) {s : ℝ}
    (hs : 1 - exp (a s) ∈ slitPlane) :
    ∀ᶠ u in 𝓝 s, 1 - exp (a u) ∈ slitPlane ∧
      HasDerivAt (fun v => sheet (a v, b v)) ((a u * b' u - b u * a' u) / 2) u := by
  have hca : Continuous a := continuous_iff_continuousAt.2 fun u => (ha u).continuousAt
  have hopen : IsOpen {u | 1 - exp (a u) ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_const.sub (continuous_exp.comp hca))
  filter_upwards [hopen.mem_nhds hs] with u hu
  refine ⟨hu, ?_⟩
  let c : ℂ := b u - log (1 - exp (a u))
  let B : ℂ → ℂ := fun z => log (1 - exp z) + c
  have hc : exp c = 1 := by
    rw [exp_sub, exp_log (slitPlane_ne_zero hu), eq_sub_of_add_eq' (hab u),
      div_self (slitPlane_ne_zero hu)]
  have hB : HasDerivAt B ((-exp (a u)) / (1 - exp (a u))) (a u) := by
    simpa [B] using (((hasDerivAt_exp (a u)).const_sub 1).clog hu).add_const c
  have hcurve : ∀ᶠ z in 𝓝 (a u), exp (id z) + exp (B z) = 1 := by
    filter_upwards [(continuous_const.sub continuous_exp).continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds (x := 1 - exp (a u)) hu)] with z hz
    rw [id, exp_add, hc, mul_one, exp_log (slitPlane_ne_zero (show 1 - exp z ∈ slitPlane from hz)),
      add_sub_cancel]
  have hBb : ∀ᶠ v in 𝓝 u, B (a v) = b v := by
    have hcont : ContinuousAt (fun v => B (a v) - b v) u :=
      ((hB.continuousAt.comp (hca.continuousAt)).sub (hb u).continuousAt)
    filter_upwards [hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ Real.pi_pos),
      hopen.mem_nhds hu] with v hv hv'
    have h0 : B (a u) - b u = 0 := by simp [B, c]
    have he : exp (B (a v) - b v) = 1 := by
      rw [exp_sub, exp_add, hc, mul_one, exp_log (slitPlane_ne_zero hv'),
        eq_sub_of_add_eq' (hab v), div_self (slitPlane_ne_zero hv')]
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 he
    rw [mem_preimage, h0, mem_ball_zero_iff, hk, norm_mul, Complex.norm_intCast,
      Complex.norm_mul, Complex.norm_mul, norm_I, mul_one, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hv
    have hk0 : k = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [Real.pi_pos]
    rw [← sub_eq_zero, hk, hk0, Int.cast_zero, zero_mul]
  have hb' : b' u = -exp (a u) / (1 - exp (a u)) * a' u :=
    (hb u).unique ((hB.comp u (ha u)).congr_of_eventuallyEq (hBb.mono fun v hv => hv.symm))
  have h := hasDerivAt_sheet (hasDerivAt_id (a u)) hB hcurve hu
  refine ((h.comp u (ha u)).congr_of_eventuallyEq (hBb.mono fun v hv => by
    simp only [Function.comp, id, hv])).congr_deriv ?_
  rw [show B (a u) = b u from hBb.self_of_nhds, hb', id]
  ring

/-- **The change of the value along a path.** -/
theorem value_sub_value (ha : ∀ u, HasDerivAt a (a' u) u) (hb : ∀ u, HasDerivAt b (b' u) u)
    (ha' : Continuous a') (hb' : Continuous b') (hab : ∀ u, exp (a u) + exp (b u) = 1) :
    value (a 1, b 1) - value (a 0, b 0) =
      ((∫ u in (0 : ℝ)..1, (a u * b' u - b u * a' u) / 2 : ℂ) : ℂ ⧸ periods) := by
  have hca : Continuous a := continuous_iff_continuousAt.2 fun u => (ha u).continuousAt
  have hcb : Continuous b := continuous_iff_continuousAt.2 fun u => (hb u).continuousAt
  have hφ : Continuous fun u => (a u * b' u - b u * a' u) / 2 := by fun_prop
  let P : ℝ → ℂ := fun u => ∫ v in (0 : ℝ)..u, (a v * b' v - b v * a' v) / 2
  have hP : ∀ u, HasDerivAt P ((a u * b' u - b u * a' u) / 2) u := fun u =>
    hφ.integral_hasStrictDerivAt 0 u |>.hasDerivAt
  let G : ℝ → ℂ ⧸ periods := fun u => value (a u, b u) - (P u : ℂ ⧸ periods)
  have hconst : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, ∀ᶠ u in 𝓝 s, value (a u, b u) = (f u : ℂ ⧸ periods) ∧
        HasDerivAt f ((a u * b' u - b u * a' u) / 2) u := by
      rcases mem_slitPlane_or (exp (a s)) with h | h
      · exact ⟨fun u => sheet (a u, b u), (eventually_hasDerivAt_sheet_path ha hb hab h).mono
          fun u hu => ⟨value_eq_sheet hu.1, hu.2⟩⟩
      · have h' : 1 - exp (b s) ∈ slitPlane := by
          rwa [eq_sub_of_add_eq' (hab s), sub_sub_cancel]
        refine ⟨fun u => -((π : ℂ) ^ 2 / 6) - sheet (b u, a u),
          (eventually_hasDerivAt_sheet_path hb ha (fun u => (add_comm _ _).trans (hab u)) h').mono
            fun u hu => ⟨value_eq_sheet_swap (w := (a u, b u)) (hab u) ?_,
              (hu.2.const_sub _).congr_deriv (by ring)⟩⟩
        have := hu.1
        rwa [eq_sub_of_add_eq' (hab u), sub_sub_cancel] at this
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
    filter_upwards [Metric.ball_mem_nhds s hε] with u hu
    have hd : f u - P u = f s - P s :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball s ε).isPreconnected
        (fun v hv => ((hball v hv).2.sub (hP v)).differentiableAt.differentiableWithinAt)
        (fun v hv => ((hball v hv).2.sub (hP v)).deriv.trans (sub_self _)) hu
        (Metric.mem_ball_self hε)
    simp only [G]
    rw [(hball u hu).1, (hball s (Metric.mem_ball_self hε)).1, ← QuotientAddGroup.mk_sub,
      ← QuotientAddGroup.mk_sub, hd]
  have h01 := hconst.apply_eq_of_preconnectedSpace (1 : ℝ) 0
  simp only [G, P, intervalIntegral.integral_same, QuotientAddGroup.mk_zero, sub_zero] at h01
  rw [← h01]
  abel

end RogersSheets

end

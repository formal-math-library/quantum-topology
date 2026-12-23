/-
Limits of thick curves without energy in the first direction.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers
import Canon.Lemmas.EmbeddedContact.ThickCurve.FlatDiscs
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Limits of thick curves without energy

Let thick curves tend to the zeros of a holomorphic function `f` of two variables, and let the
integrals of their two-forms in the first direction tend to `0`.  Then the zeros of `f` do not
depend on the first variable: otherwise `f` has an isolated zero on some line `z = c`, and it turns
round the origin on a small circle in each nearby line, so that the integrals over the discs in
these lines are at least one.

## Main result

* `EmbeddedContact.TendstoZeros.eventually_iff`.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

noncomputable section

namespace EmbeddedContact

/-- If one function of a continuous family has no zeros on the unit circle, then the nearby ones
turn as often round the origin there. -/
theorem eventually_hasWinding_circle {X : Type*} [TopologicalSpace X] {F : X × ℂ → ℂ} {x : X}
    {m : ℤ} (hF : ∀ z ∈ sphere (0 : ℂ) 1, ∀ᶠ y in 𝓝 (x, z), ContinuousAt F y)
    (hm : Ends.HasWinding (fun t => F (x, exp (2 * π * t * I))) 1 m) :
    ∀ᶠ y in 𝓝 x, Ends.HasWinding (fun t => F (y, exp (2 * π * t * I))) 1 m := by
  have hS (t : ℝ) : exp (2 * π * t * I) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact_mod_cast norm_exp_ofReal_mul_I (2 * π * t)
  have h0 (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : F (x, z) ≠ 0 := by
    have h1 : exp (2 * π * (arg z / (2 * π) : ℝ) * I) = z := by
      have h2 := norm_mul_exp_arg_mul_I z
      rw [mem_sphere_zero_iff_norm.1 hz, ofReal_one, one_mul] at h2
      refine Eq.trans (congrArg exp ?_) h2
      push_cast
      field_simp
    simpa only [h1] using hm.1 (arg z / (2 * π))
  have h1 (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
      ∀ᶠ y in 𝓝 (x, z), ContinuousAt F y ∧ ‖F y - F (x, y.2)‖ < ‖F (x, y.2)‖ := by
    have h2 := (hF z hz).self_of_nhds
    have h3 : ContinuousAt (fun y : X × ℂ => F (x, y.2)) (x, z) :=
      h2.comp (x := (x, z)) (f := fun y : X × ℂ => (x, y.2)) (by fun_prop)
    refine (hF z hz).and ((h2.sub h3).norm.eventually_lt h3.norm ?_)
    simpa using h0 z hz
  filter_upwards [(isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
    (P := fun y z => ContinuousAt F (y, z) ∧ ‖F (y, z) - F (x, z)‖ < ‖F (x, z)‖) h1] with y hy
  have h4 {y : X} (hy : ∀ z ∈ sphere (0 : ℂ) 1, ContinuousAt F (y, z)) :
      Continuous fun t : ℝ => F (y, exp (2 * π * t * I)) :=
    continuous_iff_continuousAt.2 fun t => (hy _ (hS t)).comp
      (f := fun t : ℝ => (y, exp (2 * π * t * I))) (by fun_prop)
  refine hm.of_norm_sub_lt (h4 fun z hz => (hF z hz).self_of_nhds) (by simp)
    (h4 fun z hz => (hy z hz).1) (by simp) (r := 1) fun t => ?_
  simpa using (hy _ (hS t)).2

variable {W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ}

/-- **Curves without energy** do not depend on the first variable. -/
theorem TendstoZeros.eventually_iff (hW : IsOpen W) (h : TendstoZeros W Z τ f)
    (hi : ∀ n, IntegrableOn (τ n) W)
    (hI : Tendsto (fun n => ∫ p in W, |τ n p ![(1, 0), (I, 0)]|) atTop (𝓝 0)) {p : ℂ × ℂ}
    (hp : p ∈ W) : ∀ᶠ q in 𝓝 (p, p.1), f q.1 = 0 → f (q.2, q.1.2) = 0 := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW p hp
  rw [← Prod.mk.eta (p := p), ← ball_prod_same] at hεW
  filter_upwards [prod_mem_nhds (prod_mem_nhds (ball_mem_nhds p.1 hε) (ball_mem_nhds p.2 hε))
    (ball_mem_nhds p.1 hε)] with ⟨⟨x, z⟩, x'⟩ ⟨⟨hx, hz⟩, hx'⟩ h0
  by_contra h1
  have hF : AnalyticOnNhd ℂ (fun x => f (x, z)) (ball p.1 ε) := fun y hy =>
    (h.analyticOnNhd (y, z) (hεW ⟨hy, hz⟩)).comp₂ analyticAt_id analyticAt_const
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hF.analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_ball hx' hx (by
      rw [(hF x' hx').analyticOrderAt_eq_zero.2 h1]
      exact ENat.zero_ne_top))
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact ((hF x hx).analyticOrderAt_eq_zero.1 hm.symm) h0
  obtain ⟨r, hr, hr0, hrε⟩ := ((eventually_hasWinding_of_analyticOrderAt (hF x hx) hm.symm).and
    (Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hx)))).exists
  have hxr : closedBall x r ⊆ ball p.1 ε := closedBall_subset_ball' (by linarith)
  have hmem (y : ℂ × ℂ) (hy : y ∈ ball x r ×ˢ ball p.2 ε) : y ∈ W :=
    hεW ⟨hxr (ball_subset_closedBall hy.1), hy.2⟩
  have h2 := eventually_hasWinding_circle (F := fun y : ℂ × ℂ => f (x + r * y.2, y.1)) (x := z)
    (m := m) (fun e he => ?_) hr
  · obtain ⟨δ, hδ, hδz⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (isOpen_ball.mem_nhds hz))
    let φ (n : ℕ) (q : ℂ × ℂ) : ENNReal := ‖τ n q ![(1, 0), (I, 0)]‖ₑ
    have h3 (w : ℂ) (hw : w ∈ ball z δ) : ∀ᶠ n in atTop, 1 ≤ ∫⁻ y in ball x r, φ n (y, w) := by
      filter_upwards [h.eventually_setIntegral_eq (c := (0, w)) (L := .inl ℝ ℂ ℂ) (m := m) hr0
        (fun y hy => hεW ⟨by simpa using hxr hy, by simpa using (hδz w hw).2⟩)
        (by simpa using (hδz w hw).1)] with n hn
      refine le_trans ?_ ((congrArg enorm hn).symm.trans_le
        ((enorm_integral_le_lintegral_enorm _).trans_eq ?_))
      · rw [Real.enorm_eq_ofReal (by positivity), ENNReal.one_le_ofReal]
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
      · simp [φ]
    have h4 (n : ℕ) : IntegrableOn (fun q => τ n q ![(1, 0), (I, 0)]) W :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(1, 0), (I, 0)]).integrable_comp (hi n)
    have h5 (n : ℕ) : AEMeasurable (φ n)
        ((volume.restrict (ball x r)).prod (volume.restrict (ball z δ))) := by
      rw [Measure.prod_restrict]
      exact ((h4 n).mono_set fun y hy => hmem y ⟨hy.1, (hδz _ hy.2).2⟩).aestronglyMeasurable.enorm
    have h6 : Tendsto (fun n => ∫⁻ q in W, φ n q) atTop (𝓝 0) := by
      have h7 := (ENNReal.tendsto_ofReal hI).congr fun n =>
        ofReal_integral_norm_eq_lintegral_enorm (h4 n)
      rwa [ENNReal.ofReal_zero] at h7
    have h8 : volume (ball z δ) ≤ 0 := by
      calc volume (ball z δ) = ∫⁻ w in ball z δ, 1 := by simp
        _ ≤ ∫⁻ w in ball z δ, liminf (fun n => ∫⁻ y in ball x r, φ n (y, w)) atTop := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          exact le_liminf_of_le (by isBoundedDefault) (h3 w hw)
        _ ≤ liminf (fun n => ∫⁻ w in ball z δ, ∫⁻ y in ball x r, φ n (y, w)) atTop :=
          lintegral_liminf_le' fun n => (h5 n).lintegral_prod_left'
        _ ≤ liminf (fun n => ∫⁻ q in W, φ n q) atTop := by
          refine liminf_le_liminf (.of_forall fun n => ?_)
          rw [← lintegral_prod_symm _ (h5 n), Measure.prod_restrict]
          exact lintegral_mono_set fun y hy => hmem y ⟨hy.1, (hδz _ hy.2).2⟩
        _ = 0 := h6.liminf_eq
    exact (measure_ball_pos volume z hδ).not_ge h8
  · have h3 : ContinuousAt (fun y : ℂ × ℂ => (x + r * y.2, y.1)) (z, e) := by fun_prop
    have h4 : (x + r * e, z) ∈ W :=
      hεW ⟨hxr (by simp [abs_of_pos hr0, mem_sphere_zero_iff_norm.1 he]), hz⟩
    filter_upwards [h3 (hW.mem_nhds h4)] with y hy
    exact (h.analyticOnNhd _ hy).continuousAt.comp (x := y)
      (f := fun y : ℂ × ℂ => (x + r * y.2, y.1)) (by fun_prop)

end EmbeddedContact

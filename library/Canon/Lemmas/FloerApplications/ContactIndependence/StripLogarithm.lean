/-
Logarithms of functions on the strip that have no zero and are real on the edges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Logarithms on the strip

The strip is simply connected.  So a smooth function without zeros on it has a smooth logarithm.
If the function is real on both edges, tends to `1` at the upper end and to a nonzero constant at
the lower one, then this constant is positive and the logarithm can be chosen real on both edges,
with the real logarithms of the two constants as limits.

## Main results

* `FarFloer.ContactIndependence.tendsto_of_endLimit`: limits at an end along a vertical line.
* `FarFloer.ContactIndependence.exists_logarithm`: the logarithm.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.ContactIndependence

/-- A function with a limit at an end tends to it along every vertical line of the strip. -/
theorem tendsto_of_endLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℝ => f (s, ((σ : ℤ) : ℝ) * t)) atTop (𝓝 (l s)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := h.exists_norm_sub_le (half_pos hε)
  refine ⟨T, fun t ht => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (hT (s, ((σ : ℤ) : ℝ) * t) ⟨hs, mem_univ _⟩ ?_) (half_lt_self hε)
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using ht

/-- Continuous logarithms of one function on a connected set that agree at a point agree. -/
theorem eqOn_of_exp_eq {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsPreconnected K)
    {g h : Y → ℂ} (hg : ContinuousOn g K) (hh : ContinuousOn h K)
    (he : ∀ q ∈ K, Complex.exp (g q) = Complex.exp (h q)) {q₀ : Y} (hq₀ : q₀ ∈ K)
    (h₀ : g q₀ = h q₀) : EqOn g h K := fun q hq => by
  have hc := ((Set.countable_range fun m : ℤ =>
      (m : ℂ) * (2 * Real.pi * Complex.I)).isTotallyDisconnected
    ((fun u => g u - h u) '' K) ?_ (hK.image _ (hg.sub hh))) (mem_image_of_mem _ hq)
      (mem_image_of_mem _ hq₀)
  · rw [show g q₀ - h q₀ = 0 from sub_eq_zero.2 h₀] at hc
    exact sub_eq_zero.1 hc
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he u hu)
    exact ⟨m, (sub_eq_iff_eq_add'.2 hm).symm⟩

/-- The principal logarithm is smooth as a function of two real variables off its cut. -/
theorem contDiffAt_log_real {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.log z :=
  (Complex.contDiffAt_log hz).restrict_scalars ℝ

/-- A smooth function without zeros on the strip that is real on both edges, tends to `1` at the
upper end and to the nonzero constant `C` at the lower end has a smooth logarithm that is real on
both edges and has the limits `0` and `log |C|`, and `C` is positive. -/
theorem exists_logarithm {ψ : ℝ × ℝ → ℂ} {C : ℂ} (hψ : ContDiffOn ℝ ∞ ψ strip)
    (h0 : ∀ p ∈ strip, ψ p ≠ 0) (hre : ∀ t, (ψ (0, t)).im = 0 ∧ (ψ (1, t)).im = 0)
    (hp : EndLimit ψ (fun _ => 1) 1) (hm : EndLimit ψ (fun _ => C) (-1)) (hC : C ≠ 0) :
    0 < C.re ∧ C.im = 0 ∧ ∃ w : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ w strip ∧
      (∀ p ∈ strip, Complex.exp (w p) = ψ p) ∧ (∀ t, (w (0, t)).im = 0 ∧ (w (1, t)).im = 0) ∧
      EndLimit w (fun _ => 0) 1 ∧ EndLimit w (fun _ => (Real.log C.re : ℂ)) (-1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcont : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → Continuous fun t => ψ (c, t) := fun hc =>
    hψ.continuousOn.comp_continuous (by fun_prop) fun t => ⟨hc, mem_univ _⟩
  -- positive on the edges
  have hpos : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ t, (ψ (c, t)).im = 0) →
      ∀ t, 0 < (ψ (c, t)).re := fun {c} hc hi t => by
    by_contra hle
    have h1 : Tendsto (fun t => (ψ (c, t)).re) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp
        (by simpa using tendsto_of_endLimit hp hc : Tendsto (fun t => ψ (c, t)) atTop (𝓝 1))
    obtain ⟨T, hT⟩ := ((h1.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
      (eventually_ge_atTop t)).exists
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc hT.2
      ((Complex.continuous_re.comp (hcont hc)).continuousOn) ⟨not_lt.1 hle, hT.1.le⟩
    exact h0 (c, u) ⟨hc, mem_univ _⟩ (Complex.ext hu (hi u))
  have hneg : Tendsto (fun t => ψ (0, -t)) atTop (𝓝 C) := by
    simpa using tendsto_of_endLimit hm h01
  have hCim : C.im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto C).comp hneg)
      (tendsto_const_nhds.congr fun t => ((hre (-t)).1).symm)
  have hCre : 0 < C.re := lt_of_le_of_ne
    (ge_of_tendsto' ((Complex.continuous_re.tendsto C).comp hneg)
      fun t => (hpos h01 (fun t => (hre t).1) _).le)
    fun h => hC (Complex.ext h.symm hCim)
  refine ⟨hCre, hCim, ?_⟩
  -- the lift
  have hF : Continuous fun p : ℝ × ℝ => ψ (max 0 (min 1 p.1), p.2) :=
    hψ.continuousOn.comp_continuous (by fun_prop) fun p =>
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun p : ℝ × ℝ => ψ (max 0 (min 1 p.1), p.2), hF⟩ (a₀ := (0, 0))
    (e₀ := (Real.log (ψ (0, 0)).re : ℂ))
    (by
      rw [← Complex.ofReal_exp, Real.exp_log (hpos h01 (fun t => (hre t).1) 0)]
      exact Complex.ext (by simp) (by simp [(hre 0).1]))
    fun p => h0 _ ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩
  have hexp : ∀ p ∈ strip, Complex.exp (L p) = ψ p := fun p hp => by
    have := congrFun hL p
    simpa [hp.1.1, hp.1.2] using this
  -- on an edge the logarithm is the real one as soon as it is so at one time
  have hedge : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ t, (ψ (c, t)).im = 0) → ∀ t₀,
      L (c, t₀) = (Real.log (ψ (c, t₀)).re : ℂ) →
        ∀ t, L (c, t) = (Real.log (ψ (c, t)).re : ℂ) := fun {c} hc hi t₀ h t => by
    refine eqOn_of_exp_eq (g := fun u => L (c, u))
      (h := fun u => (Real.log (ψ (c, u)).re : ℂ)) isPreconnected_univ
      (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn ?_ (fun u _ => ?_)
      (mem_univ t₀) h (mem_univ t)
    · exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp (hcont hc)).log
        fun u => (hpos hc hi u).ne')).continuousOn
    · rw [hexp _ ⟨hc, mem_univ _⟩, ← Complex.ofReal_exp, Real.exp_log (hpos hc hi u)]
      exact Complex.ext (by simp) (by simp [hi u])
  have hleft : ∀ t, L (0, t) = (Real.log (ψ (0, t)).re : ℂ) :=
    hedge h01 (fun t => (hre t).1) 0 hL0
  have hlog : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ t, (ψ (c, t)).im = 0) → ∀ t,
      Complex.log (ψ (c, t)) = (Real.log (ψ (c, t)).re : ℂ) := fun {c} hc hi t => by
    rw [Complex.ofReal_log (hpos hc hi t).le]
    exact congrArg _ (Complex.ext (by simp) (by simp [hi t]))
  -- near an end it is the principal logarithm
  have hend : ∀ (σ : ℤˣ) (c : ℂ), EndLimit ψ (fun _ => c) σ → c ∈ Complex.slitPlane →
      ∃ T : ℝ, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → L p = Complex.log (ψ p) := by
    intro σ c hσ hc
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 Complex.isOpen_slitPlane c hc
    obtain ⟨T, hT⟩ := hσ.exists_norm_sub_le (half_pos hρ)
    refine ⟨T, fun p hp hpT => ?_⟩
    let K : Set (ℝ × ℝ) := {q | q ∈ strip ∧ T ≤ ((σ : ℤ) : ℝ) * q.2}
    have hK : IsPreconnected K :=
      (((convex_Icc 0 1).prod convex_univ).inter
        (convex_halfSpace_ge (((σ : ℤ) : ℝ) • LinearMap.snd ℝ ℝ ℝ).isLinear T)).isPreconnected
    have hs : ∀ q ∈ K, ψ q ∈ Complex.slitPlane := fun q hq => hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (hT q hq.1 hq.2) (half_lt_self hρ))
    have hmem : ((0 : ℝ), p.2) ∈ K := ⟨⟨h01, mem_univ _⟩, hpT⟩
    exact eqOn_of_exp_eq hK L.continuous.continuousOn
      ((hψ.continuousOn.mono fun q hq => hq.1).clog hs)
      (fun q hq => by rw [hexp q hq.1, Complex.exp_log (h0 q hq.1)]) hmem
      ((hleft p.2).trans (hlog h01 (fun t => (hre t).1) p.2).symm) ⟨hp, hpT⟩
  obtain ⟨T₁, hT₁⟩ := hend 1 1 hp Complex.one_mem_slitPlane
  obtain ⟨T₂, hT₂⟩ := hend (-1) C hm (Complex.mem_slitPlane_iff.2 (Or.inl hCre))
  have hright : ∀ t, L (1, t) = (Real.log (ψ (1, t)).re : ℂ) :=
    hedge h11 (fun t => (hre t).2) T₁ ((hT₁ (1, T₁) ⟨h11, mem_univ _⟩ (by simp)).trans
      (hlog h11 (fun t => (hre t).2) T₁))
  have hlim : ∀ (σ : ℤˣ) (c : ℂ) (T : ℝ), EndLimit ψ (fun _ => c) σ → c ∈ Complex.slitPlane →
      (∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → L p = Complex.log (ψ p)) →
      EndLimit L (fun _ => Complex.log c) σ := fun σ c T hσ hc hT =>
    (hσ.comp (Φ := fun a : ℝ × ℂ => Complex.log a.2) (V := univ ×ˢ Complex.slitPlane)
      (isOpen_univ.prod Complex.isOpen_slitPlane)
      (fun a ha => ((contDiffAt_log_real ha.2.2).comp a contDiffAt_snd).contDiffWithinAt)
      fun _ _ => ⟨mem_univ _, hc⟩).congr hT
  refine ⟨L, fun p₀ hp₀ => ?_, hexp, fun t => ⟨by simp [hleft t], by simp [hright t]⟩,
    (hlim 1 1 T₁ hp Complex.one_mem_slitPlane hT₁).congr_limit fun _ _ => Complex.log_one.symm,
    (hlim (-1) C T₂ hm (Complex.mem_slitPlane_iff.2 (Or.inl hCre)) hT₂).congr_limit fun _ _ => ?_⟩
  · have hne := h0 p₀ hp₀
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hψ.continuousOn p₀ hp₀).tendsto.div_const (ψ p₀)
        (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self hne]; exact Complex.one_mem_slitPlane)))
    have hK : IsPreconnected (Metric.ball p₀ ρ ∩ strip) :=
      ((convex_ball p₀ ρ).inter ((convex_Icc 0 1).prod convex_univ)).isPreconnected
    have heq : EqOn L (fun p => L p₀ + Complex.log (ψ p / ψ p₀)) (Metric.ball p₀ ρ ∩ strip) :=
      eqOn_of_exp_eq hK L.continuous.continuousOn (continuousOn_const.add
          (((hψ.continuousOn.mono inter_subset_right).div_const _).clog fun p hp => hball hp))
        (fun p hp => by
          rw [Complex.exp_add, hexp p hp.2, hexp p₀ hp₀,
            Complex.exp_log (div_ne_zero (h0 p hp.2) hne), mul_div_cancel₀ _ hne])
        ⟨Metric.mem_ball_self hρ, hp₀⟩ (by simp [hne])
    refine ((contDiffWithinAt_const (c := L p₀)).add
      ((contDiffAt_log_real ?_).comp_contDiffWithinAt p₀ ((hψ p₀ hp₀).div_const (ψ p₀)))
        ).congr_of_eventuallyEq_of_mem ?_ hp₀
    · rw [div_self hne]
      exact Complex.one_mem_slitPlane
    · exact Filter.eventually_of_mem
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p₀ hρ)) self_mem_nhdsWithin)
        heq
  · rw [Complex.ofReal_log hCre.le]
    exact congrArg _ (Complex.ext (by simp) (by simp [hCim]))

end FarFloer.ContactIndependence

end

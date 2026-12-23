/-
The directions of short curves at a marked point, along an isotopy.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoIsotopic
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Turned
import Canon.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Moved curves at a marked point

A curve leaves a marked point of the plane in some direction and is moved with the point at rest.
At the end it has some tangent vector there.  The tracks of the points near the marked point all
turn around it by the same angle, up to small differences.

## Main results

* `Complex.exists_log_deriv`: the angle.
* `DefectTQFT.RTDefect.exists_isAbout_of_slope`: the tracks, after a further turn of the plane.
-/

open Set Filter
open scoped OnePoint Topology

namespace Complex

/-- A family of short curves from `0` that start in one direction.  The directions in which the
curves end after the motion have a common angle. -/
theorem exists_log_deriv {G : unitInterval × ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : ContinuousOn G (univ ×ˢ Ioc 0 r)) (hne : ∀ s, ∀ u ∈ Ioc 0 r, G (s, u) ≠ 0) {θ : ℝ}
    (h0 : ∀ u ∈ Ioc 0 r, G (0, u) = ‖G (0, u)‖ * exp (θ * I)) {ζ : ℂ} (hζ : ζ ≠ 0)
    (h1 : Tendsto (fun u : ℝ => G (1, u) / u) (𝓝[>] 0) (𝓝 ζ)) :
    ∃ w, exp w = ζ ∧ ∀ ε > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ L : unitInterval → ℂ, Continuous L ∧
      (∀ s, exp (L s) = G (s, u)) ∧ (L 0).im = θ ∧ |(L 1).im - w.im| < ε := by
  obtain ⟨U, hU, hexp, hU0⟩ := exists_continuous_log_homotopy (A := Ioc 0 r)
    (G := fun p => G (p.1, p.2)) (hG.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩)
    (fun p => hne _ _ p.2.2) (u := fun a => (Real.log ‖G (0, a)‖ : ℂ) + θ * I)
    (by
      have hc : Continuous fun a : Ioc 0 r => ‖G (0, (a : ℝ))‖ :=
        (hG.comp_continuous (by fun_prop) fun p : Ioc 0 r => ⟨mem_univ _, p.2⟩).norm
      exact (continuous_ofReal.comp (hc.log fun a => norm_ne_zero_iff.2 (hne _ _ a.2))).add
        continuous_const)
    fun a => by
      rw [exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne _ _ a.2)), ← h0 _ a.2]
  -- the logarithm of the slope
  let D : Ioc 0 r → ℂ := fun u => U (1, u) - Real.log u - log ζ
  have hDe (u : Ioc 0 r) : exp (D u) = G (1, u) / (u : ℝ) / ζ := by
    rw [exp_sub, exp_sub, exp_log hζ, hexp, ← ofReal_exp, Real.exp_log u.2.1]
  have hDc : Continuous D := by
    refine ((hU.comp (by fun_prop)).sub ?_).sub continuous_const
    exact continuous_ofReal.comp (continuous_subtype_val.log fun u => u.2.1.ne')
  have hDt : Tendsto (fun u : ℝ => G (1, u) / u / ζ) (𝓝[>] 0) (𝓝 1) := by
    simpa only [div_self hζ] using h1.div_const ζ
  obtain ⟨a, ha, hball⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1
    (hDt.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  have hm : min a r ∈ Ioc 0 r := ⟨lt_min ha hr, min_le_right _ _⟩
  let i : Ioc 0 (min a r) → Ioc 0 r := fun u => ⟨u, u.2.1, u.2.2.trans hm.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hslit (u : Ioc 0 (min a r)) : exp (D (i u)) ∈ slitPlane := by
    rw [hDe]
    exact hball ⟨u.2.1, u.2.2.trans (min_le_left _ _)⟩
  let m : Ioc 0 (min a r) := ⟨min a r, hm.1, le_rfl⟩
  let κ : ℂ := D (i m) - log (exp (D (i m)))
  have hκ : exp κ = 1 := by
    rw [exp_sub, exp_log (exp_ne_zero _), div_self (exp_ne_zero _)]
  have hDκ : D ∘ i = fun u => log (exp (D (i u))) + κ := by
    have : PreconnectedSpace (Ioc 0 (min a r)) :=
      Subtype.preconnectedSpace isPreconnected_Ioc
    refine isCoveringMap_exp.eq_of_comp_eq (hDc.comp hi) (Continuous.add ?_ continuous_const)
      (funext fun u => Subtype.ext ?_) m (by simp [κ])
    · exact continuous_iff_continuousAt.2 fun u => ContinuousAt.clog
        ((continuous_exp.comp (hDc.comp hi)).continuousAt) (hslit u)
    · change exp (D (i u)) = exp (log (exp (D (i u))) + κ)
      rw [exp_add, hκ, mul_one, exp_log (exp_ne_zero _)]
  refine ⟨log ζ + κ, by rw [exp_add, exp_log hζ, hκ, mul_one], fun ε hε => ?_⟩
  have hlog : Tendsto (fun u : ℝ => log (G (1, u) / u / ζ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hDt.clog one_mem_slitPlane
  filter_upwards [Ioc_mem_nhdsGT hm.1, hlog.eventually (Metric.ball_mem_nhds 0 hε)] with u hu hlu
  refine ⟨fun s => U (s, i ⟨u, hu⟩), hU.comp (by fun_prop), fun s => hexp _, ?_, ?_⟩
  · exact (congrArg im (hU0 _)).trans (by simp)
  · have h := congrFun hDκ ⟨u, hu⟩
    simp only [Function.comp_apply, hDe, D] at h
    have e : U (1, i ⟨u, hu⟩) - (log ζ + κ) = Real.log u + log (G (1, u) / u / ζ) := by
      linear_combination h
    rw [← sub_im, e, add_im, ofReal_im, zero_add]
    exact (abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hlu)

end Complex

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- **Moved curves at a marked point.**  The points `K (0, u)` of a curve leave the marked point `j`
in the direction `θ` and move to `K (1, u)`, while `j` is at rest.  If the curve then has the
tangent vector `ζ`, there is a logarithm `w` of `ζ` such that after a further turn of the plane by
`exp μ` the tracks turn around `j` from the angle `θ` nearly to the imaginary part of `w + μ`. -/
theorem exists_isAbout_of_slope (j : Fin N) {K : unitInterval × ℝ → OnePoint ℂ}
    (hK : Continuous K) (h0 : ∀ s, K (s, 0) = ((j : ℂ) : OnePoint ℂ))
    (hne : ∀ᶠ u in 𝓝[>] 0, ∀ s, K (s, u) ≠ ((j : ℂ) : OnePoint ℂ)) {θ : ℝ}
    (hθ : ∀ᶠ u in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧
      K (0, u) = ((j + ρ * Complex.exp (θ * Complex.I) : ℂ) : OnePoint ℂ))
    {ζ : ℂ} (hζ : ζ ≠ 0) {f : ℝ → ℂ} (hf : ∀ᶠ u in 𝓝[>] 0, K (1, u) = f u)
    (hf' : Tendsto (fun u : ℝ => (f u - j) / u) (𝓝[>] 0) (𝓝 ζ)) :
    ∃ w, Complex.exp w = ζ ∧ ∀ (μ : ℂ) (σ : ℝ → ℝ), Continuous σ → σ 0 = 0 → σ 1 = 1 →
      ∀ ε > 0, ∀ U ∈ 𝓝 (j : ℂ), ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ (a b : Unmarked N) (γ : Path a b),
        (∀ s, ∀ z ∈ U, K (s, u) = z →
          (γ s : OnePoint ℂ) = ((j + Complex.exp (σ s * μ) * (z - j) : ℂ) : OnePoint ℂ)) →
          ∃ θ', |θ' - (w + μ).im| < ε ∧ IsAbout j θ θ' (.mk γ) := by
  have hev {U : Set (OnePoint ℂ)} (hU : U ∈ 𝓝 ((j : ℂ) : OnePoint ℂ)) :
      ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s, K (s, u) ∈ U := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (K := (univ : Set unitInterval)) (P := fun u s => K (s, u) ∈ U) fun s _ =>
        (hK.comp continuous_swap).continuousAt.eventually_mem (by simpa [h0] using hU)
    simpa using h
  have hfin : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s, K (s, u) ∈ ({∞}ᶜ : Set (OnePoint ℂ)) :=
    hev (isClosed_singleton.isOpen_compl.mem_nhds (OnePoint.coe_ne_infty _))
  obtain ⟨r₀, hr₀, hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hfin.filter_mono nhdsWithin_le_nhds).and (hf.and (hne.and hθ)))
  replace hr₀ : 0 < r₀ := hr₀
  let G (p : unitInterval × ℝ) : ℂ := (K p).elim 0 id - j
  have hKG {s : unitInterval} {u : ℝ} (hu : u ∈ Ioc 0 r₀) :
      K (s, u) = ((j + G (s, u) : ℂ) : OnePoint ℂ) := by
    simp only [G, add_sub_cancel]
    exact (coe_elim ((hr hu).1 s)).symm
  have hGc : ContinuousOn G (univ ×ˢ Ioc 0 r₀) := fun p hp =>
    (ContinuousAt.comp (f := K) (Homeomorph.continuousAt_elim_zero ((hr hp.2).1 p.1))
      hK.continuousAt).continuousWithinAt.sub continuousWithinAt_const
  have hGne (s : unitInterval) (u : ℝ) (hu : u ∈ Ioc 0 r₀) : G (s, u) ≠ 0 := fun h =>
    (hr hu).2.2.1 s (by rw [hKG hu, h, add_zero])
  have hG0 (u : ℝ) (hu : u ∈ Ioc 0 r₀) : G (0, u) = ‖G (0, u)‖ * Complex.exp (θ * Complex.I) := by
    obtain ⟨ρ, hρ, h⟩ := (hr hu).2.2.2
    rw [add_left_cancel (OnePoint.coe_injective ((hKG hu).symm.trans h)), norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]
  have hG1 : Tendsto (fun u : ℝ => G (1, u) / u) (𝓝[>] 0) (𝓝 ζ) := by
    refine hf'.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr₀] with u hu
    rw [← OnePoint.coe_injective ((hKG hu).symm.trans (hr hu).2.1), add_sub_cancel_left]
  obtain ⟨w, hw, hL⟩ := Complex.exists_log_deriv hr₀ hGc hGne hG0 hζ hG1
  refine ⟨w, hw, fun μ σ hσ hσ0 hσ1 ε hε U hU => ?_⟩
  have hc : Continuous fun s : unitInterval => ‖Complex.exp (σ s * μ)‖ := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  have hM' (s : unitInterval) : ‖Complex.exp (σ s * μ)‖ ≤ M := hM (mem_range_self s)
  have hM0 : 0 < M := (norm_pos_iff.2 (Complex.exp_ne_zero _)).trans_le (hM' 0)
  have hball := hev (OnePoint.isOpenEmbedding_coe.image_mem_nhds.2
    (inter_mem hU (Metric.ball_mem_nhds (j : ℂ) (inv_pos.2 hM0))))
  filter_upwards [hL ε hε, Ioc_mem_nhdsGT hr₀, hball.filter_mono nhdsWithin_le_nhds]
    with u ⟨L, hLc, hLe, hL0, hL1⟩ hu hb a b γ hγ
  let Z (s : unitInterval) : ℂ := σ s * μ + L s
  have hZ (s : unitInterval) : (γ s : OnePoint ℂ) =
      ((j + Real.exp (Z s).re * Complex.exp ((Z s).im * Complex.I) : ℂ) : OnePoint ℂ) := by
    obtain ⟨z, hz, h⟩ := hb s
    rw [hγ s z hz.1 h.symm, OnePoint.coe_injective (h.trans (hKG hu)), add_sub_cancel_left, ← hLe,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, Complex.re_add_im]
  have hρ (s : unitInterval) : Real.exp (Z s).re ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨Real.exp_pos _, ?_⟩
    rw [← Complex.norm_exp, Complex.exp_add, hLe, norm_mul]
    obtain ⟨z, hz, h⟩ := hb s
    rw [OnePoint.coe_injective (h.trans (hKG hu)), mem_inter_iff, mem_ball_iff_norm,
      add_sub_cancel_left] at hz
    exact (mul_le_mul_of_nonneg_right (hM' s) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hz.2 hM0).trans_eq (mul_inv_cancel₀ hM0.ne'))
  refine ⟨(Z 1).im, ?_, γ, rfl, ⟨fun s => ⟨(Real.exp (Z s).re, (Z s).im), hρ s, mem_univ _⟩,
    ?_⟩, ?_, rfl, fun s => Subtype.ext (hZ s)⟩
  · simp only [Z, Set.Icc.coe_one, hσ1, Complex.ofReal_one, one_mul, Complex.add_im]
    rwa [add_comm μ.im, add_sub_add_right_eq_sub]
  · exact Continuous.subtype_mk (by fun_prop) _
  · simp [Z, hσ0, hL0]

end DefectTQFT.RTDefect

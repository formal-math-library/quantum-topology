/-
Holomorphic discs for smooth complex structures on the plane.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Coordinates

/-!
# Holomorphic discs in the plane

## Main results

* `FloerAnalysis.Beltrami.exists_holomorphic_discs`: holomorphic discs for complex structures that
  depend on a parameter.
* `FloerAnalysis.Beltrami.exists_holomorphic_disc`: through each point of an open part of the plane
  with a smooth complex structure there is a holomorphic disc, a diffeomorphism near its centre.
-/

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FloerAnalysis.Beltrami

/-- The Beltrami equation for a complex structure that takes `1` to `c`. -/
theorem map_eq_I_mul {j A : ℂ →L[ℝ] ℂ} (h2 : ∀ v, j (j v) = -v) (hpos : 0 < (j 1).im)
    (h : (A 1 + I * A I) / 2 = (I - j 1) / (conj (j 1) - I) * ((A 1 - I * A I) / 2)) (v : ℂ) :
    A (j v) = I * A v := by
  have hd : conj (j 1) - I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hc : j 1 = (j 1).re • (1 : ℂ) + (j 1).im • I := by
    apply Complex.ext <;> simp
  have h1 : A (j 1) = I * A 1 := by
    have h3 : (conj (j 1) - I) * (A 1 + I * A I) = (I - j 1) * (A 1 - I * A I) := by
      rw [div_mul_eq_mul_div, eq_div_iff hd] at h
      linear_combination 2 * h
    have h4 : conj (j 1) = (j 1).re - (j 1).im * I := by
      apply Complex.ext <;> simp
    have h5 : j 1 = (j 1).re + (j 1).im * I := (re_add_im _).symm
    rw [h4] at h3
    nth_rewrite 3 [h5] at h3
    rw [hc, map_add, map_smul, map_smul, real_smul, real_smul]
    linear_combination h3 / 2 + (j 1).im * A I * I_sq
  have hv : v = (v.re - v.im / (j 1).im * (j 1).re) • (1 : ℂ) + (v.im / (j 1).im) • j 1 := by
    apply Complex.ext
    · simp
    · simp [hpos.ne']
  rw [hv]
  simp only [map_add, map_smul, h2, h1, map_neg]
  simp only [real_smul]
  linear_combination (-((v.im / (j 1).im : ℝ) : ℂ) * A 1) * I_mul_I

/-- **Holomorphic discs** for complex structures that depend on a parameter. -/
theorem exists_holomorphic_discs {j : ℝ × ℂ → ℂ →L[ℝ] ℂ} {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hj : ContDiffOn ℝ ∞ j O) (h2 : ∀ p ∈ O, ∀ v, j p (j p v) = -v)
    (hpos : ∀ p ∈ O, 0 < (j p 1).im) {p₀ : ℝ × ℂ} (hp₀ : p₀ ∈ O) :
    ∃ (W : Set (ℝ × ℂ)) (b : ℝ × ℂ → ℂ), IsOpen W ∧ (p₀.1, 0) ∈ W ∧ ContDiffOn ℝ ∞ b W ∧
      b (p₀.1, 0) = p₀.2 ∧ ∀ q ∈ W, (q.1, b q) ∈ O ∧ Injective (fun v => fderiv ℝ b q (0, v)) ∧
        ∀ v, fderiv ℝ b q (0, I * v) = j (q.1, b q) (fderiv ℝ b q (0, v)) := by
  have hd {p : ℝ × ℂ} (hp : p ∈ O) : conj (j p 1) - I ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    have := hpos p hp
    simp at h1
    linarith
  have hj1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => j p 1) O := hj.clm_apply contDiffOn_const
  have hμ : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (I - j p 1) / (conj (j p 1) - I)) O := by
    simp only [div_eq_mul_inv]
    exact (contDiffOn_const.sub hj1).mul (((conjCLE.contDiff.comp_contDiffOn hj1).sub
      contDiffOn_const).inv fun p hp => hd hp)
  have h1 : ‖(I - j p₀ 1) / (conj (j p₀ 1) - I)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hd hp₀))]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    have := hpos p₀ hp₀
    simp
    nlinarith
  obtain ⟨e, he₀, heO, hes, het, he⟩ := exists_isothermal hO hμ hp₀ h1
  let c (q : ℝ × ℂ) : ℝ × ℂ := (q.1, (e p₀).2 + q.2)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  let b (q : ℝ × ℂ) : ℂ := (e.symm (c q)).2
  have hb {q : ℝ × ℂ} (hq : c q ∈ e.target) : e.symm (c q) = (q.1, b q) := by
    have h4 := (he _ (e.map_target hq)).1
    rw [e.right_inv hq] at h4
    exact Prod.ext h4.symm rfl
  have hc0 : c (p₀.1, 0) = e p₀ := Prod.ext (he _ he₀).1.symm (add_zero _)
  have hW : IsOpen (c ⁻¹' e.target) := e.open_target.preimage hc.continuous
  have hbs : ContDiffOn ℝ ∞ b (c ⁻¹' e.target) :=
    contDiff_snd.comp_contDiffOn (het.comp hc.contDiffOn fun q hq => hq)
  refine ⟨c ⁻¹' e.target, b, hW, ?_, hbs, ?_, fun q hq => ?_⟩
  · rw [mem_preimage, hc0]
    exact e.map_source he₀
  · simp only [b, hc0, e.left_inv he₀]
  have h5 : (q.1, b q) ∈ e.source := hb hq ▸ e.map_target hq
  set L := (fderiv ℝ (fun q => (e q).2) (q.1, b q)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have h6 (v : ℂ) : L (fderiv ℝ b q (0, v)) = v := by
    have h7 := ((hes.differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds h5)).snd.hasFDerivAt.comp q (hasFDerivAt_fst.prodMk
        ((hbs.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq)).hasFDerivAt)
    have h8 : HasFDerivAt (fun q : ℝ × ℂ => (e p₀).2 + q.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) q :=
      hasFDerivAt_snd.const_add (e p₀).2
    have h9 := h7.congr_of_eventuallyEq (f₁ := fun q : ℝ × ℂ => (e p₀).2 + q.2) <| by
      filter_upwards [hW.mem_nhds hq] with q' hq'
      have := congrArg Prod.snd (e.right_inv hq')
      rw [hb hq'] at this
      exact this.symm
    exact DFunLike.congr_fun (h9.unique h8) (0, v)
  have h7 (v : ℂ) : L (j (q.1, b q) v) = I * L v :=
    map_eq_I_mul (h2 _ (heO h5)) (hpos _ (heO h5)) (he _ h5).2.2.2 v
  have h8 : Injective L := LinearMap.injective_iff_surjective.2 fun v => ⟨_, h6 v⟩
  refine ⟨heO h5, fun v w h => ?_, fun v => h8 ?_⟩
  · rw [← h6 v, ← h6 w]
    exact congrArg L h
  · rw [h6, h7, h6]

/-- **Holomorphic discs** for a smooth complex structure on a part of the plane. -/
theorem exists_holomorphic_disc {j : ℂ → ℂ →L[ℝ] ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hj : ContDiffOn ℝ ∞ j O) (h2 : ∀ z ∈ O, ∀ v, j z (j z v) = -v)
    (hpos : ∀ z ∈ O, 0 < (j z 1).im) {z₀ : ℂ} (hz : z₀ ∈ O) :
    ∃ b : ℂ → ℂ, ContDiffOn ℝ ∞ b (ball 0 1) ∧ MapsTo b (ball 0 1) O ∧ b 0 = z₀ ∧
      map b (𝓝 0) = 𝓝 z₀ ∧ ∀ ζ ∈ ball (0 : ℂ) 1, fderiv ℝ b ζ 1 ≠ 0 ∧
        fderiv ℝ b ζ I = j (b ζ) (fderiv ℝ b ζ 1) := by
  obtain ⟨W, b, hW, h0, hb, hb0, h⟩ := exists_holomorphic_discs (p₀ := (0, z₀))
    (hO.preimage continuous_snd) (hj.comp contDiff_snd.contDiffOn fun p hp => hp)
    (fun p hp => h2 p.2 hp) (fun p hp => hpos p.2 hp) hz
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds h0)
  let c (ζ : ℂ) : ℝ × ℂ := (0, ε * ζ)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hcW : MapsTo c (ball 0 1) W := fun ζ hζ => hεW (by
    rw [mem_ball_zero_iff] at hζ
    simpa [c, Prod.dist_eq, abs_of_pos hε, hε] using mul_lt_of_lt_one_right hε hζ)
  have hbc : ContDiffOn ℝ ∞ (fun ζ => b (c ζ)) (ball 0 1) := hb.comp hc.contDiffOn hcW
  have hd (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) (v : ℂ) :
      fderiv ℝ (fun ζ => b (c ζ)) ζ v = fderiv ℝ b (c ζ) (0, ε * v) := by
    have h3 : HasFDerivAt c ((0 : ℂ →L[ℝ] ℝ).prod ((ε : ℂ) • ContinuousLinearMap.id ℝ ℂ)) ζ :=
      (hasFDerivAt_const 0 ζ).prodMk ((hasFDerivAt_id ζ).const_mul (ε : ℂ))
    exact DFunLike.congr_fun (((hb.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hcW hζ))).hasFDerivAt.comp ζ h3).fderiv v
  have hi (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : Injective (fderiv ℝ (fun ζ => b (c ζ)) ζ) :=
    fun v w hvw => by
      rw [hd ζ hζ, hd ζ hζ] at hvw
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hε.ne') ((h _ (hcW hζ)).2.1 hvw)
  have hc0 : b (c 0) = z₀ := by simpa [c] using hb0
  refine ⟨fun ζ => b (c ζ), hbc, fun ζ hζ => (h _ (hcW hζ)).1, hc0, ?_, fun ζ hζ => ⟨fun h3 => ?_,
    ?_⟩⟩
  · have h4 := (hbc.contDiffAt (ball_mem_nhds 0 one_pos)).hasStrictFDerivAt (by simp)
    rw [h4.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
      (hi 0 (mem_ball_self one_pos)))), hc0]
  · exact one_ne_zero (hi ζ hζ (h3.trans (map_zero _).symm))
  · rw [hd ζ hζ, hd ζ hζ, mul_one, mul_comm]
    exact (h _ (hcW hζ)).2.2 ε

end FloerAnalysis.Beltrami

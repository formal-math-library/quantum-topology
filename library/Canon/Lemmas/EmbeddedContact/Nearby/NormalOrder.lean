/-
The order of contact of a holomorphic curve with a holomorphic plane.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.BaseOrder
import Canon.Lemmas.EmbeddedContact.Ends.Strands

/-!
# The order of contact with a plane

Let `J` be an almost complex structure near the origin of `ℂ × ℂ` for which the plane `w = 0` is
holomorphic.  The second coordinate of a holomorphic curve through the origin satisfies a
Cauchy–Riemann inequality, so it vanishes near the point or has a positive order there.  The order
is at least two if the curve is tangent to the plane.

## Main results

* `EmbeddedContact.exists_hasOrder_snd`: the order of contact.
* `EmbeddedContact.eventually_hasWinding_of_hasOrder`: the order is a winding number.
-/

open Complex Filter Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace EmbeddedContact

/-- **The order** of a function at a point is its winding number on small circles. -/
theorem eventually_hasWinding_of_hasOrder {G : ℂ → ℂ} {a : ℂ} {m : ℤ} (h : HasOrder G a m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Ends.HasWinding (fun t => G (a + ε * exp (2 * π * t * I))) 1 m := by
  obtain ⟨R, L, hL, he⟩ := h
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos R)] with ε hε
  have hγ (t : ℝ) : ((Real.log ε : ℂ) + 2 * π * t * I).re < R := by
    have h1 : ((Real.log ε : ℂ) + 2 * π * t * I).re = Real.log ε := by simp
    rw [h1]
    exact (Real.log_lt_iff_lt_exp hε.1).2 hε.2
  have h1 (t : ℝ) : G (a + ε * exp (2 * π * t * I)) =
      exp (L ((Real.log ε : ℂ) + 2 * π * t * I)) := by
    rw [← (he _ (hγ t)).1, exp_add, ← ofReal_exp, Real.exp_log hε.1]
  refine ⟨fun t => (h1 t).trans_ne (exp_ne_zero _),
    fun t => (L ((Real.log ε : ℂ) + 2 * π * t * I)).im / (2 * π), ?_, fun t => ?_, ?_⟩
  · exact (continuous_im.comp (hL.comp_continuous (by fun_prop) hγ)).div_const _
  · simp only [h1]
    set w := L ((Real.log ε : ℂ) + 2 * π * t * I)
    have h2 : (2 * π * (w.im / (2 * π) : ℝ) * I : ℂ) = w.im * I := by
      push_cast
      field_simp
    rw [norm_exp, h2, ofReal_exp, ← exp_add, re_add_im]
  · have h2 := (he _ (hγ 0)).2
    have h3 : (Real.log ε : ℂ) + 2 * π * (1 : ℝ) * I =
        (Real.log ε : ℂ) + 2 * π * (0 : ℝ) * I + 2 * π * I := by
      push_cast
      ring
    simp only []
    rw [h3, h2, add_im]
    have h4 : ((m : ℂ) * (2 * π * I)).im = m * (2 * π) := by simp
    rw [h4]
    field_simp
    ring

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {h : ℂ → ℂ × ℂ} {a : ℂ}

/-- The structure along the plane `w = 0`, across the plane. -/
def acrossPlane (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((J (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))

/-- The structure maps the plane to itself. -/
theorem apply_fst_of_apply {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hT : ∀ v, T (T v) = -v)
    (h1 : T (1, 0) = (I, 0)) (v : ℂ) : T (v, 0) = (I * v, 0) := by
  have h2 : T (I, 0) = (-1, 0) := by
    rw [← h1, hT]
    simp
  have h3 : (v, (0 : ℂ)) = v.re • ((1 : ℂ), (0 : ℂ)) + v.im • (I, (0 : ℂ)) := by
    ext <;> simp
  rw [h3, map_add, map_smul, map_smul, h1, h2]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, real_smul]
  linear_combination I * re_add_im v - v.im * I_sq

/-- **The order of contact** of a holomorphic curve with a holomorphic plane. -/
theorem exists_hasOrder_snd (hJ : ContDiffAt ℝ ∞ J 0) (hJ2 : ∀ᶠ q in 𝓝 0, ∀ v, J q (J q v) = -v)
    (hJ1 : ∀ᶠ z in 𝓝 (0 : ℂ), J (z, 0) (1, 0) = (I, 0)) (hJI : ∀ v, J 0 v = I • v)
    (hh : ContDiffAt ℝ ∞ h a) (h0 : h a = 0)
    (hhJ : ∀ᶠ w in 𝓝 a, fderiv ℝ h w I = J (h w) (fderiv ℝ h w 1)) :
    (∀ᶠ w in 𝓝 a, (h w).2 = 0) ∨ ∃ m : ℕ, 0 < m ∧ HasOrder (fun w => (h w).2) a m ∧
      ((∀ v, (fderiv ℝ h a v).2 = 0) → 2 ≤ m) := by
  let j (w : ℂ) : ℂ →L[ℝ] ℂ := acrossPlane J (h w).1
  have hfst : Tendsto (fun w => (h w).1) (𝓝 a) (𝓝 0) := by
    have h1 := hh.continuousAt.fst
    rwa [ContinuousAt, h0] at h1
  have hpl : Tendsto (fun w => ((h w).1, (0 : ℂ))) (𝓝 a) (𝓝 0) :=
    hfst.prodMk_nhds tendsto_const_nhds
  have hh2 : ∀ᶠ w in 𝓝 a, ContDiffAt ℝ 3 h w :=
    (hh.of_le (m := 3) ENat.LEInfty.out).eventually (by simp)
  have hj : ContDiffAt ℝ 2 j a := by
    have h1 : ContDiffAt ℝ 2 (fun w => J ((h w).1, 0)) a := by
      refine ContDiffAt.comp (g := J) a ?_ ((hh.fst.of_le ENat.LEInfty.out).prodMk contDiffAt_const)
      rw [h0]
      exact hJ.of_le ENat.LEInfty.out
    exact contDiffAt_const.clm_comp (h1.clm_comp contDiffAt_const)
  have hj2 : ∀ᶠ w in 𝓝 a, ∀ v, j w (j w v) = -v := by
    filter_upwards [hpl.eventually hJ2, hfst.eventually hJ1] with w h2 h1 v
    have h3 := h2 (0, v)
    set p := J ((h w).1, 0) (0, v)
    have h4 : p = (p.1, 0) + (0, p.2) := by simp
    rw [h4, map_add, apply_fst_of_apply h2 h1] at h3
    have h5 := congrArg Prod.snd h3
    rw [Prod.snd_add, zero_add] at h5
    exact h5
  have hpos (v : ℂ) (hv : v ≠ 0) : 0 < (conj v * j a v).im := by
    have h1 : j a v = I * v := by
      change (J ((h a).1, 0) (0, v)).2 = I * v
      rw [h0]
      exact congrArg Prod.snd (hJI (0, v))
    rw [h1, show conj v * (I * v) = normSq v * I by rw [normSq_eq_conj_mul_self]; ring]
    simpa using hv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ᶠ w in 𝓝 a, ‖fderiv ℝ (fun w => (h w).2) w I -
      j w (fderiv ℝ (fun w => (h w).2) w 1)‖ ≤ c * ‖(h w).2‖ := by
    obtain ⟨K, V, hV, hK⟩ := (hJ.of_le (m := 1) ENat.LEInfty.out).exists_lipschitzOnWith
    have h1 : ∀ᶠ w in 𝓝 a, ‖fderiv ℝ h w‖ < ‖fderiv ℝ h a‖ + 1 :=
      (hh.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt continuousAt_const
        (lt_add_one _)
    have h2 : Tendsto h (𝓝 a) (𝓝 0) := h0 ▸ hh.continuousAt
    refine ⟨K * (‖fderiv ℝ h a‖ + 1), ?_⟩
    filter_upwards [h1, h2.eventually_mem hV, hpl.eventually_mem hV, hhJ, hh2, hpl.eventually hJ2,
      hfst.eventually hJ1] with w h1 h2 h3 h4 h5 h6 h7
    have h8 (v : ℂ) : fderiv ℝ (fun w => (h w).2) w v = (fderiv ℝ h w v).2 :=
      DFunLike.congr_fun ((h5.differentiableAt (by simp)).hasFDerivAt.snd.fderiv) v
    rw [h8, h8, h4]
    set p := fderiv ℝ h w 1 with hp
    have h9 : j w p.2 = (J ((h w).1, 0) p).2 := by
      have h9 : p = (p.1, 0) + (0, p.2) := by simp
      conv_rhs => rw [h9, map_add, apply_fst_of_apply h6 h7]
      simp [j, acrossPlane]
    rw [h9, ← Prod.snd_sub]
    refine (norm_snd_le _).trans (((J (h w) - J ((h w).1, 0)).le_opNorm p).trans ?_)
    have h10 : ‖J (h w) - J ((h w).1, 0)‖ ≤ K * ‖(h w).2‖ := by
      have := hK.norm_sub_le h2 h3
      simpa [Prod.norm_def] using this
    have h11 : ‖p‖ ≤ ‖fderiv ℝ h a‖ + 1 := by
      have := (fderiv ℝ h w).le_opNorm 1
      rw [norm_one, mul_one] at this
      exact this.trans h1.le
    calc _ ≤ K * ‖(h w).2‖ * (‖fderiv ℝ h a‖ + 1) :=
          mul_le_mul h10 h11 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hb : ∀ᶠ w in 𝓝 a, ContDiffAt ℝ 2 (fun w => (h w).2) w :=
    hh2.mono fun w hw => (hw.of_le (by norm_num)).snd
  refine (CauchyTransform.eventually_eq_zero_or_exists_pow_of_field hj hj2 hpos hb hc).imp_right
    fun ⟨m, q, hq, hqc, hqm⟩ => ?_
  have h1 : HasOrder (fun w => CauchyTransform.frame (j w) (h w).2) a m := by
    have h2 := (BorderedFloer.Strips.Adjunction.hasOrder_sub_pow a m).mul
      (BorderedFloer.Strips.Adjunction.hasOrder_zero_of_ne hqc hq)
    rw [add_zero] at h2
    exact h2.congr (eventually_nhdsWithin_of_eventually_nhds hqm)
  have h2 : HasOrder (fun w => (h w).2) a m := by
    refine h1.of_re_div_pos (eventually_nhdsWithin_of_eventually_nhds
      (hb.mono fun w hw => hw.continuousAt)) ?_
    filter_upwards [h1.eventually_ne_zero, eventually_nhdsWithin_of_eventually_nhds
      (CauchyTransform.eventually_pos hj.continuousAt hpos)] with w h2 h3
    exact CauchyTransform.frame_re_pos (h3 _ fun h4 => h2 (by rw [h4, map_zero]))
  have hm : m ≠ 0 := by
    rintro rfl
    have h3 := hqm.self_of_nhds
    rw [h0, pow_zero, one_mul, Prod.snd_zero, map_zero] at h3
    exact hq h3.symm
  refine ⟨m, hm.pos, h2, fun hd => ?_⟩
  by_contra hm2
  obtain rfl : m = 1 := by omega
  have h3 : (fun w => (h w).2) =o[𝓝 a] fun w => w - a := by
    have h3 : HasFDerivAt (fun w => (h w).2) (0 : ℂ →L[ℝ] ℂ) a := by
      have h4 := (hh.differentiableAt (by simp)).hasFDerivAt.snd
      rwa [show (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ h a) = 0 from
        ContinuousLinearMap.ext hd] at h4
    simpa [h0] using h3.isLittleO
  have h4 : ∀ᶠ w in 𝓝 a, ‖CauchyTransform.frame (j w)‖ < ‖CauchyTransform.frame (j a)‖ + 1 :=
    (CauchyTransform.continuousAt_frame hj.continuousAt).norm.eventually_lt continuousAt_const
      (lt_add_one _)
  set B := ‖CauchyTransform.frame (j a)‖ + 1
  have hB : 0 < B := by positivity
  have hqa : 0 < ‖q a‖ := norm_pos_iff.2 hq
  have h5 : ∀ᶠ w in 𝓝 a, ‖q a‖ / 2 < ‖q w‖ :=
    continuousAt_const.eventually_lt hqc.self_of_nhds.norm (half_lt_self hqa)
  obtain ⟨w, ⟨h6, h7, h8, h9⟩, hw⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    ((h3.def (show 0 < ‖q a‖ / (2 * B) by positivity)).and (h4.and (h5.and hqm)))).and
      (self_mem_nhdsWithin (s := {a}ᶜ))).exists
  have h10 : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have h11 := congrArg norm h9
  rw [norm_mul, pow_one] at h11
  have h12 : ‖w - a‖ * ‖q w‖ ≤ B * (‖q a‖ / (2 * B) * ‖w - a‖) := by
    rw [← h11]
    exact ((CauchyTransform.frame (j w)).le_opNorm _).trans
      (mul_le_mul h7.le h6 (norm_nonneg _) hB.le)
  have h13 : B * (‖q a‖ / (2 * B) * ‖w - a‖) = ‖w - a‖ * (‖q a‖ / 2) := by field_simp
  rw [h13] at h12
  exact absurd (le_of_mul_le_mul_left h12 h10) (not_le.2 h8)

end EmbeddedContact

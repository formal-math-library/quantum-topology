/-
The deep point at the middle vertex in the coordinate at the puncture.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndWeight

/-!
# The deep point in the coordinate at the puncture

With `ε` the exponential of that coordinate at which the half plane point is `1 + ε`, the shift of
the coordinates of the turned strip is a branch of the logarithm of `2 + ε`, a holomorphic
function of the coordinate whose derivative is at most `|ε|`.  So the deep point is one function
of that coordinate, and deep at the puncture it is, with its derivative, uniformly near the
translation by `2 T - log 2 / π`, whatever the level and the neck.

## Main results

* `FarFloer.Signs.hasDerivAt_deepLog`: the derivative of the shift.
* `FarFloer.Signs.exists_deriv_deepWeight_le`: one bound for the slopes of the weights.
* `FarFloer.Signs.exists_deep_map`: the deep point near a translation.
-/

open scoped Real ContDiff Topology
open Set Filter Metric Complex FloerAnalysis
open FarFloer.ContactIndependence (halfPlanePoint)

noncomputable section

namespace FarFloer.Signs

/-- The difference of the half plane point and one, in the coordinate at the puncture. -/
def deepExp (w : ℂ) : ℂ :=
  exp (-(π * I * (w - 1)))

/-- The shift of the coordinates, in the coordinate at the puncture. -/
def deepLog (w : ℂ) : ℂ :=
  -(I / π) * log (2 + deepExp w)

/-- The size of the difference decays at the puncture. -/
theorem norm_deepExp (w : ℂ) : ‖deepExp w‖ = Real.exp (π * w.im) := by
  rw [deepExp, Complex.norm_exp]
  congr 1
  simp

/-- The derivative of the shift. -/
theorem hasDerivAt_deepLog {w : ℂ} (hw : ‖deepExp w‖ < 1) :
    HasDerivAt deepLog (-(deepExp w / (2 + deepExp w))) w := by
  have hs : 2 + deepExp w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by
    have := (Complex.re_le_norm (-deepExp w)).trans_lt (by rwa [norm_neg])
    simp at this ⊢
    linarith))
  have hd := ((((((hasDerivAt_id w).sub_const 1).const_mul (π * I : ℂ)).neg).cexp).const_add
    2).clog hs |>.const_mul (-(I / π) : ℂ)
  refine (hd : HasDerivAt deepLog _ w).congr_deriv ?_
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [deepExp, Function.id_def, mul_one, Pi.neg_apply]
  field_simp
  rw [Complex.I_sq]
  ring

/-- At a point deep at the middle vertex the shift is that function of the coordinate. -/
theorem cornerShift_eq_deepLog {x : ℝ × ℝ} (hx : x ∈ FloerAnalysis.triangleStrip) :
    cornerShift x = holoMap deepLog (cornerCoord x) := by
  set z := equivRealProdCLM.symm x with hz
  have he : cornerExp 0 z = halfPlanePoint x := cornerExp_zero x
  have hne : halfPlanePoint x - 1 ≠ 0 :=
    sub_ne_zero.2 (halfPlanePoint_ne_one hx)
  have hexp : deepExp (equivRealProdCLM.symm (cornerCoord x)) = halfPlanePoint x - 1 := by
    rw [show equivRealProdCLM.symm (cornerCoord x) = cornerMap 0 z from
      equivRealProdCLM.symm_apply_apply _, deepExp, cornerMap, he]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    conv_rhs => rw [← Complex.exp_log hne]
    congr 1
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [cornerShift, holoMap, deepLog, hexp, show 2 + (halfPlanePoint x - 1) = 1 + halfPlanePoint x
    by ring]
  ext <;> simp [Complex.equivRealProdCLM_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- One bound for the slopes of all weights. -/
theorem exists_deriv_deepWeight_le :
    ∃ C, 0 ≤ C ∧ ∀ N T u : ℝ, ∃ c, HasDerivAt (deepWeight N T) c u ∧ |c| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff (n := 1).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hall : ∀ v, |deriv Real.smoothTransition v| ≤ |C| := fun v => by
    rcases le_or_gt v 0 with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact (hC 0 (left_mem_Icc.2 zero_le_one)).trans (le_abs_self C)
      · rw [(show Real.smoothTransition =ᶠ[𝓝 v] fun _ => (0 : ℝ) from
          eventually_of_mem (Iio_mem_nhds h) fun w hw =>
            Real.smoothTransition.zero_of_nonpos (mem_Iio.1 hw).le).deriv_eq, deriv_const, abs_zero]
        exact abs_nonneg C
    rcases le_or_gt v 1 with h1 | h1
    · exact (hC v ⟨h.le, h1⟩).trans (le_abs_self C)
    · rw [(show Real.smoothTransition =ᶠ[𝓝 v] fun _ => (1 : ℝ) from
        eventually_of_mem (Ioi_mem_nhds h1) fun w hw =>
          Real.smoothTransition.one_of_one_le (mem_Ioi.1 hw).le).deriv_eq, deriv_const, abs_zero]
      exact abs_nonneg C
  refine ⟨2 * |C|, by positivity, fun N T u => ?_⟩
  have hd : ∀ v, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition v) v := fun v =>
    (Real.smoothTransition.contDiff (n := 1).differentiable one_ne_zero v).hasDerivAt
  refine ⟨_, ((hd _).comp u (((hasDerivAt_id u).neg.sub_const N).sub_const 1)).mul
    ((hd _).comp u ((((hasDerivAt_id u).add_const (2 * T)).add_const N).add_const 4)), ?_⟩
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul _).symm) <;>
    simp only [Function.comp_apply, mul_neg, mul_one, abs_mul, abs_neg]
  · exact (mul_le_of_le_one_right (abs_nonneg _) (by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)).trans (hall _)
  · exact (mul_le_of_le_one_left (abs_nonneg _) (by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)).trans (hall _)

/-- **The deep point near a translation.**  Deep at the puncture the deep point is a function of
the coordinate there that, with its derivative, is near the translation by `2 T - log 2 / π`. -/
theorem exists_deep_map {η : ℝ} (hη : 0 < η) :
    ∃ L, 1 ≤ L ∧ ∀ N T : ℝ, ∃ Θ : ℝ × ℝ → ℝ × ℝ,
      (∀ (g : ℝ × ℝ → ℝ × ℝ) x, x ∈ FloerAnalysis.triangleStrip → g x = cornerCoord x →
        deepPoint N T g x = Θ (cornerCoord x)) ∧
      ∀ y : ℝ × ℝ, y.2 < -L → ∃ D, HasFDerivAt Θ D y ∧
        ‖Θ y - (y + (0, 2 * T - Real.log 2 / π))‖ ≤ η ∧
        ‖D - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ η := by
  obtain ⟨C, hC0, hC⟩ := exists_deriv_deepWeight_le
  set e := η / (4 * (C + 1)) with he
  have he0 : 0 < e := by positivity
  have hcont : ContinuousAt (fun ε : ℂ => -(I / π) * log (2 + ε)) 0 :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).clog
      (Or.inl (by norm_num)))
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.1 hcont e he0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ u, u < -L → Real.exp (π * u) < min δ (min 1 e) := by
    refine ⟨-(Real.log (min δ (min 1 e)) / π), fun u hu => ?_⟩
    rw [neg_neg, lt_div_iff₀ Real.pi_pos] at hu
    calc Real.exp (π * u) < Real.exp (Real.log (min δ (min 1 e))) :=
          Real.exp_lt_exp.2 (by linarith)
      _ = _ := Real.exp_log (lt_min hδ (lt_min one_pos he0))
  refine ⟨max 1 L, le_max_left _ _, fun N T => ⟨fun y =>
    (y.1 + deepWeight N T y.2 * (holoMap deepLog y).1, y.2 + (holoMap deepLog y).2 + 2 * T),
    fun g x hx hg => by simp only [deepPoint, hg, cornerShift_eq_deepLog hx], fun y hy => ?_⟩⟩
  set w := equivRealProdCLM.symm y with hwdef
  have hsz : ‖deepExp w‖ < min δ (min 1 e) := by
    rw [norm_deepExp, show w.im = y.2 by simp [hwdef, equivRealProdCLM_symm_apply]]
    exact hL _ (hy.trans_le (neg_le_neg (le_max_right _ _)))
  obtain ⟨h1, h2, h3⟩ : ‖deepExp w‖ < δ ∧ ‖deepExp w‖ < 1 ∧ ‖deepExp w‖ < e :=
    ⟨hsz.trans_le (min_le_left _ _), hsz.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hsz.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  set κ := -(deepExp w / (2 + deepExp w))
  have hκ : ‖κ‖ ≤ e := by
    have : 1 ≤ ‖2 + deepExp w‖ := by
      have := norm_sub_norm_le (2 : ℂ) (-deepExp w)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_two] at this
      linarith
    rw [norm_neg, norm_div]
    exact (div_le_self (norm_nonneg _) this).trans h3.le
  have hval : ‖deepLog w + I * (Real.log 2 / π : ℝ)‖ ≤ e := by
    refine le_of_eq_of_le ?_ (hnear (show dist (deepExp w) 0 < δ by rwa [dist_zero_right])).le
    rw [dist_eq_norm, deepLog, add_zero,
      show Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) by rw [Complex.ofReal_log two_pos.le]; norm_num]
    congr 1
    push_cast
    ring
  have hH : HasFDerivAt (holoMap deepLog) (planeMul κ) y :=
    hasFDerivAt_holoMap (hasDerivAt_deepLog h2)
  obtain ⟨c, hcd, hcle⟩ := hC N T y.2
  have hW : HasFDerivAt (fun a : ℝ × ℝ => deepWeight N T a.2)
      (c • ContinuousLinearMap.snd ℝ ℝ ℝ) y := hcd.comp_hasFDerivAt y hasFDerivAt_snd
  refine ⟨_, ((hasFDerivAt_fst.add (hW.mul hH.fst)).prodMk
    (((hasFDerivAt_snd.add hH.snd).add_const (2 * T)))), ?_, ?_⟩
  · have hre := (Complex.abs_re_le_norm _).trans hval
    have him := (Complex.abs_im_le_norm _).trans hval
    simp only [add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
      add_zero, add_im, mul_im, one_mul, zero_add] at hre him
    have heη : e ≤ η := by
      rw [he, div_le_iff₀ (by positivity)]
      nlinarith
    rw [norm_prod_le_iff]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, add_zero, Real.norm_eq_abs,
      add_sub_cancel_left]
    simp only [holoMap, ← hwdef, equivRealProdCLM_apply]
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hre.trans heη)
      rw [deepWeight, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    · rw [show y.2 + (deepLog w).im + 2 * T - (y.2 + (2 * T - Real.log 2 / π)) =
        (deepLog w).im + Real.log 2 / π by ring]
      exact him.trans heη
  · refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun v => ?_
    have hlin : ‖planeMul κ v‖ ≤ 2 * e * ‖v‖ := by
      have hv : ‖equivRealProdCLM.symm v‖ ≤ 2 * ‖v‖ := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [equivRealProdCLM_symm_apply, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
        linarith [norm_fst_le v, norm_snd_le v, Real.norm_eq_abs v.1, Real.norm_eq_abs v.2]
      show ‖equivRealProdCLM (equivRealProdCLM.symm v • κ)‖ ≤ _
      rw [norm_prod_le_iff, smul_eq_mul, equivRealProdCLM_apply]
      have : ‖equivRealProdCLM.symm v * κ‖ ≤ 2 * e * ‖v‖ := by
        rw [norm_mul, show 2 * e * ‖v‖ = 2 * ‖v‖ * e by ring]
        exact mul_le_mul hv hκ (norm_nonneg _) (by positivity)
      exact ⟨(Complex.abs_re_le_norm _).trans this, (Complex.abs_im_le_norm _).trans this⟩
    have hshift : |(holoMap deepLog y).1| ≤ e := by
      have hre := (Complex.abs_re_le_norm _).trans hval
      simp only [add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
        add_zero] at hre
      simpa [holoMap, ← hwdef] using hre
    have hw1 : |deepWeight N T y.2| ≤ 1 := by
      rw [deepWeight, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    rw [norm_prod_le_iff] at hlin
    have heη : e * (C + 2) ≤ η := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hv2 : |v.2| ≤ ‖v‖ := (Real.norm_eq_abs v.2) ▸ norm_snd_le v
    simp only [Real.norm_eq_abs] at hlin
    rw [norm_prod_le_iff]
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, add_sub_cancel_left, Real.norm_eq_abs]
    refine ⟨?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      nlinarith [mul_le_mul hw1 hlin.1 (abs_nonneg _) zero_le_one,
        mul_le_mul hshift (mul_le_mul hcle hv2 (abs_nonneg _) hC0) (by positivity) he0.le,
        norm_nonneg v]
    · nlinarith [hlin.2, norm_nonneg v, mul_nonneg he0.le hC0]

end FarFloer.Signs

end

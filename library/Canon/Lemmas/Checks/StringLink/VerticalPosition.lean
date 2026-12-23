/-
String links with fixed ends can be put in vertical position.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Knot.DiscStringLink.Smooth
import Canon.Lemmas.Knot.DiscStringLink.Twist

/-!
# String links and their vertical position

A string link of Habegger and Lin is a smooth embedding of `n` intervals in the cylinder
`D² × [0, 1]` with given end points, `DiscStringLink.IsSmoothStringLink`.  The string links of the
type `DiscStringLink p` are also vertical, at unit speed, near both ends.  Up to isotopy the two
notions agree: a string link can be made vertical near its ends, also when it is tangent to the
faces of the cylinder there, and this can be done along a whole isotopy.

## Main definitions and results

* `Checks.VerticalPosition.SmoothlyIsotopic`: isotopy through smooth string links.
* `Checks.VerticalPosition.exists_smoothlyIsotopic_curve`: every string link is isotopic to one in
  vertical position.
* `Checks.VerticalPosition.smoothlyIsotopic_curve_iff`: string links in vertical position are
  isotopic as such exactly when they are isotopic through arbitrary string links.
* `Checks.VerticalPosition.exists_linkHomotopic_curve`: every link-homotopy class of string links
  has a member in vertical position.
-/

open Set Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.VerticalPosition

open DiscStringLink

/-- A smooth weight that is one up to `δ / 2` and zero from `δ` on. -/
def cut (δ s : ℝ) : ℝ := 1 - smoothTransition (2 * s / δ - 1)

/-- The weight is smooth. -/
theorem contDiff_cut (δ : ℝ) : ContDiff ℝ ∞ (cut δ) :=
  contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))

/-- The weight is between zero and one. -/
theorem cut_mem (δ s : ℝ) : cut δ s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- The weight is one near the end. -/
theorem cut_of_le {δ s : ℝ} (hδ : 0 < δ) (h : s ≤ δ / 2) : cut δ s = 1 := by
  rw [cut, smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, div_le_one hδ]
  linarith

/-- The weight is zero away from the end. -/
theorem cut_of_ge {δ s : ℝ} (hδ : 0 < δ) (h : δ ≤ s) : cut δ s = 0 := by
  rw [cut, smoothTransition.one_of_one_le, sub_self]
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  linarith

/-- The slope of the weight is negative and of the order of `1 / δ`. -/
theorem exists_deriv_cut : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ > 0, ∀ s ≥ 0, deriv (cut δ) s ≤ 0 ∧
    -deriv (cut δ) s * s ≤ K := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ Icc (-1 : ℝ) 1, ‖deriv smoothTransition x‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num))
  refine ⟨2 * K, by positivity, fun δ hδ s hs => ?_⟩
  have hd : HasDerivAt (cut δ) (-(deriv smoothTransition (2 * s / δ - 1) * (2 / δ))) s := by
    have h1 : HasDerivAt (fun s => 2 * s / δ - 1) (2 / δ) s := by
      simpa using (((hasDerivAt_id s).const_mul 2).div_const δ).sub_const 1
    exact (((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (2 * s / δ - 1)).hasDerivAt.comp s h1).const_sub 1
  have hpos : 0 ≤ deriv smoothTransition (2 * s / δ - 1) := smoothTransition.monotone.deriv_nonneg
  rw [hd.deriv]
  refine ⟨neg_nonpos.2 (by positivity), ?_⟩
  rcases le_or_gt (2 * s / δ - 1) 1 with h | h
  · have hb : deriv smoothTransition (2 * s / δ - 1) ≤ K := (le_abs_self _).trans
      (hK _ ⟨by have : 0 ≤ 2 * s / δ := by positivity
                linarith, h⟩)
    have hsd : 2 / δ * s ≤ 2 := by
      have : 2 / δ * s = 2 * s / δ := by ring
      linarith
    calc _ = deriv smoothTransition (2 * s / δ - 1) * (2 / δ * s) := by ring
      _ ≤ K * 2 := mul_le_mul hb hsd (by positivity) hK0
      _ = 2 * K := mul_comm _ _
  · have h0 : deriv smoothTransition (2 * s / δ - 1) = 0 := by
      have : smoothTransition =ᶠ[𝓝 (2 * s / δ - 1)] fun _ => 1 := by
        filter_upwards [lt_mem_nhds h] with x hx
        exact smoothTransition.one_of_one_le hx.le
      rw [this.deriv_eq, deriv_const]
    rw [h0]
    simpa using hK0

/-- A linear function that grows along the vector `v` and along the vertical direction. -/
def ell (v : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℝ :=
  v.1.re • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    v.1.im • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    (v.2 + 1) • ContinuousLinearMap.snd ℝ ℂ ℝ

/-- The value of the linear function. -/
theorem ell_apply (v x : ℂ × ℝ) :
    ell v x = v.1.re * x.1.re + v.1.im * x.1.im + (v.2 + 1) * x.2 := by
  simp [ell]

/-- The linear function is bounded in terms of the vector. -/
theorem abs_ell_le (v x : ℂ × ℝ) : |ell v x| ≤ (3 * ‖v‖ + 1) * ‖x‖ := by
  have h1 : |v.1.re| ≤ ‖v‖ := (Complex.abs_re_le_norm _).trans (norm_fst_le v)
  have h2 : |v.1.im| ≤ ‖v‖ := (Complex.abs_im_le_norm _).trans (norm_fst_le v)
  have h3 : |v.2 + 1| ≤ ‖v‖ + 1 := (abs_add_le _ _).trans
    (add_le_add (norm_snd_le v) (by simp))
  have k1 : |x.1.re| ≤ ‖x‖ := (Complex.abs_re_le_norm _).trans (norm_fst_le x)
  have k2 : |x.1.im| ≤ ‖x‖ := (Complex.abs_im_le_norm _).trans (norm_fst_le x)
  have k3 : |x.2| ≤ ‖x‖ := norm_snd_le x
  rw [ell_apply]
  calc _ ≤ |v.1.re * x.1.re| + |v.1.im * x.1.im| + |(v.2 + 1) * x.2| := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ‖v‖ * ‖x‖ + ‖v‖ * ‖x‖ + (‖v‖ + 1) * ‖x‖ := by
        simp only [abs_mul]
        gcongr
    _ = _ := by ring

/-- The curve `f` is pulled, by the amount `u`, towards the vertical line over `q` near both ends
of the parameter interval. -/
def straighten (q : ℂ) (δ u : ℝ) (f : ℝ → ℂ × ℝ) (s : ℝ) : ℂ × ℝ :=
  f s + (u * (cut δ s + cut δ (1 - s))) • ((q, s) - f s)

/-- The velocity of a curve of a smooth family. -/
theorem hasDerivAt_slice {f : ℝ × ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) (t s : ℝ) :
    HasDerivAt (fun s => f (t, s)) (fderiv ℝ f (t, s) (0, 1)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact ((hf.differentiable (by simp) (t, s)).hasFDerivAt).comp_hasDerivAt s h1

/-- Near the beginning, the straightened curves of a compact family of fast curves are immersed and
injective. -/
theorem exists_injOn_straighten {q : ℂ} {f : ℝ × ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) {K : Set ℝ}
    (hK : IsCompact K) (h0 : ∀ t ∈ K, f (t, 0) = (q, 0))
    (hv : ∀ t ∈ K, 0 ≤ (deriv (fun s => f (t, s)) 0).2 ∧
      1 ≤ (deriv (fun s => f (t, s)) 0).1.re ^ 2 + (deriv (fun s => f (t, s)) 0).1.im ^ 2 +
        (deriv (fun s => f (t, s)) 0).2 ^ 2) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ δ ∈ Ioo 0 η, ∀ t ∈ K, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc 0 η, deriv (straighten q δ u fun s => f (t, s)) s ≠ 0) ∧
        InjOn (straighten q δ u fun s => f (t, s)) (Icc 0 η) := by
  obtain ⟨K₁, hK₁, hcut⟩ := exists_deriv_cut
  set D : ℝ × ℝ → ℂ × ℝ := fun z => fderiv ℝ f z (0, 1) with hD
  have hDc : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hder : ∀ t s, HasDerivAt (fun s => f (t, s)) (D (t, s)) s := hasDerivAt_slice hf
  obtain ⟨N, hN⟩ : ∃ N, ∀ t ∈ K, ‖D (t, 0)‖ ≤ N :=
    hK.exists_bound_of_continuousOn (hDc.comp (by fun_prop)).continuousOn
  set C : ℝ := 3 * |N| + 1 with hC
  have hCpos : 0 < C := by positivity
  set ε : ℝ := 1 / (2 * C * (1 + K₁)) with hε
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, ‖D (t, s) - D (t, 0)‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => ‖D (z.2, z.1) - D (z.2, 0)‖ := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hεpos))
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hη₀, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with η hη hη4' δ hδ t ht u hu
  have hη4 : η ≤ 1 / 4 := hη4'.2.le
  have hsmall : ∀ s ∈ Icc 0 η, ‖D (t, s) - D (t, 0)‖ < ε := fun s hs =>
    hball (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hη.2) t ht
  set v := D (t, 0) with hvdef
  have hv' : 0 ≤ v.2 ∧ 1 ≤ v.1.re ^ 2 + v.1.im ^ 2 + v.2 ^ 2 := by
    have := hv t ht
    rwa [(hder t 0).deriv] at this
  have hR : ∀ s ∈ Icc 0 η, ‖f (t, s) - (q, 0) - s • v‖ ≤ ε * s := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
      (f := fun s => f (t, s) - s • v) (f' := fun s => D (t, s) - v) (C := ε)
      (fun x _ => ((hder t x).sub (by simpa using (hasDerivAt_id x).smul_const v)).hasDerivWithinAt)
      (fun x hx => (hsmall x ⟨hx.1, hx.2.le.trans hs.2⟩).le) s ⟨hs.1, le_rfl⟩
    simpa [h0 t ht, sub_right_comm] using this
  have hvN : 3 * ‖v‖ + 1 ≤ C := by
    have := (hN t ht).trans (le_abs_self N)
    linarith
  have key : ∀ s ∈ Icc 0 η, ∃ V', HasDerivAt (straighten q δ u fun s => f (t, s)) V' s ∧
      0 < ell v V' := by
    intro s hs
    obtain ⟨hψ, hψs⟩ := hcut δ hδ.1 s hs.1
    have hw : HasDerivAt (fun s => u * (cut δ s + cut δ (1 - s))) (u * deriv (cut δ) s) s := by
      refine (((contDiff_cut δ).differentiable (by simp) s).hasDerivAt.const_mul
        u).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show s < 1 / 2 by linarith [hs.2])] with x hx
      rw [cut_of_ge hδ.1 (by linarith [hδ.2] : δ ≤ 1 - x), add_zero]
    have hline : HasDerivAt (fun s : ℝ => (q, s)) ((0 : ℂ), (1 : ℝ)) s :=
      (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
    refine ⟨_, (hder t s).add (hw.smul (hline.sub (hder t s))), ?_⟩
    set r := D (t, s) - v with hr
    set R := f (t, s) - (q, 0) - s • v with hRdef
    have e1 : D (t, s) = v + r := by rw [hr]; abel
    have e2 : ((q, s) : ℂ × ℝ) - f (t, s) = s • (((0 : ℂ), (1 : ℝ)) - v) - R := by
      rw [hRdef, smul_sub]
      have : s • ((0 : ℂ), (1 : ℝ)) = (q, s) - (q, 0) := by simp
      rw [this]
      abel
    have hr' : |ell v r| ≤ C * ε := (abs_ell_le v r).trans
      (mul_le_mul hvN (hsmall s hs).le (norm_nonneg _) hCpos.le)
    have hR' : |ell v R| ≤ C * (ε * s) := (abs_ell_le v R).trans
      (mul_le_mul hvN (hR s hs) (norm_nonneg _) hCpos.le)
    have hCε : C * ε * (1 + K₁) = 1 / 2 := by rw [hε]; field_simp
    have l1 : ell v v = v.1.re ^ 2 + v.1.im ^ 2 + v.2 ^ 2 + v.2 := by rw [ell_apply]; ring
    have l2 : ell v (0, 1) = v.2 + 1 := by rw [ell_apply]; simp
    rw [e2, e1]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    rw [cut_of_ge hδ.1 (by linarith [hδ.2, hs.2] : δ ≤ 1 - s), add_zero]
    obtain ⟨a0, a1⟩ := cut_mem δ s
    have ua0 : 0 ≤ u * cut δ s := mul_nonneg hu.1 a0
    have ua1 : u * cut δ s ≤ 1 := mul_le_one₀ hu.2 a0 a1
    have hCε0 : 0 < C * ε := by positivity
    have hA : 1 ≤ ell v v := by linarith [hv'.1, hv'.2]
    have hB : 1 ≤ ell v (0, 1) := by linarith [hv'.1]
    have hAB : 0 ≤ ell v v - ell v (0, 1) := by linarith [hv'.2]
    have t1 : 1 ≤ (1 - u * cut δ s) * ell v v + u * cut δ s * ell v (0, 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 ua1) (sub_nonneg.2 hA), mul_nonneg ua0 (sub_nonneg.2 hB)]
    have t2 : -(C * ε) ≤ (1 - u * cut δ s) * ell v r := by
      have h1 := (abs_le.1 hr').1
      have h2 : (1 - u * cut δ s) * -(C * ε) ≤ (1 - u * cut δ s) * ell v r :=
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ua1)
      nlinarith [mul_nonneg ua0 hCε0.le]
    have hψ0 : 0 ≤ -deriv (cut δ) s := neg_nonneg.2 hψ
    have t3 : 0 ≤ u * (-deriv (cut δ) s * s) * (ell v v - ell v (0, 1)) :=
      mul_nonneg (mul_nonneg hu.1 (mul_nonneg hψ0 hs.1)) hAB
    have t4 : -(K₁ * (C * ε)) ≤ u * -deriv (cut δ) s * ell v R := by
      have h1 := (abs_le.1 hR').1
      have h2 : u * -deriv (cut δ) s * -(C * (ε * s)) ≤ u * -deriv (cut δ) s * ell v R :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hu.1 hψ0)
      have h3 : u * (-deriv (cut δ) s * s) ≤ K₁ := (mul_le_of_le_one_left
        (mul_nonneg hψ0 hs.1) hu.2).trans hψs
      have h4 := mul_le_mul_of_nonneg_right h3 hCε0.le
      calc -(K₁ * (C * ε)) ≤ -(u * (-deriv (cut δ) s * s) * (C * ε)) := neg_le_neg h4
        _ = u * -deriv (cut δ) s * -(C * (ε * s)) := by ring
        _ ≤ _ := h2
    have hsum : C * ε + K₁ * (C * ε) = 1 / 2 := by rw [← hCε]; ring
    have : ell v v + ell v r + (u * cut δ s * (ell v (0, 1) - (ell v v + ell v r)) +
        u * deriv (cut δ) s * (s * (ell v (0, 1) - ell v v) - ell v R)) =
        ((1 - u * cut δ s) * ell v v + u * cut δ s * ell v (0, 1)) +
        (1 - u * cut δ s) * ell v r +
        u * (-deriv (cut δ) s * s) * (ell v v - ell v (0, 1)) +
        u * -deriv (cut δ) s * ell v R := by ring
    linarith
  refine ⟨fun s hs => ?_, fun s hs s' hs' e => ?_⟩
  · obtain ⟨V', hV', hpos⟩ := key s hs
    rw [hV'.deriv]
    rintro rfl
    simp at hpos
  · have hmono : StrictMonoOn (fun s => ell v (straighten q δ u (fun s => f (t, s)) s))
        (Icc 0 η) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨V', hV', -⟩ := key x hx
        exact ((ell v).continuous.continuousAt.comp hV'.continuousAt).continuousWithinAt
      · obtain ⟨V', hV', hpos⟩ := key x (interior_subset hx)
        exact hpos.trans_eq ((ell v).hasFDerivAt.comp_hasDerivAt x hV').deriv.symm
    exact hmono.injOn hs hs' (congrArg (ell v) e)

/-- The reflection of space in the middle level of the cylinder. -/
def flip (x : ℂ × ℝ) : ℂ × ℝ := (x.1, 1 - x.2)

/-- The velocity of a reflected curve that is run backwards. -/
theorem hasDerivAt_flip {f : ℝ → ℂ × ℝ} {f' : ℂ × ℝ} {s : ℝ} (hf : HasDerivAt f f' (1 - s)) :
    HasDerivAt (fun s => flip (f (1 - s))) (-f'.1, f'.2) s := by
  have h1 := hf.comp_const_sub 1 s
  have h2 : HasDerivAt (fun s => 1 - (f (1 - s)).2) f'.2 s := by
    rw [← neg_neg f'.2]
    exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s h1).const_sub 1
  exact ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s h1).prodMk h2

/-- Straightening commutes with the reflection. -/
theorem straighten_flip (q : ℂ) (δ u : ℝ) (f : ℝ → ℂ × ℝ) (s : ℝ) :
    straighten q δ u (fun s => flip (f (1 - s))) s = flip (straighten q δ u f (1 - s)) := by
  refine Prod.ext ?_ ?_ <;> simp only [straighten, flip, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel, smul_eq_mul]
  · rw [add_comm (cut δ (1 - s))]
  · ring

/-- A smooth family is straightened to a smooth family. -/
theorem contDiff_straighten (q : ℂ) (δ : ℝ) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u s : P → ℝ} {f : P → ℂ × ℝ} (hu : ContDiff ℝ ∞ u) (hs : ContDiff ℝ ∞ s)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z => f z + (u z * (cut δ (s z) + cut δ (1 - s z))) • ((q, s z) - f z) :=
  hf.add ((hu.mul (((contDiff_cut δ).comp hs).add ((contDiff_cut δ).comp
    (contDiff_const.sub hs)))).smul ((contDiff_const.prodMk hs).sub hf))

/-- The square of the Euclidean norm. -/
def sqNorm (x : ℂ × ℝ) : ℝ := x.1.re ^ 2 + x.1.im ^ 2 + x.2 ^ 2

/-- Near the end, the straightened curves of a compact family of fast curves are immersed and
injective. -/
theorem exists_injOn_straighten_top {q : ℂ} {f : ℝ × ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) {K : Set ℝ}
    (hK : IsCompact K) (h1 : ∀ t ∈ K, f (t, 1) = (q, 1))
    (hv : ∀ t ∈ K, 0 ≤ (deriv (fun s => f (t, s)) 1).2 ∧
      1 ≤ sqNorm (deriv (fun s => f (t, s)) 1)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ δ ∈ Ioo 0 η, ∀ t ∈ K, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (1 - η) 1, deriv (straighten q δ u fun s => f (t, s)) s ≠ 0) ∧
        InjOn (straighten q δ u fun s => f (t, s)) (Icc (1 - η) 1) := by
  have hft : ∀ t, ContDiff ℝ ∞ fun s => f (t, s) := fun t => hf.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ => flip (f (z.1, 1 - z.2)) := by
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => f (z.1, 1 - z.2) := hf.comp (by fun_prop)
    exact (contDiff_fst.comp h).prodMk (contDiff_const.sub (contDiff_snd.comp h))
  filter_upwards [exists_injOn_straighten (q := q) hg hK (fun t ht => by simp [flip, h1 t ht])
    fun t ht => by
      have h : HasDerivAt (fun s => f (t, s)) _ (1 - 0) :=
        ((hft t).differentiable (by simp) _).hasDerivAt
      rw [(hasDerivAt_flip h).deriv]
      simpa [sqNorm] using hv t ht] with η hη δ hδ t ht u hu
  obtain ⟨hd, hi⟩ := hη δ hδ t ht u hu
  have hV : ContDiff ℝ ∞ (straighten q δ u fun s => f (t, s)) :=
    contDiff_straighten q δ contDiff_const contDiff_id (hft t)
  have e : (straighten q δ u fun s => flip (f (t, 1 - s))) =
      fun s => flip (straighten q δ u (fun s => f (t, s)) (1 - s)) :=
    funext fun s => straighten_flip q δ u (fun s => f (t, s)) s
  simp only [e] at hd hi
  refine ⟨fun s hs h0 => hd (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ?_,
    fun s hs s' hs' h => ?_⟩
  · have h : HasDerivAt (straighten q δ u fun s => f (t, s)) 0 (1 - (1 - s)) := by
      rw [sub_sub_cancel, ← h0]
      exact (hV.differentiable (by simp) _).hasDerivAt
    rw [(hasDerivAt_flip h).deriv]
    simp
  · have := hi (x₁ := 1 - s) (x₂ := 1 - s') ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ (by simp [h])
    linarith

/-- A curve that starts in the bottom level and stays above it does not start downwards. -/
theorem deriv_snd_nonneg {f : ℝ → ℂ × ℝ} (hf : Differentiable ℝ f) (h0 : (f 0).2 = 0)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ (f s).2) : 0 ≤ (deriv f 0).2 := by
  have hd : HasDerivAt (fun s => (f s).2) (deriv f 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hf 0).hasDerivAt
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [zero_add, h0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht.1.le) (h t ht)

variable {n : ℕ}

/-- Different points of a compact family of string links stay apart. -/
theorem exists_separation {F : Fin n → ℝ × ℝ → ℂ × ℝ} (hF : ∀ i, Continuous (F i)) {K : Set ℝ}
    (hK : IsCompact K) (hinj : ∀ t ∈ K, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      F i (t, s) = F j (t, s') → i = j ∧ s = s') {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ t ∈ K, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      dist (F i (t, s)) (F j (t, s')) < ρ → i = j ∧ |s - s'| < η := by
  have h : ∀ i j, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      dist (F i (t, s)) (F j (t, s')) < ρ → i = j ∧ |s - s'| < η := by
    intro i j
    have hC : IsCompact ((K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩
        {z : ℝ × ℝ × ℝ | i ≠ j ∨ η ≤ |z.2.1 - z.2.2|}) := by
      refine (hK.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
      by_cases hij : i = j
      · simpa [hij] using isClosed_le continuous_const
          (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => |z.2.1 - z.2.2|)
      · simp [hij]
    obtain ⟨ρ, hρ, hle⟩ := hC.exists_forall_le' (a := 0)
      (f := fun z => dist (F i (z.1, z.2.1)) (F j (z.1, z.2.2)))
      (((hF i).comp (by fun_prop)).dist ((hF j).comp (by fun_prop))).continuousOn
      fun z hz => dist_pos.2 fun e => by
        obtain ⟨hij, hs⟩ := hinj z.1 hz.1.1 i j _ hz.1.2.1 _ hz.1.2.2 e
        refine hz.2.elim (fun h => h hij) fun h => ?_
        rw [hs, sub_self, abs_zero] at h
        linarith
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr t ht s hs s' hs' hlt
    by_contra hcon
    rw [not_and_or, not_lt] at hcon
    exact (hlt.trans hr.2).not_ge (hle (t, s, s') ⟨⟨ht, hs, hs'⟩, hcon⟩)
  obtain ⟨ρ, hρ, hpos⟩ := ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ρ, hpos, fun t ht i j => hρ i j t ht⟩

/-- The weights at the two ends add up to at most one. -/
theorem weight_mem {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (s : ℝ) :
    cut δ s + cut δ (1 - s) ∈ Icc (0 : ℝ) 1 := by
  rcases le_total s (1 / 2) with h | h
  · rw [cut_of_ge hδ (by linarith : δ ≤ 1 - s), add_zero]
    exact cut_mem δ s
  · rw [cut_of_ge hδ (by linarith : δ ≤ s), zero_add]
    exact cut_mem δ _

/-- Away from the ends of the parameter interval the straightened curve is the old one. -/
theorem straighten_of_mem {δ : ℝ} (hδ : 0 < δ) (q : ℂ) (u : ℝ) (f : ℝ → ℂ × ℝ) {s : ℝ}
    (hs : s ∈ Icc δ (1 - δ)) : straighten q δ u f s = f s := by
  rw [straighten, cut_of_ge hδ hs.1, cut_of_ge hδ (by linarith [hs.2] : δ ≤ 1 - s)]
  simp

/-- Straightening near the ends is a small change. -/
theorem eventually_dist_straighten {q : ℂ} {f : ℝ × ℝ → ℂ × ℝ} (hf : Continuous f) {K : Set ℝ}
    (hK : IsCompact K) (h0 : ∀ t ∈ K, f (t, 0) = (q, 0)) (h1 : ∀ t ∈ K, f (t, 1) = (q, 1))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ K, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      dist (straighten q δ u (fun s => f (t, s)) s) (f (t, s)) < ρ := by
  have e0 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, ‖((q, s) : ℂ × ℝ) - f (t, s)‖ < ρ := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : ℝ × ℝ => ‖((q, z.1) : ℂ × ℝ) - f (z.2, z.1)‖ := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [h0 t ht] using hρ))
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, ‖((q, 1 - s) : ℂ × ℝ) - f (t, 1 - s)‖ < ρ := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : ℝ × ℝ => ‖((q, 1 - z.1) : ℂ × ℝ) - f (z.2, 1 - z.1)‖ := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [h1 t ht] using hρ))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (e0.and e1)
  filter_upwards [Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with δ hδ hδ2 t ht u hu s hs
  obtain ⟨w0, w1⟩ := weight_mem hδ.1 hδ2.2.le s
  have hw : ‖u * (cut δ s + cut δ (1 - s))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 w0)]
    exact mul_le_one₀ hu.2 w0 w1
  rw [straighten, dist_eq_norm, add_sub_cancel_left]
  by_cases h : s < δ ∨ 1 - s < δ
  · rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt ?_
    rcases h with h | h
    · refine (hball (y := s) ?_).1 t ht
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact h.trans hδ.2
    · have := (hball (y := 1 - s) ?_).2 t ht
      · simpa using this
      · rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2)]
        exact h.trans hδ.2
  · rw [not_or, not_lt, not_lt] at h
    rw [cut_of_ge hδ.1 h.1, cut_of_ge hδ.1 h.2]
    simpa using hρ

variable {p : Fin n ↪ openDisc}

/-- The derivative along the parameter interval of a curve smooth on the line. -/
theorem derivWithin_eq {f : ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) s = deriv f s :=
  (hf.differentiable (by simp) s).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

/-- **Straightening.** In a compact family of string links that leave their ends fast enough, all
string links stay embedded while they are made vertical near their ends. -/
theorem eventually_isSmoothStringLink_straighten {F : Fin n → ℝ × ℝ → ℂ × ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) {K : Set ℝ} (hK : IsCompact K)
    (hL : ∀ t ∈ K, IsSmoothStringLink (centres p) fun i s => F i (t, s))
    (hv : ∀ t ∈ K, ∀ i, 1 ≤ sqNorm (deriv (fun s => F i (t, s)) 0) ∧
      1 ≤ sqNorm (deriv (fun s => F i (t, s)) 1)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ K, ∀ u ∈ Icc (0 : ℝ) 1,
      IsSmoothStringLink (centres p) fun i =>
        straighten (centres p i) δ u fun s => F i (t, s) := by
  have hFt : ∀ i t, ContDiff ℝ ∞ fun s => F i (t, s) := fun i t => (hF i).comp (by fun_prop)
  have hbot : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), _ := fun i =>
    exists_injOn_straighten (q := centres p i) (hF i) hK (fun t ht => ((hL t ht).2.2.1 i).1)
      fun t ht => ⟨deriv_snd_nonneg ((hFt i t).differentiable (by simp))
        (congrArg Prod.snd ((hL t ht).2.2.1 i).1) fun s hs => ((hL t ht).2.2.2.1 i s hs).2.1.le,
        (hv t ht i).1⟩
  have htop : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), _ := fun i =>
    exists_injOn_straighten_top (q := centres p i) (hF i) hK (fun t ht => ((hL t ht).2.2.1 i).2)
      fun t ht => ⟨by
        have h : HasDerivAt (fun s => F i (t, s)) _ (1 - 0) :=
          ((hFt i t).differentiable (by simp) _).hasDerivAt
        have h2 := deriv_snd_nonneg (f := fun s => flip (F i (t, 1 - s)))
          (fun s =>
            (hasDerivAt_flip ((hFt i t).differentiable (by simp) _).hasDerivAt).differentiableAt)
          (by simp [flip, ((hL t ht).2.2.1 i).2]) fun s hs => sub_nonneg.2
            ((hL t ht).2.2.2.1 i (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.2.le
        rwa [(hasDerivAt_flip h).deriv, sub_zero] at h2, (hv t ht i).2⟩
  obtain ⟨η, ⟨hb, hT⟩, hη⟩ := (((Filter.eventually_all.2 hbot).and
    (Filter.eventually_all.2 htop)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨ρ, hρ, hsep⟩ := exists_separation (fun i => (hF i).continuous) hK
    (fun t ht i j s hs s' hs' => (hL t ht).2.2.2.2 i j s hs s' hs')
    (show 0 < η / 4 by linarith [hη.1])
  filter_upwards [Filter.eventually_all.2 fun i => eventually_dist_straighten (hF i).continuous hK
      (fun t ht => ((hL t ht).2.2.1 i).1) (fun t ht => ((hL t ht).2.2.1 i).2) (half_pos hρ),
    Ioo_mem_nhdsGT (show 0 < η / 4 by linarith [hη.1])] with δ hdist hδ t ht u hu
  have hδη : δ ∈ Ioo 0 η := ⟨hδ.1, by linarith [hδ.2, hη.1]⟩
  have hV : ∀ i, ContDiff ℝ ∞ (straighten (centres p i) δ u fun s => F i (t, s)) := fun i =>
    contDiff_straighten (centres p i) δ contDiff_const contDiff_id (hFt i t)
  obtain ⟨-, hne, hends, hint, hinj⟩ := hL t ht
  beta_reduce at hne hends hint hinj
  refine ⟨fun i => (hV i).contDiffOn, fun i s hs => ?_, fun i => ?_, fun i s hs => ?_,
    fun i j s hs s' hs' e => ?_⟩
  · rw [derivWithin_eq (hV i) hs]
    rcases le_or_gt s η with h | h
    · exact (hb i δ hδη t ht u hu).1 s ⟨hs.1, h⟩
    rcases le_or_gt (1 - η) s with h' | h'
    · exact (hT i δ hδη t ht u hu).1 s ⟨h', hs.2⟩
    · have heq : (straighten (centres p i) δ u fun s => F i (t, s)) =ᶠ[𝓝 s]
          fun s => F i (t, s) := by
        filter_upwards [Ioo_mem_nhds h h'] with x hx
        exact straighten_of_mem hδ.1 _ _ _ ⟨by linarith [hx.1, hδη.2], by linarith [hx.2, hδη.2]⟩
      rw [heq.deriv_eq, ← derivWithin_eq (hFt i t) hs]
      exact hne i s hs
  · constructor <;> simp [straighten, (hends i).1, (hends i).2]
  · obtain ⟨w0, w1⟩ := weight_mem hδ.1 (by linarith [hδη.2, hη.2] : δ ≤ 1 / 2) s
    exact ((convex_ball (0 : ℂ) 1).prod (convex_Ioo (0 : ℝ) 1)).add_smul_sub_mem (hint i s hs)
      ⟨(p i).2, hs⟩ ⟨mul_nonneg hu.1 w0, mul_le_one₀ hu.2 w0 w1⟩
  · beta_reduce at e
    have hd : dist (F i (t, s)) (F j (t, s')) < ρ := by
      have h1 := hdist i t ht u hu s hs
      have h2 := hdist j t ht u hu s' hs'
      rw [← e] at h2
      calc _ ≤ _ := dist_triangle_left _ _ (straighten (centres p i) δ u (fun s => F i (t, s)) s)
        _ < ρ / 2 + ρ / 2 := add_lt_add h1 h2
        _ = ρ := add_halves ρ
    obtain ⟨rfl, hss⟩ := hsep t ht i j s hs s' hs' hd
    rw [abs_lt] at hss
    refine ⟨rfl, ?_⟩
    rcases le_or_gt s (η / 2) with h | h
    · exact (hb i δ hδη t ht u hu).2 ⟨hs.1, by linarith [hη.1]⟩
        ⟨hs'.1, by linarith [hη.1, hss.1]⟩ e
    rcases le_or_gt (1 - η / 2) s with h' | h'
    · exact (hT i δ hδη t ht u hu).2 ⟨by linarith [hη.1], hs.2⟩
        ⟨by linarith [hη.1, hss.2], hs'.2⟩ e
    · rw [straighten_of_mem hδ.1 _ _ _ ⟨by linarith [hδ.2, hη.1], by linarith [hδ.2, hη.1]⟩,
        straighten_of_mem hδ.1 _ _ _ ⟨by linarith [hδ.2, hη.1, hss.2],
          by linarith [hδ.2, hη.1, hss.1]⟩] at e
      exact (hinj i i s hs s' hs' e).2

section OfCurves

variable {V : Fin n → ℝ → ℂ × ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i))
  (h : IsSmoothStringLink (centres p) V)
  (hc : ∃ ε > 0, ∀ i s, s ≤ ε ∨ 1 - ε ≤ s → V i s = (centres p i, s))

include hc in
/-- The curves are vertical beyond the ends. -/
theorem eq_of_notMem (i : Fin n) {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) : V i s = (centres p i, s) := by
  obtain ⟨ε, hε, hc⟩ := hc
  refine hc i s ?_
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  exact hs ⟨hε.trans hcon.1, by linarith [hcon.2]⟩

include h hc in
/-- The curves stay over the open disc. -/
theorem fst_mem_ball (i : Fin n) (s : ℝ) : (V i s).1 ∈ openDisc := by
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · exact (h.2.2.2.1 i s hs).1
  · rw [eq_of_notMem hc i hs]
    exact (p i).2

include hV h hc in
/-- The curves are immersed. -/
theorem deriv_ne_zero (i : Fin n) (s : ℝ) : deriv (V i) s ≠ 0 := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [← derivWithin_eq (hV i) hs]
    exact h.2.1 i s hs
  · have e : V i =ᶠ[𝓝 s] fun s => (centres p i, s) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with x hx
      exact eq_of_notMem hc i fun hx' => hx ⟨hx'.1.le, hx'.2.le⟩
    have h1 : HasDerivAt (fun s : ℝ => (centres p i, s)) ((0 : ℂ), (1 : ℝ)) s :=
      (hasDerivAt_const s _).prodMk (hasDerivAt_id s)
    rw [e.deriv_eq, h1.deriv]
    simp

/-- A smooth string link whose curves are smooth on the line and vertical, at unit speed, beyond
parameters near `0` and `1` is a string link in vertical position. -/
def ofCurves : DiscStringLink p :=
  ⟨(fun i s => ⟨(V i s).1, fst_mem_ball h hc i s⟩, fun i s => (V i s).2),
    fun i => contMDiff_openDisc (contDiff_fst.comp (hV i)), fun i => contDiff_snd.comp (hV i),
    let ⟨ε, hε, hc⟩ := hc
    ⟨ε, hε, fun i s hs => ⟨Subtype.ext (congrArg Prod.fst (hc i s hs)),
      congrArg Prod.snd (hc i s hs)⟩⟩,
    fun i s => by
      rw [ModelWithCorners.interior_eq_univ]
      exact mem_univ _,
    fun i s h0 h1 => (h.2.2.2.1 i s ⟨h0, h1⟩).2,
    fun i s => by
      have hd : HasDerivAt (V i) (deriv (V i) s) s :=
        ((hV i).differentiable (by simp) s).hasDerivAt
      have h1 : HasDerivAt (fun s => (V i s).1) (deriv (V i) s).1 s :=
        (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s hd
      have h2 : HasDerivAt (fun s => (V i s).2) (deriv (V i) s).2 s :=
        (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s hd
      by_contra hcon
      rw [not_or, not_not, not_not, h2.deriv] at hcon
      refine deriv_ne_zero hV h hc i s (Prod.ext ?_ hcon.2)
      have h3 := (HasMFDerivAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ))
        (f := fun s => (⟨(V i s).1, fst_mem_ball h hc i s⟩ : openDisc))
        ⟨(contMDiff_openDisc (contDiff_fst.comp (hV i))).continuous.continuousAt,
          h1.hasFDerivAt.hasFDerivWithinAt⟩).symm.trans hcon.1
      exact (one_smul ℝ _).symm.trans (DFunLike.congr_fun h3 (1 : ℝ)),
    fun i j s s' hs hh => by
      have e : V i s = V j s' := Prod.ext (congrArg Subtype.val hs) hh
      have hI : ∀ k x, x ∈ Icc (0 : ℝ) 1 → (V k x).2 ∈ Icc (0 : ℝ) 1 := fun k x hx => by
        by_cases hx' : x ∈ Ioo (0 : ℝ) 1
        · exact Ioo_subset_Icc_self (h.2.2.2.1 k x hx').2
        · rwa [eq_of_notMem hc k hx']
      have hO : ∀ k x, x ∉ Icc (0 : ℝ) 1 → V k x = (centres p k, x) := fun k x hx =>
        eq_of_notMem hc k fun hx' => hx (Ioo_subset_Icc_self hx')
      by_cases h1 : s ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : s' ∈ Icc (0 : ℝ) 1
      · exact h.2.2.2.2 i j s h1 s' h2 e
      · have := hI i s h1
        rw [e, hO j s' h2] at this
        exact absurd this h2
      · have := hI j s' h2
        rw [← e, hO i s h1] at this
        exact absurd this h1
      · rw [hO i s h1, hO j s' h2, Prod.mk.injEq] at e
        exact ⟨p.injective (Subtype.ext e.1), e.2⟩⟩

end OfCurves

/-- A change of parameter of the unit interval with slope `1 + l * M` at both ends. -/
def speed (M : ℕ) (l s : ℝ) : ℝ := s + l / 4 * ((2 * s - 1) ^ (2 * M + 1) - (2 * s - 1))

/-- The change of parameter fixes `0`. -/
theorem speed_zero (M : ℕ) (l : ℝ) : speed M l 0 = 0 := by
  simp [speed, Odd.neg_one_pow ⟨M, rfl⟩]

/-- The change of parameter fixes `1`. -/
theorem speed_one (M : ℕ) (l : ℝ) : speed M l 1 = 1 := by
  norm_num [speed]

/-- The slope of the change of parameter. -/
theorem hasDerivAt_speed (M : ℕ) (l s : ℝ) :
    HasDerivAt (speed M l) (1 + l / 2 * ((2 * M + 1) * (2 * s - 1) ^ (2 * M) - 1)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  refine ((hasDerivAt_id s).add (((h1.pow (2 * M + 1)).sub h1).const_mul (l / 4))).congr_deriv ?_
  push_cast
  ring

/-- The slope is positive. -/
theorem deriv_speed_pos (M : ℕ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    0 < deriv (speed M l) s := by
  rw [(hasDerivAt_speed M l s).deriv]
  have : 0 ≤ (2 * M + 1) * (2 * s - 1) ^ (2 * M) := by
    rw [pow_mul]
    positivity
  nlinarith [mul_nonneg hl.1 this, hl.1, hl.2]

/-- The change of parameter is increasing. -/
theorem strictMono_speed (M : ℕ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : StrictMono (speed M l) :=
  strictMono_of_deriv_pos (deriv_speed_pos M hl)

/-- The change of parameter preserves the open unit interval. -/
theorem speed_mem_Ioo (M : ℕ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    speed M l s ∈ Ioo (0 : ℝ) 1 :=
  ⟨(speed_zero M l).symm.trans_lt (strictMono_speed M hl hs.1),
    (strictMono_speed M hl hs.2).trans_eq (speed_one M l)⟩

/-- The change of parameter preserves the unit interval. -/
theorem speed_mem_Icc (M : ℕ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    speed M l s ∈ Icc (0 : ℝ) 1 :=
  ⟨(speed_zero M l).symm.trans_le ((strictMono_speed M hl).monotone hs.1),
    ((strictMono_speed M hl).monotone hs.2).trans_eq (speed_one M l)⟩

/-- The change of parameter is smooth, also in its size. -/
theorem contDiff_speed (M : ℕ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => speed M z.1 z.2 := by
  unfold speed
  fun_prop

/-- A string link run with another speed is a string link. -/
theorem isSmoothStringLink_speed {q : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ}
    (hL : ∀ i, ContDiff ℝ ∞ (L i)) (h : IsSmoothStringLink q L) (M : ℕ) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : IsSmoothStringLink q fun i s => L i (speed M l s) := by
  have hs : ContDiff ℝ ∞ (speed M l) := (contDiff_speed M).comp (contDiff_prodMk_right l)
  have hLs : ∀ i, ContDiff ℝ ∞ fun s => L i (speed M l s) := fun i => (hL i).comp hs
  refine ⟨fun i => (hLs i).contDiffOn, fun i s hs' => ?_, fun i => ?_, fun i s hs' =>
    h.2.2.2.1 i _ (speed_mem_Ioo M hl hs'), fun i j s h1 s' h2 e => ?_⟩
  · have hd : HasDerivAt (fun s => L i (speed M l s)) _ s :=
      (((hL i).differentiable (by simp) _).hasDerivAt).scomp s
        (hs.differentiable (by simp) s).hasDerivAt
    rw [derivWithin_eq (hLs i) hs', hd.deriv]
    refine smul_ne_zero (deriv_speed_pos M hl s).ne' ?_
    rw [← derivWithin_eq (hL i) (speed_mem_Icc M hl hs')]
    exact h.2.1 i _ (speed_mem_Icc M hl hs')
  · beta_reduce
    rw [speed_zero, speed_one]
    exact h.2.2.1 i
  · obtain ⟨hij, hss⟩ := h.2.2.2.2 i j _ (speed_mem_Icc M hl h1) _ (speed_mem_Icc M hl h2) e
    exact ⟨hij, (strictMono_speed M hl).injective hss⟩

/-- The initial and final velocities grow with the speed. -/
theorem sqNorm_deriv_speed {f : ℝ → ℂ × ℝ} (hf : Differentiable ℝ f) (M : ℕ) (l : ℝ) {e : ℝ}
    (he : e = 0 ∨ e = 1) :
    sqNorm (deriv (fun s => f (speed M l s)) e) = (1 + l * M) ^ 2 * sqNorm (deriv f e) := by
  have hsp : speed M l e = e := by
    rcases he with rfl | rfl
    · exact speed_zero M l
    · exact speed_one M l
  have h1 : HasDerivAt (speed M l) (1 + l * M) e := by
    refine (hasDerivAt_speed M l e).congr_deriv ?_
    have : (2 * e - 1) ^ (2 * M) = 1 := by
      rw [pow_mul]
      rcases he with rfl | rfl <;> norm_num
    rw [this]
    ring
  have h2 : HasDerivAt (fun s => f (speed M l s)) ((1 + l * M) • deriv f e) e := by
    have h3 := (hf (speed M l e)).hasDerivAt.scomp e h1
    rwa [hsp] at h3
  rw [h2.deriv]
  simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, smul_eq_mul]
  ring

/-- The Euclidean norm of a vector that is not zero is positive. -/
theorem sqNorm_pos {x : ℂ × ℝ} (hx : x ≠ 0) : 0 < sqNorm x := by
  by_contra h
  have h1 : x.1.re ^ 2 + x.1.im ^ 2 + x.2 ^ 2 ≤ 0 := not_lt.1 h
  refine hx (Prod.ext (Complex.ext ?_ ?_) ?_) <;> refine pow_eq_zero_iff two_ne_zero |>.1 ?_ <;>
    nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2]

/-- Finitely many positive numbers become large when they are multiplied by a large square. -/
theorem exists_speed {ι : Type*} [Finite ι] (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ M : ℕ, ∀ i, 1 ≤ (1 + M : ℝ) ^ 2 * c i := by
  refine (Filter.eventually_all.2 fun i => ?_ : ∀ᶠ M : ℕ in Filter.atTop, _).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (c i)⁻¹] with M hM
  have h1 : (1 : ℝ) ≤ 1 + M := by simp
  calc (1 : ℝ) = (c i)⁻¹ * c i := (inv_mul_cancel₀ (hc i).ne').symm
    _ ≤ (1 + M) ^ 2 * c i := by
        refine mul_le_mul_of_nonneg_right ?_ (hc i).le
        nlinarith

/-- The curve that is pulled by the amount one is vertical near both ends. -/
theorem straighten_one_of_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (q : ℂ) (f : ℝ → ℂ × ℝ) {s : ℝ}
    (hs : s ≤ δ / 2 ∨ 1 - δ / 2 ≤ s) : straighten q δ 1 f s = (q, s) := by
  rw [straighten]
  rcases hs with hs | hs
  · rw [cut_of_le hδ hs, cut_of_ge hδ (by linarith : δ ≤ 1 - s)]
    simp
  · rw [cut_of_ge hδ (by linarith : δ ≤ s), cut_of_le hδ (by linarith : 1 - s ≤ δ / 2)]
    simp

/-- An isotopy of string links over the points `q`: a smooth family of string links. -/
def SmoothlyIsotopic (q : Fin n → ℂ) (L L' : Fin n → ℝ → ℂ × ℝ) : Prop :=
  ∃ F : Fin n → ℝ × ℝ → ℂ × ℝ, (∀ i, ContDiffOn ℝ ∞ (F i) (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsSmoothStringLink q fun i s => F i (t, s)) ∧
    ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, F i (0, s) = L i s ∧ F i (1, s) = L' i s

/-- Curves that agree on the parameter interval are string links together. -/
theorem isSmoothStringLink_congr {q : Fin n → ℂ} {L L' : Fin n → ℝ → ℂ × ℝ}
    (h : IsSmoothStringLink q L) (e : ∀ i, EqOn (L' i) (L i) (Icc 0 1)) :
    IsSmoothStringLink q L' := by
  refine ⟨fun i => (h.1 i).congr (e i), fun i s hs => ?_, fun i => ?_, fun i s hs => ?_,
    fun i j s hs s' hs' he => ?_⟩
  · rw [derivWithin_congr (e i) (e i hs)]
    exact h.2.1 i s hs
  · rw [e i ⟨le_rfl, zero_le_one⟩, e i ⟨zero_le_one, le_rfl⟩]
    exact h.2.2.1 i
  · rw [e i (Ioo_subset_Icc_self hs)]
    exact h.2.2.2.1 i s hs
  · rw [e i hs, e j hs'] at he
    exact h.2.2.2.2 i j s hs s' hs' he

/-- **Vertical position.** Every string link is isotopic to one in vertical position. -/
theorem exists_smoothlyIsotopic_curve {L : Fin n → ℝ → ℂ × ℝ}
    (hL : IsSmoothStringLink (centres p) L) :
    ∃ γ : DiscStringLink p, SmoothlyIsotopic (centres p) L γ.curve := by
  -- extend the curves to the line
  have hext : ∀ i, ∃ g : ℝ → ℂ × ℝ, ContDiff ℝ ∞ g ∧ EqOn g (L i) (Icc 0 1) := fun i => by
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (P := ℝ) (V := ℂ × ℝ) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ
      zero_lt_one (f := fun z => L i z.2) ((hL.1 i).comp contDiff_snd.contDiffOn fun z hz => hz.2)
    rw [univ_prod_univ, contDiffOn_univ] at hg
    exact ⟨fun t => g (0, t), hg.comp (contDiff_const.prodMk contDiff_id),
      fun t ht => hgf 0 trivial t ht⟩
  choose G hG hGL using hext
  have hGl : IsSmoothStringLink (centres p) G := isSmoothStringLink_congr hL hGL
  have hne : ∀ i, ∀ e ∈ Icc (0 : ℝ) 1, deriv (G i) e ≠ 0 := fun i e he => by
    rw [← derivWithin_eq (hG i) he]
    exact hGl.2.1 i e he
  obtain ⟨M, hM⟩ := exists_speed
    (Sum.elim (fun i => sqNorm (deriv (G i) 0)) fun i => sqNorm (deriv (G i) 1))
    (Sum.rec (fun i => sqNorm_pos (hne i 0 (by simp))) fun i => sqNorm_pos (hne i 1 (by simp)))
  -- speed up, then straighten
  set l : ℝ → ℝ := fun t => smoothTransition (2 * t) with hl
  set u : ℝ → ℝ := fun t => smoothTransition (2 * t - 1) with hu
  have hlc : ContDiff ℝ ∞ l := smoothTransition.contDiff.comp (by fun_prop)
  have huc : ContDiff ℝ ∞ u := smoothTransition.contDiff.comp (by fun_prop)
  have hl01 : ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set F : Fin n → ℝ × ℝ → ℂ × ℝ := fun i z => G i (speed M (l z.1) z.2) with hF
  have hFc : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    (hG i).comp ((contDiff_speed M).comp ((hlc.comp contDiff_fst).prodMk contDiff_snd))
  have hFl : ∀ t, IsSmoothStringLink (centres p) fun i s => F i (t, s) := fun t =>
    isSmoothStringLink_speed hG hGl M (hl01 t)
  obtain ⟨δ, hδ, hδ0, hδ2⟩ := ((eventually_isSmoothStringLink_straighten hFc
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)) (fun t _ => hFl t) fun t ht i => by
      have h1 : l t = 1 := smoothTransition.one_of_one_le (by linarith [ht.1])
      simp only [hF, sqNorm_deriv_speed ((hG i).differentiable (by simp)) M _ (Or.inl rfl),
        sqNorm_deriv_speed ((hG i).differentiable (by simp)) M _ (Or.inr rfl), h1, one_mul]
      exact ⟨hM (Sum.inl i), hM (Sum.inr i)⟩).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  set H : Fin n → ℝ × ℝ → ℂ × ℝ := fun i z =>
    straighten (centres p i) δ (u z.1) (fun s => F i (z.1, s)) z.2 with hH
  have hHc : ∀ i, ContDiff ℝ ∞ (H i) := fun i =>
    contDiff_straighten (centres p i) δ (huc.comp contDiff_fst) contDiff_snd (hFc i)
  have hHl : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothStringLink (centres p) fun i s => H i (t, s) := by
    intro t ht
    rcases le_or_gt t (1 / 2) with h | h
    · have h0 : u t = 0 := smoothTransition.zero_of_nonpos (by linarith)
      convert hFl t using 3 with i s
      simp [hH, straighten, h0]
    · exact hδ t ⟨h.le, ht.2⟩ (u t) ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hu1 : u 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  refine ⟨ofCurves (V := fun i s => H i (1, s)) (fun i => (hHc i).comp (by fun_prop))
    (hHl 1 (by simp)) ⟨δ / 2, half_pos hδ0, fun i s hs => ?_⟩, H, fun i => (hHc i).contDiffOn, hHl,
    fun i s hs => ⟨?_, rfl⟩⟩
  · simp only [hH, hu1]
    exact straighten_one_of_le hδ0 hδ2.le _ _ hs
  · have h0 : u 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    have h1 : l 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    simp only [hH, straighten, h0, hF, h1, speed]
    simpa using hGL i hs

/-- Isotopic string links in vertical position have isotopic curves. -/
theorem smoothlyIsotopic_of_isotopic {γ γ' : DiscStringLink p}
    (h : Clasper.VerticalStringLink.Isotopic γ γ') :
    SmoothlyIsotopic (centres p) γ.curve γ'.curve := by
  obtain ⟨Γ, ⟨-, hs, hh⟩, rfl, rfl⟩ := h
  exact ⟨fun i z => DiscStringLink.curve (Γ z.1) i z.2,
    fun i => (((contMDiff_subtype_val.comp (hs i)).contDiff).prodMk (hh i)).contDiffOn,
    fun t _ => isSmoothStringLink_curve (Γ t), fun i s _ => ⟨rfl, rfl⟩⟩

/-- Straightening does not change a string that is vertical near its ends. -/
theorem straighten_of_vertical {δ : ℝ} (hδ : 0 < δ) {q : ℂ} (u : ℝ) {f : ℝ → ℂ × ℝ}
    (hf : ∀ s, s ≤ δ ∨ 1 - δ ≤ s → f s = (q, s)) (s : ℝ) : straighten q δ u f s = f s := by
  by_cases h : s ≤ δ ∨ 1 - δ ≤ s
  · rw [straighten, hf s h, sub_self, smul_zero, add_zero]
  · rw [not_or, not_le, not_le] at h
    exact straighten_of_mem hδ q u f ⟨h.1.le, h.2.le⟩

/-- A smooth map of the plane into the open disc, from its values in the plane. -/
theorem contMDiff_plane {f : ℝ × ℝ → openDisc} (h : ContDiff ℝ ∞ fun z => (f z : ℂ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f := fun z =>
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞) f univ z).1 (h.contMDiff z)

/-- **Isotopy.** String links in vertical position are isotopic as such when they are isotopic
through arbitrary string links. -/
theorem isotopic_of_smoothlyIsotopic {γ γ' : DiscStringLink p}
    (h : SmoothlyIsotopic (centres p) γ.curve γ'.curve) :
    Clasper.VerticalStringLink.Isotopic γ γ' := by
  obtain ⟨F₀, hF₀, hL₀, hends⟩ := h
  -- extend the family to the plane
  have hext : ∀ i, ∃ g : ℝ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ g ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, g (t, s) = F₀ i (t, s) := fun i => by
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn
      (fun z => F₀ i (z.1, (z.2 + 1) / 2)) ((hF₀ i).comp (by fun_prop) fun z hz =>
        ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩)
    refine ⟨fun z => g (z.1, 2 * z.2 - 1), hg.comp (by fun_prop), fun t ht s hs => ?_⟩
    refine (hgf (t, 2 * s - 1) ⟨ht, by constructor <;> linarith [hs.1, hs.2]⟩).trans ?_
    simp
  choose G hG hGF using hext
  have hGt : ∀ i t, ContDiff ℝ ∞ fun s => G i (t, s) := fun i t => (hG i).comp (by fun_prop)
  have hGl : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothStringLink (centres p) fun i s => G i (t, s) :=
    fun t ht => isSmoothStringLink_congr (hL₀ t ht) fun i s hs => hGF i t ht s hs
  -- the slowest strand at its ends
  have hslow : ∀ i : Fin n, ∀ e ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      c ≤ sqNorm (deriv (fun s => G i (t, s)) e) := fun i e he => by
    have hd : ∀ t, deriv (fun s => G i (t, s)) e = fderiv ℝ (G i) (t, e) (0, 1) := fun t =>
      (hasDerivAt_slice (hG i) t e).deriv
    have hcont : Continuous fun t => deriv (fun s => G i (t, s)) e := by
      simp only [hd]
      exact (((hG i).continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have hsq : Continuous sqNorm := by
      unfold sqNorm
      fun_prop
    exact isCompact_Icc.exists_forall_le' (hsq.comp hcont).continuousOn fun t ht => sqNorm_pos (by
      beta_reduce
      rw [← derivWithin_eq (hGt i t) he]
      exact (hGl t ht).2.1 i e he)
  choose c₀ hc₀ hcG₀ using fun i => hslow i 0 (by simp)
  choose c₁ hc₁ hcG₁ using fun i => hslow i 1 (by simp)
  obtain ⟨M, hM⟩ := exists_speed (Sum.elim c₀ c₁) (Sum.rec hc₀ hc₁)
  -- the times of the family and of the change of speed
  set τ : ℝ → ℝ := fun t => smoothTransition (3 * t - 1) with hτ
  set l : ℝ → ℝ := fun t => smoothTransition (3 * t) * smoothTransition (3 * (1 - t)) with hl
  have hτc : ContDiff ℝ ∞ τ := smoothTransition.contDiff.comp (by fun_prop)
  have hlc : ContDiff ℝ ∞ l := (smoothTransition.contDiff.comp (by fun_prop)).mul
    (smoothTransition.contDiff.comp (by fun_prop))
  have hτ01 : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hl01 : ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  set E : Fin n → ℝ × ℝ → ℂ × ℝ := fun i z => G i (τ z.1, speed M (l z.1) z.2) with hE
  have hEc : ∀ i, ContDiff ℝ ∞ (E i) := fun i => (hG i).comp ((hτc.comp contDiff_fst).prodMk
    ((contDiff_speed M).comp ((hlc.comp contDiff_fst).prodMk contDiff_snd)))
  have hEl : ∀ t, IsSmoothStringLink (centres p) fun i s => E i (t, s) := fun t =>
    isSmoothStringLink_speed (fun i => hGt i (τ t)) (hGl _ (hτ01 t)) M (hl01 t)
  -- the two ends of the family
  have hτ0 : ∀ t ≤ 1 / 3, τ t = 0 := fun t ht => smoothTransition.zero_of_nonpos (by linarith)
  have hτ1 : ∀ t ≥ 2 / 3, τ t = 1 := fun t ht => smoothTransition.one_of_one_le (by linarith)
  have hG0 : ∀ i, EqOn (fun s => G i (0, s)) (γ.curve i) (Icc 0 1) := fun i s hs =>
    (hGF i 0 (by simp) s hs).trans (hends i s hs).1
  have hG1 : ∀ i, EqOn (fun s => G i (1, s)) (γ'.curve i) (Icc 0 1) := fun i s hs =>
    (hGF i 1 (by simp) s hs).trans (hends i s hs).2
  have hunit : ∀ (η : DiscStringLink p) (i : Fin n) (g : ℝ → ℂ × ℝ), ContDiff ℝ ∞ g →
      EqOn g (η.curve i) (Icc 0 1) → ∀ e : ℝ, e = 0 ∨ e = 1 → sqNorm (deriv g e) = 1 := by
    intro η i g hg hgη e he
    have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    rw [← derivWithin_eq hg he', derivWithin_congr hgη (hgη he'),
      derivWithin_eq (contDiff_curve η i) he']
    obtain ⟨ε, hε, hε2, hc⟩ := η.exists_collar
    have h1 : HasDerivAt (fun s : ℝ => (centres p i, s)) ((0 : ℂ), (1 : ℝ)) e :=
      (hasDerivAt_const e _).prodMk (hasDerivAt_id e)
    have h2 : η.curve i =ᶠ[𝓝 e] fun s => (centres p i, s) := by
      have h3 : ∀ᶠ s in 𝓝 e, s ≤ ε ∨ 1 - ε ≤ s := by
        rcases he with rfl | rfl
        · filter_upwards [gt_mem_nhds hε] with s hs using Or.inl hs.le
        · filter_upwards [lt_mem_nhds (show 1 - ε < 1 by linarith)] with s hs using Or.inr hs.le
      filter_upwards [h3] with s hs
      exact Prod.ext (congrArg Subtype.val (hc i s hs).1) (hc i s hs).2
    rw [h2.deriv_eq, h1.deriv]
    simp [sqNorm]
  have hfast : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 1 ≤ sqNorm (deriv (fun s => E i (t, s)) 0) ∧
      1 ≤ sqNorm (deriv (fun s => E i (t, s)) 1) := by
    intro t ht i
    have hd : Differentiable ℝ fun s => G i (τ t, s) := (hGt i (τ t)).differentiable (by simp)
    have hlM : 1 ≤ (1 + l t * M) ^ 2 := one_le_pow₀ (by
      have := mul_nonneg (hl01 t).1 (Nat.cast_nonneg (α := ℝ) M)
      linarith)
    simp only [hE, sqNorm_deriv_speed hd M (l t) (Or.inl rfl),
      sqNorm_deriv_speed hd M (l t) (Or.inr rfl)]
    rcases le_or_gt t (1 / 3) with h | h
    · rw [hτ0 t h, hunit γ i _ (hGt i 0) (hG0 i) 0 (Or.inl rfl),
        hunit γ i _ (hGt i 0) (hG0 i) 1 (Or.inr rfl), mul_one]
      exact ⟨hlM, hlM⟩
    rcases le_or_gt (2 / 3) t with h' | h'
    · rw [hτ1 t h', hunit γ' i _ (hGt i 1) (hG1 i) 0 (Or.inl rfl),
        hunit γ' i _ (hGt i 1) (hG1 i) 1 (Or.inr rfl), mul_one]
      exact ⟨hlM, hlM⟩
    · have h1 : l t = 1 := by
        simp only [hl]
        rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le
          (by linarith), one_mul]
      rw [h1, one_mul]
      exact ⟨(hM (Sum.inl i)).trans (mul_le_mul_of_nonneg_left (hcG₀ i _ (hτ01 t)) (sq_nonneg _)),
        (hM (Sum.inr i)).trans (mul_le_mul_of_nonneg_left (hcG₁ i _ (hτ01 t)) (sq_nonneg _))⟩
  -- straighten the family
  obtain ⟨ε, hε, -, hc⟩ := γ.exists_collar
  obtain ⟨ε', hε', -, hc'⟩ := γ'.exists_collar
  obtain ⟨δ, ⟨⟨hδ, hδ0, hδ2⟩, -, hδε⟩, -, hδε'⟩ := (((eventually_isSmoothStringLink_straighten hEc
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun t _ => hEl t) hfast).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and (Ioo_mem_nhdsGT hε)).and
      (Ioo_mem_nhdsGT hε') |>.exists
  set V : Fin n → ℝ × ℝ → ℂ × ℝ := fun i z =>
    straighten (centres p i) δ 1 (fun s => E i (z.1, s)) z.2 with hV
  have hVc : ∀ i, ContDiff ℝ ∞ (V i) := fun i =>
    contDiff_straighten (centres p i) δ (contDiff_const (c := 1)) contDiff_snd (hEc i)
  have hE0 : ∀ t ≤ 0, ∀ i s, E i (t, s) = G i (0, s) := fun t ht i s => by
    have h1 : l t = 0 := by
      simp only [hl]
      rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    simp [hE, h1, hτ0 t (by linarith), speed]
  have hE1 : ∀ t ≥ 1, ∀ i s, E i (t, s) = G i (1, s) := fun t ht i s => by
    have h1 : l t = 0 := by
      simp only [hl]
      rw [smoothTransition.zero_of_nonpos (x := 3 * (1 - t)) (by linarith), mul_zero]
    simp [hE, h1, hτ1 t (by linarith), speed]
  have hVl : ∀ t, IsSmoothStringLink (centres p) fun i s => V i (t, s) := fun t => by
    rcases le_or_gt t 0 with h | h
    · have := hδ 0 (by simp) 1 (by simp)
      simpa only [hV, hE0 t h, hE0 0 le_rfl] using this
    rcases le_or_gt 1 t with h' | h'
    · have := hδ 1 (by simp) 1 (by simp)
      simpa only [hV, hE1 t h', hE1 1 le_rfl] using this
    · exact hδ t ⟨h.le, h'.le⟩ 1 (by simp)
  have hVe : ∀ i t s, s ≤ δ / 2 ∨ 1 - δ / 2 ≤ s → V i (t, s) = (centres p i, s) :=
    fun i t s hs => straighten_one_of_le hδ0 hδ2.le _ _ hs
  have hend : ∀ (η : DiscStringLink p) (t : ℝ), (∀ i s, s ≤ δ ∨ 1 - δ ≤ s →
      η.curve i s = (centres p i, s)) → (∀ i, EqOn (fun s => E i (t, s)) (η.curve i) (Icc 0 1)) →
      ∀ i s, V i (t, s) = η.curve i s := by
    intro η t hη hEη i s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [← straighten_of_vertical hδ0 1 (hη i) s]
      simp only [hV, straighten]
      rw [show E i (t, s) = η.curve i s from hEη i hs]
    · have hs' : s ≤ 0 ∨ 1 ≤ s := by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact hs ⟨hcon.1.le, hcon.2.le⟩
      rw [hVe i t s (hs'.imp (fun h => by linarith) fun h => by linarith),
        hη i s (hs'.imp (fun h => by linarith) fun h => by linarith)]
  refine ⟨fun t => ofCurves (V := fun i s => V i (t, s)) (fun i => (hVc i).comp (by fun_prop))
    (hVl t) ⟨δ / 2, half_pos hδ0, fun i s hs => hVe i t s hs⟩, ⟨⟨δ / 2, half_pos hδ0,
      fun t i s hs => ⟨Subtype.ext (congrArg Prod.fst (hVe i t s hs)),
        congrArg Prod.snd (hVe i t s hs)⟩⟩,
      fun i => contMDiff_plane (contDiff_fst.comp (hVc i)), fun i => contDiff_snd.comp (hVc i)⟩,
    ?_, ?_⟩
  · have := hend γ 0 (fun i s hs => Prod.ext (congrArg Subtype.val (hc i s (hs.imp
      (fun h => by linarith) fun h => by linarith)).1) (hc i s (hs.imp (fun h => by linarith)
        fun h => by linarith)).2) fun i s hs => (hE0 0 le_rfl i s).trans (hG0 i hs)
    exact Clasper.VerticalStringLink.ext (fun i s => Subtype.ext (congrArg Prod.fst (this i s)))
      fun i s => congrArg Prod.snd (this i s)
  · have := hend γ' 1 (fun i s hs => Prod.ext (congrArg Subtype.val (hc' i s (hs.imp
      (fun h => by linarith) fun h => by linarith)).1) (hc' i s (hs.imp (fun h => by linarith)
        fun h => by linarith)).2) fun i s hs => (hE1 1 le_rfl i s).trans (hG1 i hs)
    exact Clasper.VerticalStringLink.ext (fun i s => Subtype.ext (congrArg Prod.fst (this i s)))
      fun i s => congrArg Prod.snd (this i s)

/-- **Isotopy of string links in vertical position** is isotopy through arbitrary string links. -/
theorem smoothlyIsotopic_curve_iff {γ γ' : DiscStringLink p} :
    SmoothlyIsotopic (centres p) γ.curve γ'.curve ↔ Clasper.VerticalStringLink.Isotopic γ γ' :=
  ⟨isotopic_of_smoothlyIsotopic, smoothlyIsotopic_of_isotopic⟩

/-- Isotopic string links are link-homotopic. -/
theorem linkHomotopic_of_smoothlyIsotopic {q : Fin n → ℂ} {L L' : Fin n → ℝ → ℂ × ℝ}
    (hq : ∀ i, q i ∈ openDisc) (h : SmoothlyIsotopic q L L') : LinkHomotopic q L L' := by
  obtain ⟨F, hF, hL, hends⟩ := h
  refine ⟨F, fun i => (hF i).continuousOn, fun i t ht s hs => ?_, fun i t ht => (hL t ht).2.2.1 i,
    hends, fun t ht i j hij s hs s' hs' e => hij ((hL t ht).2.2.2.2 i j s hs s' hs' e).1⟩
  have hball : q i ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall (hq i)
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [show F i (t, 0) = (q i, 0) from ((hL t ht).2.2.1 i).1]
    exact ⟨hball, by simp⟩
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [show F i (t, 1) = (q i, 1) from ((hL t ht).2.2.1 i).2]
    exact ⟨hball, by simp⟩
  · have := (hL t ht).2.2.2.1 i s ⟨h0, h1⟩
    exact ⟨Metric.ball_subset_closedBall this.1, Ioo_subset_Icc_self this.2⟩

/-- **Link homotopy.** Every string link is link-homotopic to one in vertical position. -/
theorem exists_linkHomotopic_curve {L : Fin n → ℝ → ℂ × ℝ}
    (hL : IsSmoothStringLink (centres p) L) :
    ∃ γ : DiscStringLink p, LinkHomotopic (centres p) L γ.curve :=
  (exists_smoothlyIsotopic_curve hL).imp fun _ h =>
    linkHomotopic_of_smoothlyIsotopic (fun i => (p i).2) h

end Checks.VerticalPosition

end

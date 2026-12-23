/-
A smooth loop round the standard square that runs along it at the windows.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Standard

/-!
# A loop round the standard square

In polar coordinates a radius `1 / |sin θ|` near the top and the bottom, turned into `2` at the
sides, gives a smooth loop with the square in it and with the three windows on it.  The windows
are met in the order of the slots `1`, `2`, `0`.

## Main results

* `Standardisation.Extraction.exists_squareRim`: the loop.
-/

noncomputable section

open Set Filter Complex Function
open scoped Real Topology ContDiff

namespace Standardisation.Extraction

/-- The slots in their order round the square. -/
def windowSlot : Fin 3 → Fin 3 := ![1, 2, 0]

/-- The coordinate across the band of a slot of a point of the line of its window. -/
def windowCoord (k : Fin 3) (w : ℂ) : ℝ := 10 * slotSign k * (slotX k - w.re)

/-- The radius of the loop, as a function of the square of the sine of the angle. -/
def rimRadius (q : ℝ) : ℝ :=
  Real.smoothTransition ((q - 14 / 25) / (9 / 100)) * (Real.sqrt q)⁻¹ +
    (1 - Real.smoothTransition ((q - 14 / 25) / (9 / 100))) * 2

/-- Above `13 / 20` the radius is that of the horizontal line. -/
theorem rimRadius_of_le {q : ℝ} (hq : 13 / 20 ≤ q) : rimRadius q = (Real.sqrt q)⁻¹ := by
  rw [rimRadius, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀] <;> norm_num; linarith)]
  ring

/-- Below `14 / 25` the radius is two. -/
theorem rimRadius_of_ge {q : ℝ} (hq : q ≤ 14 / 25) : rimRadius q = 2 := by
  rw [rimRadius, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

/-- The radius is smooth. -/
theorem contDiff_rimRadius : ContDiff ℝ ∞ rimRadius := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge q (14 / 25) with h | h
  · exact (contDiffAt_const (c := (2 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun x hx => rimRadius_of_ge (le_of_lt hx))
  · have hw : ContDiffAt ℝ ∞ (fun q => Real.smoothTransition ((q - 14 / 25) / (9 / 100))) q :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt
    exact (hw.mul ((contDiffAt_id.sqrt (by rw [id_eq]; linarith)).inv (by positivity))).add
      ((contDiffAt_const.sub hw).mul contDiffAt_const)

/-- The radius is at least that of the square. -/
theorem le_rimRadius (q : ℝ) :
    0 < rimRadius q ∧ (14 / 25 < q → (Real.sqrt q)⁻¹ ≤ rimRadius q) := by
  have hmain : ∀ {q : ℝ}, 14 / 25 < q → (Real.sqrt q)⁻¹ ≤ rimRadius q := fun {q} h => by
    have h2 : (Real.sqrt q)⁻¹ ≤ 2 := by
      rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [rimRadius]
    nlinarith [Real.smoothTransition.nonneg ((q - 14 / 25) / (9 / 100)),
      Real.smoothTransition.le_one ((q - 14 / 25) / (9 / 100))]
  refine ⟨?_, hmain⟩
  rcases lt_or_ge (14 / 25) q with h | h
  · exact lt_of_lt_of_le (by positivity) (hmain h)
  · rw [rimRadius_of_ge h]
    norm_num

/-- The direction at the time `t`. -/
def rimDir (t : ℝ) : ℂ := circleMap 0 1 (2 * π * t)

/-- The loop. -/
def squareRim (t : ℝ) : ℂ := (rimRadius ((rimDir t).im ^ 2) : ℂ) * rimDir t

/-- The direction has norm one. -/
theorem norm_rimDir (t : ℝ) : ‖rimDir t‖ = 1 := by simp [rimDir]

/-- The radius along the loop is positive. -/
theorem rimRadius_pos (t : ℝ) : 0 < rimRadius ((rimDir t).im ^ 2) :=
  (le_rimRadius _).1

/-- The curve is a loop. -/
theorem isLoop_squareRim : Canon.PlaneCurves.IsLoop squareRim := by
  have hd : ContDiff ℝ ∞ rimDir := Canon.PlaneCurves.isLoop_circle.contDiff
  have hper : Periodic rimDir 1 := Canon.PlaneCurves.isLoop_circle.periodic
  refine ⟨(ofRealCLM.contDiff.comp (contDiff_rimRadius.comp
    ((imCLM.contDiff.comp hd).pow 2))).mul hd, fun t => by simp only [squareRim, hper t],
    fun s t h => ?_, fun t h => ?_⟩
  · refine Canon.PlaneCurves.isLoop_circle.inj s t ?_
    have hn := congrArg norm h
    simp only [squareRim, norm_mul, norm_rimDir, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (rimRadius_pos _)] at hn
    simp only [squareRim, hn] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (rimRadius_pos t).ne') h
  · have h1 : HasDerivAt rimDir ((2 * π : ℝ) * I * rimDir t) t := by
      have h2 := ((hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t
        ((hasDerivAt_id t).const_mul (2 * π)))
      simp only [mul_one, Complex.real_smul, Function.comp_def] at h2
      exact h2.congr_deriv (by simp only [rimDir]; push_cast; ring)
    have hR : ContDiff ℝ ∞ fun t => rimRadius ((rimDir t).im ^ 2) :=
      contDiff_rimRadius.comp ((imCLM.contDiff.comp hd).pow 2)
    have h3 : deriv squareRim t = ((deriv (fun t => rimRadius ((rimDir t).im ^ 2)) t : ℝ) +
        ((rimRadius ((rimDir t).im ^ 2) * (2 * π) : ℝ) : ℂ) * I) * rimDir t := by
      rw [show squareRim = (fun t => ((rimRadius ((rimDir t).im ^ 2) : ℝ) : ℂ)) * rimDir from rfl,
        ((hR.differentiable (by simp) t).hasDerivAt.ofReal_comp.mul h1).deriv]
      push_cast
      ring
    rw [h3, mul_eq_zero] at h
    rcases h with h | h
    · have := congrArg Complex.im h
      simp [(rimRadius_pos t).ne', Real.pi_ne_zero] at this
    · simpa [norm_rimDir] using congrArg norm h

/-- A unit vector is a direction of the loop. -/
theorem exists_rimDir_eq {u : ℂ} (hu : ‖u‖ = 1) : ∃ t, rimDir t = u := by
  have h : u ∈ range rimDir := by
    rw [show rimDir = fun t => circleMap 0 1 (2 * π * t) from rfl, range_circleMap_two_pi]
    exact mem_sphere_zero_iff_norm.2 hu
  exact h

/-- A point within the radius is in the closed inside of the loop. -/
theorem mem_closure_inside_squareRim {z : ℂ}
    (hz : ‖z‖ ≤ rimRadius ((z.im / ‖z‖) ^ 2)) :
    z ∈ closure (Jordan.inside (range squareRim)) := by
  obtain ⟨D, hD⟩ := exists_disc_param isLoop_squareRim
  -- beyond the loop the rays run to infinity
  have hout : ∀ (t s : ℝ), rimRadius ((rimDir t).im ^ 2) < s →
      (s : ℂ) * rimDir t ∈ Jordan.outside (range squareRim) := by
    intro t s hs
    set Rt := rimRadius ((rimDir t).im ^ 2)
    set ray := (fun s : ℝ => (s : ℂ) * rimDir t) '' Ioi Rt
    have hsub : ray ⊆ (range squareRim)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ ⟨t', he⟩
      have hx0 : 0 < x := (rimRadius_pos t).trans hx
      have hn := congrArg norm he
      simp only [squareRim, norm_mul, norm_rimDir, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (rimRadius_pos _), abs_of_pos hx0] at hn
      simp only [squareRim, hn] at he
      have hdir := mul_left_cancel₀ (ofReal_ne_zero.2 hx0.ne') he
      rw [hdir] at hn
      exact (ne_of_lt hx) hn
    obtain ⟨R, hR⟩ := (image_sphere_of_param hD ▸
      (isCompact_sphere (0 : ℂ) 1).image D.continuous).isBounded.subset_closedBall 0
    have hpre : IsPreconnected ray :=
      isPreconnected_Ioi.image _ (continuous_ofReal.mul continuous_const).continuousOn
    obtain ⟨x, hx⟩ : ∃ x, x = max s (|R| + 1) := ⟨_, rfl⟩
    have hxs : s ≤ x := hx ▸ le_max_left _ _
    have hxR : |R| + 1 ≤ x := hx ▸ le_max_right _ _
    have hfar : (x : ℂ) * rimDir t ∈ Jordan.outside (range squareRim) :=
      Jordan.compl_closedBall_subset_outside hR fun hm => by
        rw [mem_closedBall_zero_iff, norm_mul, norm_rimDir, mul_one, Complex.norm_real,
          Real.norm_eq_abs] at hm
        linarith [le_abs_self R, le_abs_self x]
    exact (hpre.subset_connectedComponentIn ⟨x, lt_of_lt_of_le hs hxs, rfl⟩ hsub).trans
      (Jordan.connectedComponentIn_subset_outside hfar) ⟨s, hs, rfl⟩
  obtain ⟨y, hy⟩ : (Jordan.inside (range squareRim)).Nonempty := by
    rw [inside_range_of_param hD]
    exact ⟨_, 0, Metric.mem_ball_self one_pos, rfl⟩
  -- short of the loop everything is in one piece
  set V : Set ℂ := {w | ∃ t, ∃ s ∈ Ico 0 (rimRadius ((rimDir t).im ^ 2)), (s : ℂ) * rimDir t = w}
  have hV : IsPreconnected V := by
    have : V = ⋃ t : ℝ,
        (fun s : ℝ => (s : ℂ) * rimDir t) '' Ico 0 (rimRadius ((rimDir t).im ^ 2)) := by
      ext w
      simp [V]
    rw [this]
    exact isPreconnected_iUnion ⟨0, mem_iInter.2 fun t => ⟨0, ⟨le_rfl, rimRadius_pos t⟩, by simp⟩⟩
      fun t => isPreconnected_Ico.image _ (continuous_ofReal.mul continuous_const).continuousOn
  have hVsub : V ⊆ (range squareRim)ᶜ := by
    rintro _ ⟨t, s, hs, rfl⟩ ⟨t', he⟩
    have hn := congrArg norm he
    simp only [squareRim, norm_mul, norm_rimDir, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (rimRadius_pos _), abs_of_nonneg hs.1] at hn
    simp only [squareRim, hn] at he
    have hs0 : 0 < s := hn ▸ rimRadius_pos t'
    have hdir := mul_left_cancel₀ (ofReal_ne_zero.2 hs0.ne') he
    rw [hdir] at hn
    exact (ne_of_lt hs.2) hn.symm
  have hpolar : ∀ w : ℂ, ∃ t, ((‖w‖ : ℝ) : ℂ) * rimDir t = w ∧
      (w ≠ 0 → rimDir t = w / ((‖w‖ : ℝ) : ℂ)) := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp, fun h => absurd rfl h⟩
    · have hn : ((‖w‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
      obtain ⟨t, ht⟩ := exists_rimDir_eq (u := w / ((‖w‖ : ℝ) : ℂ)) (by simp [hw])
      exact ⟨t, by rw [ht, mul_div_cancel₀ _ hn], fun _ => ht⟩
  have hVin : V ⊆ Jordan.inside (range squareRim) := by
    refine (hV.subset_connectedComponentIn (x := y) ?_ hVsub).trans
      (Jordan.connectedComponentIn_subset_inside hy)
    obtain ⟨t, ht, -⟩ := hpolar y
    refine ⟨t, ‖y‖, ⟨norm_nonneg y, ?_⟩, ht⟩
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hy (ht ▸ hout t _ h)
    · exact Jordan.inside_subset_compl hy ⟨t, by rw [squareRim, h, ht]⟩
  obtain ⟨t, ht, htu⟩ := hpolar z
  have hRt : ‖z‖ ≤ rimRadius ((rimDir t).im ^ 2) := by
    rcases eq_or_ne z 0 with rfl | h0
    · simpa using (rimRadius_pos t).le
    · rwa [htu h0, Complex.div_ofReal_im]
  rcases hRt.lt_or_eq with h | h
  · exact subset_closure (hVin ⟨t, ‖z‖, ⟨norm_nonneg z, h⟩, ht⟩)
  · rw [closure_inside_range_of_param hD, ← ht, h]
    exact image_mono Metric.sphere_subset_closedBall (image_sphere_of_param hD ▸ ⟨t, rfl⟩)

/-- The square is in the closed inside. -/
theorem stdSquare_subset_closure_inside :
    stdSquare ⊆ closure (Jordan.inside (range squareRim)) := by
  intro z hz
  rw [stdSquare, mem_reProdIm, mem_Icc, mem_Icc] at hz
  refine mem_closure_inside_squareRim ?_
  rcases eq_or_ne z 0 with rfl | h0
  · simpa using (le_rimRadius 0).1.le
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hn2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  set q := (z.im / ‖z‖) ^ 2 with hq
  obtain ⟨-, hmain⟩ := le_rimRadius q
  rcases lt_or_ge (14 / 25) q with h | h
  · refine le_trans ?_ (hmain h)
    rw [hq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hn, inv_div, le_div_iff₀]
    · exact mul_le_of_le_one_right hn.le (abs_le.2 hz.2)
    · rw [abs_pos]
      intro h0'
      rw [hq, h0'] at h
      norm_num at h
  · rw [rimRadius_of_ge h]
    nlinarith [mul_le_mul (abs_le.2 hz.1) (abs_le.2 hz.1) (abs_nonneg _) zero_le_one,
      mul_le_mul (abs_le.2 hz.2) (abs_le.2 hz.2) (abs_nonneg _) zero_le_one, sq_abs z.re,
      sq_abs z.im, norm_nonneg z]

/-- The loop at the angle `π / 2 - a` or `3 π / 2 + a` with `|a|` small. -/
theorem squareRim_window {a : ℝ} (ha : |a| < Real.arctan (18 / 25)) :
    squareRim (1 / 4 - a / (2 * π)) = ⟨Real.tan a, 1⟩ ∧
      squareRim (3 / 4 + a / (2 * π)) = ⟨Real.tan a, -1⟩ := by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  have hhi := Real.arctan_lt_pi_div_two (18 / 25)
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan : |Real.tan a| ≤ 18 / 25 := by
    have h1 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := a)
      (y := Real.arctan (18 / 25)) (by linarith) hhi ha2
    have h2 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := -Real.arctan (18 / 25))
      (y := a) (by linarith) (by linarith) ha1
    rw [Real.tan_arctan] at h1
    rw [Real.tan_neg, Real.tan_arctan] at h2
    exact abs_le.2 ⟨h2.le, h1.le⟩
  have hq : 13 / 20 ≤ Real.cos a ^ 2 := by
    rw [← Real.inv_one_add_tan_sq hcos.ne', le_inv_comm₀ (by norm_num) (by positivity)]
    have := sq_le_sq' (abs_le.1 htan).1 (abs_le.1 htan).2
    norm_num at this ⊢
    linarith
  have hR : rimRadius (Real.cos a ^ 2) = 1 / Real.cos a := by
    rw [rimRadius_of_le hq, Real.sqrt_sq hcos.le, one_div]
  constructor
  · have e : rimDir (1 / 4 - a / (2 * π)) = ⟨Real.sin a, Real.cos a⟩ := by
      rw [rimDir, show 2 * π * (1 / 4 - a / (2 * π)) = π / 2 - a by field_simp; ring]
      apply Complex.ext <;> simp [circleMap_zero, Complex.exp_re, Complex.exp_im,
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [squareRim, e]
    simp only [hR]
    apply Complex.ext <;>
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
        Real.tan_eq_sin_div_cos] <;>
      field_simp
  · have e : rimDir (3 / 4 + a / (2 * π)) = ⟨Real.sin a, -Real.cos a⟩ := by
      rw [rimDir, show 2 * π * (3 / 4 + a / (2 * π)) = a - π / 2 + 2 * π by field_simp; ring]
      apply Complex.ext <;> simp [circleMap_zero, Complex.exp_re, Complex.exp_im,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    rw [squareRim, e]
    simp only [neg_sq, hR]
    apply Complex.ext <;>
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
        Real.tan_eq_sin_div_cos] <;>
      field_simp

/-- The derivative of `a ↦ tan (c (a - b))` is positive for `c > 0`. -/
theorem deriv_tan_affine_pos {b c s : ℝ} (hc : 0 < c) (hs : Real.cos (c * (s - b)) ≠ 0) :
    0 < deriv (fun t => Real.tan (c * (t - b))) s := by
  rw [show (fun t => Real.tan (c * (t - b))) = Real.tan ∘ fun t => c * (id t - b) from rfl,
    ((Real.hasDerivAt_tan hs).comp s (((hasDerivAt_id s).sub_const b).const_mul c)).deriv]
  positivity

/-- **The loop round the square.**  It is a smooth loop with the square in its closed inside; on
three intervals of a period, in the order of the slots `1`, `2`, `0`, it runs along the windows,
from the coordinate `-2` across the band to `2`. -/
theorem exists_squareRim : ∃ (c : ℝ → ℂ) (l r : Fin 3 → ℝ),
    Canon.PlaneCurves.IsLoop c ∧ stdSquare ⊆ closure (Jordan.inside (range c)) ∧
    (∀ j, l j < r j) ∧ r 0 < l 1 ∧ r 1 < l 2 ∧ r 2 < l 0 + 1 ∧
    ∀ j, (∀ t ∈ Icc (l j) (r j),
        (∀ᶠ s in 𝓝 t, (c s).im = slotSign (windowSlot j)) ∧
        0 < deriv (fun s => windowCoord (windowSlot j) (c s)) t) ∧
      windowCoord (windowSlot j) (c (l j)) = -2 ∧ windowCoord (windowSlot j) (c (r j)) = 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = fun x => Real.arctan x / (2 * π) := ⟨_, rfl⟩
  have hπ : 0 < 2 * π := by positivity
  have hAmono : StrictMono A := hA ▸ fun x y h =>
    div_lt_div_of_pos_right (Real.arctan_strictMono h) hπ
  have hA14 : ∀ x, |A x| < 1 / 4 := fun x => by
    rw [hA, abs_div, abs_of_pos hπ, div_lt_iff₀ hπ]
    have := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
    linarith
  have hA0 : A 0 = 0 := by simp [hA]
  refine ⟨squareRim, ![1 / 4 - A (7 / 10), 1 / 4 - A (-(3 / 10)), 3 / 4 + A (-(1 / 5))],
    ![1 / 4 - A (3 / 10), 1 / 4 - A (-(7 / 10)), 3 / 4 + A (1 / 5)], isLoop_squareRim,
    stdSquare_subset_closure_inside, fun j => ?_, ?_, ?_, ?_, fun j => ?_⟩
  · fin_cases j <;> simp
    · exact hAmono (by norm_num)
    · exact hAmono (by norm_num)
    · exact hAmono (by norm_num)
  · simp
    linarith [hAmono (show (-(3 / 10) : ℝ) < 3 / 10 by norm_num)]
  · simp
    linarith [(abs_lt.1 (hA14 (-(7 / 10)))).1, (abs_lt.1 (hA14 (-(1 / 5)))).1]
  · simp
    linarith [(abs_lt.1 (hA14 (1 / 5))).2, (abs_lt.1 (hA14 (7 / 10))).2]
  have hmem : ∀ {x y a : ℝ}, -(18 / 25) < x → y < 18 / 25 → A x ≤ a → a ≤ A y →
      |2 * π * a| < Real.arctan (18 / 25) := fun {x y a} hx hy h1 h2 => by
    rw [hA] at h1 h2
    rw [div_le_iff₀ hπ] at h1
    rw [le_div_iff₀ hπ] at h2
    have hx' := Real.arctan_strictMono hx
    have hy' := Real.arctan_strictMono hy
    rw [Real.arctan_neg] at hx'
    rw [abs_lt]
    constructor <;> linarith
  have hval : ∀ {x : ℝ}, |x| < 18 / 25 →
      squareRim (1 / 4 - A x) = ⟨x, 1⟩ ∧ squareRim (3 / 4 + A x) = ⟨x, -1⟩ := fun {x} hx => by
    have h := squareRim_window (a := Real.arctan x) (by
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      have h1' := Real.arctan_strictMono h1
      rw [Real.arctan_neg] at h1'
      exact abs_lt.2 ⟨h1', Real.arctan_strictMono h2⟩)
    rw [hA]
    simpa [Real.tan_arctan] using h
  -- the formula near an interval
  have htop : ∀ {x y t : ℝ}, -(18 / 25) < x → y < 18 / 25 → A x ≤ 1 / 4 - t → 1 / 4 - t ≤ A y →
      ∀ᶠ s in 𝓝 t, squareRim s = ⟨Real.tan (2 * π * (1 / 4 - s)), 1⟩ ∧
        |2 * π * (1 / 4 - s)| < π / 2 := fun {x y t} hx hy h1 h2 => by
    have hc : ContinuousAt (fun s : ℝ => |2 * π * (1 / 4 - s)|) t := by fun_prop
    filter_upwards [hc.eventually (Iio_mem_nhds (hmem hx hy h1 h2))] with s hs
    have h := (squareRim_window hs).1
    rw [show 1 / 4 - 2 * π * (1 / 4 - s) / (2 * π) = s by field_simp; ring] at h
    exact ⟨h, lt_trans hs (Real.arctan_lt_pi_div_two _)⟩
  have hbot : ∀ {x y t : ℝ}, -(18 / 25) < x → y < 18 / 25 → A x ≤ t - 3 / 4 → t - 3 / 4 ≤ A y →
      ∀ᶠ s in 𝓝 t, squareRim s = ⟨Real.tan (2 * π * (s - 3 / 4)), -1⟩ ∧
        |2 * π * (s - 3 / 4)| < π / 2 := fun {x y t} hx hy h1 h2 => by
    have hc : ContinuousAt (fun s : ℝ => |2 * π * (s - 3 / 4)|) t := by fun_prop
    filter_upwards [hc.eventually (Iio_mem_nhds (hmem hx hy h1 h2))] with s hs
    have h := (squareRim_window hs).2
    rw [show 3 / 4 + 2 * π * (s - 3 / 4) / (2 * π) = s by field_simp; ring] at h
    exact ⟨h, lt_trans hs (Real.arctan_lt_pi_div_two _)⟩
  have hupper : ∀ {k : Fin 3} {t : ℝ}, slotSign k = 1 →
      (∀ᶠ s in 𝓝 t, squareRim s = ⟨Real.tan (2 * π * (1 / 4 - s)), 1⟩ ∧
        |2 * π * (1 / 4 - s)| < π / 2) →
      (∀ᶠ s in 𝓝 t, (squareRim s).im = slotSign k) ∧
        0 < deriv (fun s => windowCoord k (squareRim s)) t := fun {k t} hk h => by
    refine ⟨h.mono fun s hs => by rw [hs.1, hk], ?_⟩
    have hev : (fun s => windowCoord k (squareRim s)) =ᶠ[𝓝 t]
        fun s => 10 * Real.tan (2 * π * (s - 1 / 4)) + 10 * slotX k := h.mono fun s hs => by
      simp only [windowCoord, hs.1, hk]
      rw [show 2 * π * (s - 1 / 4) = -(2 * π * (1 / 4 - s)) by ring, Real.tan_neg]
      ring
    have hc : Real.cos (2 * π * (t - 1 / 4)) ≠ 0 := by
      rw [show 2 * π * (t - 1 / 4) = -(2 * π * (1 / 4 - t)) by ring, Real.cos_neg]
      exact (Real.cos_pos_of_mem_Ioo (abs_lt.1 h.self_of_nhds.2)).ne'
    rw [hev.deriv_eq, deriv_add_const, deriv_const_mul]
    · exact mul_pos (by norm_num) (deriv_tan_affine_pos hπ hc)
    · exact ((Real.hasDerivAt_tan hc).comp t
        (((hasDerivAt_id t).sub_const _).const_mul _)).differentiableAt
  fin_cases j
  · refine ⟨fun t ht => ?_, ?_, ?_⟩
    · simp [windowSlot] at ht ⊢
      exact hupper (by simp [slotSign]) (htop (x := 3 / 10) (y := 7 / 10) (by norm_num)
        (by norm_num) (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]))
    · simp only [windowSlot, windowCoord, Fin.zero_eta, Matrix.cons_val]
      rw [(hval (x := 7 / 10) (by norm_num)).1]
      norm_num [slotSign, slotX]
    · simp only [windowSlot, windowCoord, Fin.zero_eta, Matrix.cons_val]
      rw [(hval (x := 3 / 10) (by norm_num)).1]
      norm_num [slotSign, slotX]
  · refine ⟨fun t ht => ?_, ?_, ?_⟩
    · simp [windowSlot] at ht ⊢
      exact hupper (by simp [slotSign]) (htop (x := -(7 / 10)) (y := -(3 / 10)) (by norm_num)
        (by norm_num) (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]))
    · simp only [windowSlot, windowCoord, Fin.mk_one, Matrix.cons_val]
      rw [(hval (x := -(3 / 10)) (by norm_num)).1]
      simp [slotSign, slotX]
      norm_num
    · simp only [windowSlot, windowCoord, Fin.mk_one, Matrix.cons_val]
      rw [(hval (x := -(7 / 10)) (by norm_num)).1]
      simp [slotSign, slotX]
      norm_num
  · refine ⟨fun t ht => ?_, ?_, ?_⟩
    · simp [windowSlot] at ht ⊢
      have h := hbot (x := -(1 / 5)) (y := 1 / 5) (t := t) (by norm_num) (by norm_num)
        (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      refine ⟨h.mono fun s hs => by simp [hs.1, slotSign], ?_⟩
      have hev : (fun s => windowCoord 0 (squareRim s)) =ᶠ[𝓝 t]
          fun s => 10 * Real.tan (2 * π * (s - 3 / 4)) := h.mono fun s hs => by
        simp [windowCoord, hs.1, slotSign, slotX]
      have hc : Real.cos (2 * π * (t - 3 / 4)) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo (abs_lt.1 h.self_of_nhds.2)).ne'
      rw [hev.deriv_eq, deriv_const_mul]
      · exact mul_pos (by norm_num) (deriv_tan_affine_pos hπ hc)
      · exact ((Real.hasDerivAt_tan hc).comp t
          (((hasDerivAt_id t).sub_const _).const_mul _)).differentiableAt
    · simp only [windowSlot, windowCoord, Fin.reduceFinMk, Matrix.cons_val]
      rw [(hval (x := -(1 / 5)) (by norm_num)).2]
      norm_num [slotSign, slotX]
    · simp only [windowSlot, windowCoord, Fin.reduceFinMk, Matrix.cons_val]
      rw [(hval (x := 1 / 5) (by norm_num)).2]
      norm_num [slotSign, slotX]

end Standardisation.Extraction

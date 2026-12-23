/-
The height between the edge of a side and that of its cut.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Lift

/-!
# The height between the two edges

For a thin cut and a narrow slab the field between the edge of a side and that of its cut has a
height with the sign of the level, so of the sign of the side on its edge and of the sign of the
cut on that of the cut.  It increases except at the zeros of the slab, where it has the sign of
the barrier, and both edges are crossed as a side flow crosses them.

## Main definitions

* `Canon.Sutured.BetweenData.IsBetweenHeight`

## Main results

* `Canon.Sutured.BetweenData.exists_height`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured.BetweenData

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ} (B : BetweenData h s φ)

/-- What the height between the edges gives for the cut of width `ε` and the slab of width `r`. -/
structure IsBetweenHeight (ε r : ℝ) (f : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  /-- The height has the sign of the level. -/
  sign : ∀ x ∈ B.between ε, (0 < f x ↔ 0 < B.level r x) ∧ (f x = 0 ↔ B.level r x = 0)
  /-- The level increases at its zeros. -/
  level_increases : ∀ x ∈ B.between ε, B.level r x = 0 → 0 < rateAlong (B.field r) (B.level r) x
  /-- The height increases off the zeros of the slab. -/
  increases : ∀ x ∈ B.between ε, x ∉ B.slabZeros r → 0 < rateAlong (B.field r) f x
  /-- At the zeros of the slab the height has the sign of the barrier. -/
  slab_sign : ∀ x ∈ B.between ε, x ∈ B.slabZeros r →
    f x ≠ 0 ∧ (0 < f x ↔ 0 < SlabProfile.barrier (SlabAngle.slope r (φ x)))
  /-- The edge of the side is crossed with the rate `-s`. -/
  edge : ∀ x, h x = 0 → rateAlong (B.field r) h x = -s x ∧
    (s x = 0 → 0 < rateAlong (B.field r) s x) ∧
    (0 < f x ↔ 0 < s x) ∧ (f x = 0 ↔ s x = 0) ∧ 0 < rateAlong (B.field r) f x
  /-- The edge of the cut lies off the slab. -/
  cut_off_slab : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
    (φ x).re ≠ 1 ∧ ((φ x).re < 1 / 4 ∨ (φ x).re ≠ -1 ∧ 5 ≤ |SlabAngle.slope r (φ x)|)
  /-- The edge of the cut is crossed by its sign. -/
  cut_rate : ∃ c : N → ℝ, Continuous c ∧ ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
    0 < c x ∧ rateAlong (B.field r) (fun y => Complex.normSq (φ y - 1) * h y - ε) x =
      -(c x * (Complex.normSq (φ x - 1) * s x - h x * (φ x).im))
  /-- On the edge of the cut the height increases and has the sign of the cut. -/
  cut_sign : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
    (Complex.normSq (φ x - 1) * s x - h x * (φ x).im = 0 →
      0 < rateAlong (B.field r)
        (fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im) x) ∧
    (0 < f x ↔ 0 < Complex.normSq (φ x - 1) * s x - h x * (φ x).im) ∧
    (f x = 0 ↔ Complex.normSq (φ x - 1) * s x - h x * (φ x).im = 0) ∧
    0 < rateAlong (B.field r) f x

include B in
/-- The gauge of the sheet is smooth. -/
theorem contMDiff_gauge : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Complex.normSq (φ y - 1) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (z.re - 1) * (z.re - 1) + z.im * z.im :=
    ((Complex.reCLM.contDiff.sub contDiff_const).mul
      (Complex.reCLM.contDiff.sub contDiff_const)).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (h1.contMDiff.comp B.contMDiff_map).congr fun y => by simp [Complex.normSq_apply]

/-- The zeros of the height of the sheet's rate lie deep. -/
theorem exists_depth_saddle (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ δ > 0, ∀ x, 0 ≤ h x → B.zone ≤ (φ x).re → rateAlong B.base B.sheetHeight x = 0 →
      δ ≤ h x := by
  have hcont : Continuous (rateAlong B.base B.sheetHeight) :=
    (contMDiff_rateAlong B.contMDiff_sheetHeight B.contMDiff_base).continuous
  have hS : IsCompact ({x | 0 ≤ h x} ∩
      {x | B.zone ≤ (φ x).re ∧ rateAlong B.base B.sheetHeight x = 0}) := by
    refine hK.inter_right ?_
    exact IsClosed.inter (s₁ := {x | B.zone ≤ (φ x).re})
      (isClosed_le continuous_const (Complex.continuous_re.comp B.contMDiff_map.continuous))
      (isClosed_eq hcont continuous_const)
  rcases ({x | 0 ≤ h x} ∩
      {x | B.zone ≤ (φ x).re ∧ rateAlong B.base B.sheetHeight x = 0}).eq_empty_or_nonempty
    with he | hne
  · refine ⟨1, one_pos, fun x hx hz h0 => ?_⟩
    exact (Set.eq_empty_iff_forall_notMem.1 he x ⟨hx, hz, h0⟩).elim
  obtain ⟨x₀, ⟨hx₀, hz₀, hg₀⟩, hmin⟩ :=
    hS.exists_isMinOn hne B.contMDiff_height.continuous.continuousOn
  refine ⟨h x₀, ?_, fun x hx hz h0 => isMinOn_iff.1 hmin x ⟨hx, hz, h0⟩⟩
  rcases (show 0 ≤ h x₀ from hx₀).lt_or_eq with h0 | h0
  · exact h0
  · exact absurd hg₀ (B.sheetHeight_edge x₀ h0.symm hz₀).1.ne'

include B in
/-- A point of the edge of a cut is off a slab that is narrow for the width. -/
theorem off_slab {H ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hH : 25 * r ^ 2 * H < ε) {x : N}
    (hhH : h x ≤ H) (hx : Complex.normSq (φ x - 1) * h x - ε = 0) :
    0 < h x ∧ (φ x).re ≠ 1 ∧
      ((φ x).re < 1 / 4 ∨ (φ x).re ≠ -1 ∧ 5 ≤ |SlabAngle.slope r (φ x)|) := by
  have hg := Complex.normSq_nonneg (φ x - 1)
  have hpos : 0 < h x := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hg (not_lt.1 hn)]
  rw [B.gauge_eq hpos.le] at hx hg
  refine ⟨hpos, fun h1 => by rw [h1] at hx; linarith, ?_⟩
  refine (lt_or_ge (φ x).re (1 / 4)).imp_right fun h4 => ⟨by linarith, not_lt.1 fun hτ => ?_⟩
  have hcirc := (B.re_sq_add_im_sq hpos.le).self_of_nhds
  have h1 : 0 < r * (1 + (φ x).re) := mul_pos hr (by linarith)
  have hre : (φ x).re ≤ 1 := (abs_le.1 (B.abs_re_le hpos.le).1).2
  rw [SlabAngle.slope, abs_div, abs_of_pos h1, div_lt_iff₀ h1, abs_mul, abs_two] at hτ
  have h2 : (2 * |(φ x).im|) ^ 2 < (5 * (r * (1 + (φ x).re))) ^ 2 :=
    pow_lt_pow_left₀ hτ (by positivity) two_ne_zero
  rw [mul_pow 2 |(φ x).im|, sq_abs, show (φ x).im ^ 2 = 1 - (φ x).re ^ 2 by linarith] at h2
  have h3 : 4 * (1 - (φ x).re) < 25 * r ^ 2 * (1 + (φ x).re) := by
    nlinarith
  have h4 : (2 - 2 * (φ x).re) * h x ≤ 25 * r ^ 2 * h x := by
    gcongr
    linarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 25 by norm_num) (sq_nonneg r))
      (show 0 ≤ 1 - (φ x).re by linarith)]
  linarith [mul_le_mul_of_nonneg_left hhH (show 0 ≤ 25 * r ^ 2 by positivity)]

/-- Deep on the edge of a thin cut the rate of its height and its sign are opposite. -/
theorem cut_rate_mul_sign_neg {C d ε r : ℝ} (hd : 0 < d) (hεz : ε < d * (2 - 2 * B.zone))
    (hεC : ε * (2 * C ^ 2) < d ^ 3) {x : N} (hx : 0 ≤ h x) (hdx : d ≤ h x)
    (hcut : Complex.normSq (φ x - 1) * h x - ε = 0) (hne : (φ x).re ≠ 1)
    (hs : |s x| ≤ C) (hdh : |rateAlong (B.field r) h x| ≤ C)
    (hsh : SlabAngle.speedShift r (φ x) = 0) :
    rateAlong (B.field r) (fun y => Complex.normSq (φ y - 1) * h y - ε) x *
      (Complex.normSq (φ x - 1) * s x - h x * (φ x).im) < 0 := by
  have hcirc := (B.re_sq_add_im_sq hx).self_of_nhds
  have hre := (abs_le.1 (B.abs_re_le hx).1).2
  rw [B.gauge_eq hx] at hcut
  have hgd : (2 - 2 * (φ x).re) * d ≤ ε := by
    linarith [mul_le_mul_of_nonneg_left hdx (show 0 ≤ 2 - 2 * (φ x).re by linarith)]
  have hz : B.zone ≤ (φ x).re := by
    by_contra hlt
    nlinarith [mul_pos hd (sub_pos.2 (not_le.1 hlt))]
  have hrate : rateAlong (B.field r) (fun y => Complex.normSq (φ y - 1) * h y - ε) x =
      (2 - 2 * (φ x).re) * rateAlong (B.field r) h x + h x * (φ x).im := by
    have ev : (fun y => Complex.normSq (φ y - 1) * h y - ε) =ᶠ[𝓝 x]
        fun y => (2 + -2 * (φ y).re) * h y + -ε := by
      filter_upwards [B.re_sq_add_im_sq hx] with y hy
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero]
      linear_combination h y * hy
    have hre' := B.mdifferentiableAt_re x
    have hh := B.contMDiff_height.mdifferentiable (by simp) x
    rw [rateAlong, ev.mfderiv_eq]
    show rateAlong (B.field r) (fun y => (2 + -2 * (φ y).re) * h y + -ε) x = _
    rw [rateAlong_add _ (u := fun y => (2 + -2 * (φ y).re) * h y)
        ((mdifferentiableAt_const.add (mdifferentiableAt_const.mul hre')).mul hh)
        mdifferentiableAt_const,
      rateAlong_mul _ (u := fun y => 2 + -2 * (φ y).re)
        (mdifferentiableAt_const.add (mdifferentiableAt_const.mul hre')) hh,
      rateAlong_add _ (u := fun _ => (2 : ℝ)) (v := fun y => -2 * (φ y).re)
        mdifferentiableAt_const (mdifferentiableAt_const.mul hre'),
      rateAlong_mul _ mdifferentiableAt_const hre', rateAlong_const, rateAlong_const,
      rateAlong_const, (B.rateAlong_re_im _ hx).1, B.turn_field, hsh, B.turn_base x hx hz]
    ring
  rw [hrate, B.gauge_eq hx]
  set g := 2 - 2 * (φ x).re with hg
  have hg0 : 0 < g := by
    rcases lt_or_eq_of_le hre with h1 | h1
    · linarith
    · exact absurd h1 hne
  -- both are small next to `h im φ`
  have hbig : g * C < |h x * (φ x).im| := by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hs
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [sq_abs, mul_pow (h x), show (φ x).im ^ 2 = (1 - (φ x).re) * (1 + (φ x).re) by
      linear_combination hcirc]
    have h1 : g * C ^ 2 * d < d ^ 2 * (1 / 2) * d := by
      nlinarith [mul_le_mul_of_nonneg_right hgd (sq_nonneg C)]
    have h2 : g * C ^ 2 < d ^ 2 * (1 / 2) := lt_of_mul_lt_mul_right h1 hd.le
    calc (g * C) ^ 2 = g * (g * C ^ 2) := by ring
      _ < g * (d ^ 2 * (1 / 2)) := mul_lt_mul_of_pos_left h2 hg0
      _ ≤ h x ^ 2 * ((1 - (φ x).re) * (1 + (φ x).re)) := by
          have h3 : g * (1 / 2) ≤ (1 - (φ x).re) * (1 + (φ x).re) := by
            rw [hg]; nlinarith [B.zone_mem.1]
          calc g * (d ^ 2 * (1 / 2)) = d ^ 2 * (g * (1 / 2)) := by ring
            _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hd.le hdx 2) h3 (by positivity) (sq_nonneg _)
  have a1 : |g * rateAlong (B.field r) h x| < |h x * (φ x).im| := by
    rw [abs_mul, abs_of_pos hg0]
    exact (mul_le_mul_of_nonneg_left hdh hg0.le).trans_lt hbig
  have a2 : |g * s x| < |h x * (φ x).im| := by
    rw [abs_mul, abs_of_pos hg0]
    exact (mul_le_mul_of_nonneg_left hs hg0.le).trans_lt hbig
  obtain ⟨b1, b2⟩ := abs_lt.1 a1
  obtain ⟨b3, b4⟩ := abs_lt.1 a2
  rcases le_or_gt 0 (h x * (φ x).im) with hp | hp
  · rw [abs_of_nonneg hp] at b1 b2 b3 b4
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [abs_of_neg hp] at b1 b2 b3 b4
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- For a thin cut and a narrow slab there is a height between the edges. -/
theorem exists_height (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      ∃ f : N → ℝ, B.IsBetweenHeight ε r f := by
  obtain ⟨εi, hεi, ri, hri, hinc⟩ := B.exists_level_increasing hK
  obtain ⟨δl, hδl, εl, hεl, rl, hrl, hlift⟩ := B.exists_lift hK
  obtain ⟨δs, hδs, hsaddle⟩ := B.exists_depth_saddle hK
  obtain ⟨C, hC0, hC⟩ := B.exists_rate_bound hK
  obtain ⟨H₀, hH₀⟩ := hK.bddAbove_image B.contMDiff_height.continuous.continuousOn
  set H := max H₀ 1 with hH
  have hH1 : (1 : ℝ) ≤ H := le_max_right _ _
  obtain ⟨hz1, hz2⟩ := B.zone_mem
  have hz3 : 0 < 1 - B.zone ^ 2 := sub_pos.2 (pow_lt_one₀ (by linarith) hz2 two_ne_zero)
  set d := B.depth / 2 with hd
  have hd0 : 0 < d := half_pos B.depth_pos
  set β := min (min |SlabProfile.barrier (-3)| |SlabProfile.barrier (-1)|)
    (min |SlabProfile.barrier 1| |SlabProfile.barrier 3|) with hβ
  obtain ⟨bs1, bs2, bs3, bs4⟩ := SlabProfile.barrier_signs
  have hβ0 : 0 < β := lt_min (lt_min (abs_pos.2 bs1.ne') (abs_pos.2 bs2.ne))
    (lt_min (abs_pos.2 bs3.ne') (abs_pos.2 bs4.ne))
  set ε₀ := min (min εi εl) (min (d * (1 - B.zone)) (d ^ 3 / (4 * (C + 1) ^ 2))) with hε₀
  have hε0 : 0 < ε₀ :=
    lt_min (lt_min hεi hεl) (lt_min (mul_pos hd0 (by linarith)) (by positivity))
  refine ⟨ε₀, hε0, fun ε hε => ?_⟩
  have hεa : ε ≤ εi := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ εl := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεz : ε < d * (2 - 2 * B.zone) := by
    have h1 : ε ≤ d * (1 - B.zone) := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [mul_pos hd0 (show 0 < 1 - B.zone by linarith)]
  have hεC : ε * (2 * C ^ 2) < d ^ 3 := by
    have h1 : ε * (4 * (C + 1) ^ 2) ≤ d ^ 3 :=
      (le_div_iff₀ (by positivity)).1 (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [mul_pos hε.1 hC0, mul_pos (mul_pos hε.1 hC0) hC0, hε.1]
  set r₀ := min (min (min ri rl) (1 / 2)) (min (min (Real.sqrt (1 - B.zone ^ 2) / 10)
    (ε / (26 * H))) (δs * β / (2 * (C + 1)))) with hr₀
  have hr0 : 0 < r₀ := lt_min (lt_min (lt_min hri hrl) (by norm_num))
    (lt_min (lt_min (by have := Real.sqrt_pos.2 hz3; positivity)
      (div_pos hε.1 (by positivity))) (by positivity))
  refine ⟨r₀, hr0, fun r hr => ?_⟩
  have hra : r ≤ ri := hr.2.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hrb : r ≤ rl := hr.2.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hr1 : r ≤ 1 / 2 := hr.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrI : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr1.trans (by norm_num)⟩
  have hrz : (10 * r) ^ 2 ≤ 1 - B.zone ^ 2 := by
    rw [← Real.sq_sqrt hz3.le]
    have := hr.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact pow_le_pow_left₀ (by linarith [hr.1]) (by linarith) 2
  have hrH : 25 * r ^ 2 * H < ε := by
    have h1 : r * (26 * H) ≤ ε := (le_div_iff₀ (by positivity)).1
      (hr.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have h2 : r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hrI.2 hr.1.le
    have h3 : 0 < r * H := mul_pos hr.1 (lt_of_lt_of_le one_pos hH1)
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ H by linarith)]
  obtain ⟨w, hw, hwinc⟩ := hinc ε ⟨hε.1, hεa⟩ r ⟨hr.1, hra⟩
  obtain ⟨G, hGs, hG⟩ := hlift ε ⟨hε.1, hεb⟩ r ⟨hr.1, hrb⟩
  have hgc : Continuous fun x => Complex.normSq (φ x - 1) * h x :=
    (Complex.continuous_normSq.comp (B.contMDiff_map.continuous.sub continuous_const)).mul
      B.contMDiff_height.continuous
  have hbK : IsCompact (B.between ε) := by
    refine hK.of_isClosed_subset ?_ fun x hx => hx.1
    exact (isClosed_le continuous_const B.contMDiff_height.continuous).inter
      (isClosed_le hgc continuous_const)
  have hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B.level r) :=
    B.contMDiff_sign.add (B.contMDiff_height.mul
      ((SlabAngle.contDiff_edgeFactor hr.1.ne').contMDiff.comp B.contMDiff_map))
  obtain ⟨f, hfs, hf⟩ := exists_signed_height hbK hus hGs hw hwinc fun x hx => (hG x hx).1
  have hincr : ∀ x ∈ B.between ε, x ∉ B.slabZeros r → 0 < rateAlong (B.field r) f x := by
    intro x hx hxz
    refine (hf x hx).2.2 (Or.inr ?_)
    exact (hG x hx).1.lt_of_ne fun h0 => hxz ((hG x hx).2 h0.symm).2
  have hshift : ∀ x, 0 ≤ h x → (φ x).re < B.zone → SlabAngle.speedShift r (φ x) = 0 := by
    intro x hx hxz
    refine SlabAngle.speedShift_outer ((le_or_gt (φ x).re (1 / 4)).imp_right fun h4 => ?_)
    exact SlabAngle.five_le_abs_slope (B.re_sq_add_im_sq hx).self_of_nhds hr.1 hxz.le
      (by linarith) hrz
  have hcutedge : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
      0 < h x ∧ (φ x).re ≠ 1 ∧
        ((φ x).re < 1 / 4 ∨ (φ x).re ≠ -1 ∧ 5 ≤ |SlabAngle.slope r (φ x)|) := fun x hx => by
    rcases le_or_gt 0 (h x) with h0 | h0
    · exact B.off_slab hε.1 hr.1 hrH
        ((hH₀ (mem_image_of_mem _ (show x ∈ {x | 0 ≤ h x} from h0))).trans (le_max_left _ _)) hx
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg (φ x - 1)) h0.le, hε.1]
  have hcutshift : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
      SlabAngle.speedShift r (φ x) = 0 := fun x hx =>
    SlabAngle.speedShift_outer ((hcutedge x hx).2.2.imp le_of_lt fun h => h.2)
  have hcutmem : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 → x ∈ B.between ε := fun x hx =>
    ⟨(hcutedge x hx).1.le, (sub_eq_zero.1 hx).le⟩
  have hlevel : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
      0 < Complex.normSq (φ x - 1) ∧ Complex.normSq (φ x - 1) * B.level r x =
        Complex.normSq (φ x - 1) * s x - h x * (φ x).im := fun x hx => by
    obtain ⟨hp, hne, ho⟩ := hcutedge x hx
    refine ⟨lt_of_le_of_ne (Complex.normSq_nonneg _) fun h0 => ?_,
      B.gauge_mul_level hr.1.ne' hp.le hne (ho.imp le_of_lt fun h => by linarith [h.2])⟩
    rw [← h0] at hx; linarith [hε.1]
  have hexact : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 → h x < B.depth →
      rateAlong (B.field r) (fun y => Complex.normSq (φ y - 1) * h y - ε) x =
        -(Complex.normSq (φ x - 1) * s x - h x * (φ x).im) := fun x hx hxd => by
    have hp := (hcutedge x hx).1
    have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Complex.normSq (φ y - 1) * h y) x := by
      exact (B.contMDiff_gauge.mul B.contMDiff_height).mdifferentiable (by simp) x
    simp only [sub_eq_add_neg (Complex.normSq _ * h _) ε]
    rw [rateAlong_add _ (u := fun y => Complex.normSq (φ y - 1) * h y) hm mdifferentiableAt_const,
      rateAlong_const, add_zero]
    exact B.rate_gauge_height (hcutshift x hx) hp.le hxd
  have hdeep : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 → d ≤ h x →
      rateAlong (B.field r) (fun y => Complex.normSq (φ y - 1) * h y - ε) x *
        (Complex.normSq (φ x - 1) * s x - h x * (φ x).im) < 0 := fun x hx hdx =>
    have hp := (hcutedge x hx).1
    B.cut_rate_mul_sign_neg hd0 hεz hεC hp.le hdx hx (hcutedge x hx).2.1 (hC x hp.le).1
      ((hC x hp.le).2.2 r hrI).1 (hcutshift x hx)
  have hslab : ∀ x ∈ B.between ε, x ∈ B.slabZeros r →
      f x ≠ 0 ∧ (0 < f x ↔ 0 < SlabProfile.barrier (SlabAngle.slope r (φ x))) := by
    intro x hx hxz
    obtain ⟨hp, hz, hg0, hsp⟩ := hxz
    have hhδ := hsaddle x hx.1 hz hg0
    set τ := SlabAngle.slope r (φ x) with hτ
    have hβτ : β ≤ |SlabProfile.barrier τ| := by
      rcases SlabProfile.speed_eq_zero.1 hsp with h1 | h1 | h1 | h1 <;> rw [h1] <;> simp [hβ]
    have hu : B.level r x = s x + h x * (SlabProfile.barrier τ / r) := by
      rw [level, SlabAngle.edgeFactor_eq_barrier (by linarith)]
    have hbig : C < h x * (|SlabProfile.barrier τ| / r) := by
      have h1 : r * (2 * (C + 1)) ≤ δs * β := (le_div_iff₀ (by positivity)).1
        (hr.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 : δs * β ≤ h x * |SlabProfile.barrier τ| := mul_le_mul hhδ hβτ hβ0.le hp.le
      rw [mul_div_assoc', lt_div_iff₀ hr.1]
      nlinarith [mul_pos hr.1 hC0, hr.1]
    obtain ⟨hs0, hs1⟩ := abs_le.1 (hC x hx.1).1
    obtain ⟨⟨hsign, hzero⟩, -⟩ := hf x hx
    rcases lt_trichotomy (SlabProfile.barrier τ) 0 with hb | hb | hb
    · rw [abs_of_neg hb, neg_div, mul_neg] at hbig
      have hneg : B.level r x < 0 := by rw [hu]; linarith
      exact ⟨fun h0 => hneg.ne (hzero.1 h0),
        ⟨fun h0 => absurd (hsign.1 h0) (not_lt.2 hneg.le), fun h0 => absurd h0 (not_lt.2 hb.le)⟩⟩
    · exact absurd hβτ (not_le.2 (by rw [hb, abs_zero]; exact hβ0))
    · rw [abs_of_pos hb] at hbig
      have hpos : 0 < B.level r x := by rw [hu]; linarith
      exact ⟨fun h0 => hpos.ne' (hzero.1 h0), ⟨fun _ => hb, fun _ => hsign.2 hpos⟩⟩
  refine ⟨f, hfs, fun x hx => (hf x hx).1, fun x hx h0 => hwinc x hx (by rw [h0, abs_zero]; exact
    hw.le), hincr, hslab, fun x hx => ?_, fun x hx => (hcutedge x hx).2, ?_, fun x hx => ?_⟩
  · -- the edge of the side
    have hmem : x ∈ B.between ε := ⟨hx.ge, by rw [hx, mul_zero]; exact hε.1.le⟩
    have hdep : h x < B.depth := hx ▸ B.depth_pos
    obtain ⟨e1, e2⟩ := B.rate_field_edge (r := r) (hshift x hx.ge) hx.ge hdep
    obtain ⟨⟨hp, hz⟩, -⟩ := hf x hmem
    rw [B.level_edge hx] at hp hz
    refine ⟨?_, fun h0 => e2 ▸ B.sign_base x hx h0, hp, hz,
      hincr x hmem fun h0 => absurd hx h0.1.ne'⟩
    rw [e1]
    rcases le_or_gt B.zone (φ x).re with hzx | hzx
    · exact B.edge_base x hx.ge hdep hzx
    · have hg : 2 - 2 * (φ x).re ≠ 0 := by linarith
      have := B.edge_base_mul x hx.ge hdep
      rw [hx, zero_mul, zero_mul, add_zero, ← mul_neg] at this
      exact mul_left_cancel₀ hg this
  · -- the factor at the edge of the cut
    set S : N → ℝ := fun x => Complex.normSq (φ x - 1) * s x - h x * (φ x).im with hS
    set R : N → ℝ := rateAlong (B.field r) fun y => Complex.normSq (φ y - 1) * h y - ε with hR
    have hE : IsCompact ({x | 0 ≤ h x} ∩
        {x | d ≤ h x ∧ Complex.normSq (φ x - 1) * h x - ε = 0}) :=
      hK.inter_right ((isClosed_le continuous_const B.contMDiff_height.continuous).inter
        (isClosed_eq (hgc.sub continuous_const) continuous_const))
    have hSc : Continuous S := ((Complex.continuous_normSq.comp
      (B.contMDiff_map.continuous.sub continuous_const)).mul B.contMDiff_sign.continuous).sub
      (B.contMDiff_height.continuous.mul (Complex.continuous_im.comp B.contMDiff_map.continuous))
    obtain ⟨m, hm, hmS⟩ : ∃ m > 0, ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 → d ≤ h x →
        m ≤ S x ^ 2 := by
      rcases ({x | 0 ≤ h x} ∩
          {x | d ≤ h x ∧ Complex.normSq (φ x - 1) * h x - ε = 0}).eq_empty_or_nonempty
        with he | hne
      · exact ⟨1, one_pos, fun x hx hdx =>
          (Set.eq_empty_iff_forall_notMem.1 he x ⟨hd0.le.trans hdx, hdx, hx⟩).elim⟩
      · obtain ⟨x₀, ⟨-, hd₀, hc₀⟩, hmin⟩ := hE.exists_isMinOn hne (hSc.pow 2).continuousOn
        refine ⟨S x₀ ^ 2, lt_of_le_of_ne (sq_nonneg _) fun h0 => ?_,
          fun x hx hdx => isMinOn_iff.1 hmin x ⟨hd0.le.trans hdx, hdx, hx⟩⟩
        have h1 := hdeep x₀ hc₀ hd₀
        rw [show Complex.normSq (φ x₀ - 1) * s x₀ - h x₀ * (φ x₀).im = 0 from
          pow_eq_zero_iff two_ne_zero |>.1 h0.symm, mul_zero] at h1
        exact lt_irrefl _ h1
    set χ : N → ℝ := fun x => smoothTransition ((h x - d) / d) with hχ
    have hRs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Complex.normSq (φ y - 1) * h y - ε :=
      (B.contMDiff_gauge.mul B.contMDiff_height).sub contMDiff_const
    have hWs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, B.field r x⟩ : TangentBundle (𝓡 3) N) :=
      B.contMDiff_base.add_section (((SlabAngle.contDiff_speedShift hr.1.ne').contMDiff.comp
        B.contMDiff_map).smul_section B.contMDiff_across)
    have hχc : Continuous χ := smoothTransition.continuous.comp
      ((B.contMDiff_height.continuous.sub continuous_const).div_const _)
    refine ⟨fun x => (1 - χ x) + χ x * (-(R x * S x) / max (S x ^ 2) m),
      (continuous_const.sub hχc).add (hχc.mul ((((contMDiff_rateAlong hRs hWs).continuous).mul
        hSc).neg.div ((hSc.pow 2).max continuous_const)
        fun x => (lt_max_of_lt_right hm).ne')), fun x hx => ?_⟩
    have hχ0 : 0 ≤ χ x := smoothTransition.nonneg _
    have hχ1 : χ x ≤ 1 := smoothTransition.le_one _
    rcases lt_or_ge (h x) d with hxd | hxd
    · have hz : χ x = 0 :=
        smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le)
      rw [hexact x hx (by linarith [show B.depth = 2 * d by rw [hd]; ring])]
      simp only [hz]
      exact ⟨by norm_num, by ring⟩
    · have hRS : R x * S x < 0 := hdeep x hx hxd
      have hmax : max (S x ^ 2) m = S x ^ 2 := max_eq_left (hmS x hx hxd)
      have hS0 : S x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hRS; exact lt_irrefl _ hRS
      have hq : 0 < -(R x * S x) / S x ^ 2 := div_pos (neg_pos.2 hRS) (by positivity)
      simp only [hmax]
      refine ⟨?_, ?_⟩
      · rcases hχ0.lt_or_eq with h0 | h0
        · linarith [mul_pos h0 hq]
        · rw [← h0]; norm_num
      · show R x = -((1 - χ x + χ x * (-(R x * S x) / S x ^ 2)) * S x)
        rcases lt_or_ge (h x) B.depth with hxD | hxD
        · have : R x = -S x := hexact x hx hxD
          rw [this]
          field_simp
          ring
        · have h1 : χ x = 1 := smoothTransition.one_of_one_le (by
            rw [le_div_iff₀ hd0]; linarith [show B.depth = 2 * d by rw [hd]; ring])
          rw [h1]
          field_simp
          ring
  · -- the height on the edge of the cut
    obtain ⟨hgp, hlev⟩ := hlevel x hx
    have hmem := hcutmem x hx
    obtain ⟨hp, hne, ho⟩ := hcutedge x hx
    obtain ⟨⟨hfp, hfz⟩, -⟩ := hf x hmem
    have hnotzero : x ∉ B.slabZeros r := by
      rintro ⟨-, hz, -, hsp⟩
      rcases ho with h4 | ⟨-, h5⟩
      · linarith
      · rw [SlabProfile.speed_of_four_le (by linarith)] at hsp
        exact one_ne_zero hsp
    refine ⟨fun h0 => ?_, ?_, ?_, hincr x hmem hnotzero⟩
    · have hu0 : B.level r x = 0 := (mul_eq_zero.1 (hlev.trans h0)).resolve_left hgp.ne'
      have ev : (fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im) =ᶠ[𝓝 x]
          fun y => (2 + -2 * (φ y).re) * B.level r y := by
        have e1 : ∀ᶠ y in 𝓝 x, 0 < h y :=
          B.contMDiff_height.continuous.continuousAt.eventually_mem (Ioi_mem_nhds hp)
        have e2 : ∀ᶠ y in 𝓝 x, (φ y).re ≠ 1 :=
          ((Complex.continuous_re.comp B.contMDiff_map.continuous).continuousAt).eventually_ne hne
        have e3 : ∀ᶠ y in 𝓝 x, (φ y).re ≤ 1 / 4 ∨ 4 ≤ |SlabAngle.slope r (φ y)| := by
          rcases ho with h4 | ⟨hm1, h5⟩
          · filter_upwards [((Complex.continuous_re.comp
              B.contMDiff_map.continuous).continuousAt).eventually_mem (Iio_mem_nhds h4)] with y hy
            exact Or.inl (le_of_lt hy)
          · filter_upwards [(((SlabAngle.contDiffAt_slope hr.1.ne' hm1).continuousAt.comp
              B.contMDiff_map.continuous.continuousAt).abs).eventually_mem
              (Ioi_mem_nhds (show (4 : ℝ) < |SlabAngle.slope r (φ x)| by linarith))] with y hy
            exact Or.inr (le_of_lt hy)
        filter_upwards [e1, e2, e3] with y h1 h2 h3
        rw [← B.gauge_mul_level hr.1.ne' h1.le h2 h3, B.gauge_eq h1.le]
        ring
      rw [rateAlong, ev.mfderiv_eq]
      show 0 < rateAlong (B.field r) (fun y => (2 + -2 * (φ y).re) * B.level r y) x
      rw [rateAlong_mul _ (u := fun y => 2 + -2 * (φ y).re)
        (mdifferentiableAt_const.add (mdifferentiableAt_const.mul (B.mdifferentiableAt_re x)))
        (hus.mdifferentiable (by simp) x), hu0, zero_mul, add_zero]
      refine mul_pos ?_ (hwinc x hmem (by rw [hu0, abs_zero]; exact hw.le))
      rw [B.gauge_eq hp.le] at hgp
      linarith
    · rw [hfp, ← hlev]
      exact (mul_pos_iff_of_pos_left hgp).symm
    · rw [hfz, ← hlev, mul_eq_zero]
      exact ⟨Or.inr, fun h => h.resolve_left hgp.ne'⟩

end Canon.Sutured.BetweenData

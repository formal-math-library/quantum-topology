import Canon.Lemmas.Checks.PlaneMap.Chord
import Canon.Lemmas.Jordan.ArcIsotopy
import Canon.Lemmas.Jordan.Ladder

/-!
# Slitting the disc

A slit of the unit disc is a simple curve from a point of the unit circle into the open disc.  The
disc without the slit is the image of the disc under a map that follows the boundary at constant
speed: once around the circle, then along the slit to its end and back.  For a slit along a radius
the map is the square, applied to the upper half of the disc.

## Main results

* `Checks.PlaneMap.exists_slit_map`: the map onto the disc without a slit.
-/

open Set Metric Topology Jordan

namespace Checks.PlaneMap

/-- The real part of `turn s` is the cosine of `2 π s`. -/
theorem turn_re (s : ℝ) : (turn s).re = Real.cos (2 * Real.pi * s) := by
  rw [turn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `turn s` is the sine of `2 π s`. -/
theorem turn_im (s : ℝ) : (turn s).im = Real.sin (2 * Real.pi * s) := by
  rw [turn, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- Half a turn leads to `-1`. -/
theorem turn_half : turn (1 / 2) = -1 := by
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  apply Complex.ext
  · rw [turn_re, h]
    simp
  · rw [turn_im, h]
    simp

/-- The diameter of the disc from `-1` to `1`, with the square at constant speed on either half. -/
noncomputable def diameter (t : ℝ) : ℝ :=
  √(2 * t - 1) - √(1 - 2 * t)

/-- On the first half of the interval the diameter runs from `-1` to `0`. -/
theorem diameter_of_le {t : ℝ} (ht : t ≤ 1 / 2) : diameter t = -√(1 - 2 * t) := by
  rw [diameter, Real.sqrt_eq_zero_of_nonpos (by linarith), zero_sub]

/-- On the second half of the interval the diameter runs from `0` to `1`. -/
theorem diameter_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : diameter t = √(2 * t - 1) := by
  rw [diameter, Real.sqrt_eq_zero_of_nonpos (x := 1 - 2 * t) (by linarith), sub_zero]

/-- The diameter is a continuous path. -/
theorem continuous_diameter : Continuous diameter := by
  unfold diameter
  fun_prop

/-- The diameter is strictly increasing, so it passes each of its points once. -/
theorem strictMono_diameter : StrictMono diameter := by
  intro s t hst
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [diameter_of_le ht, diameter_of_le (hst.le.trans ht), neg_lt_neg_iff]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · rw [diameter_of_ge ht.le]
    rcases le_or_gt s (1 / 2) with hs | hs
    · rw [diameter_of_le hs]
      have h1 : 0 < √(2 * t - 1) := Real.sqrt_pos.2 (by linarith)
      linarith [Real.sqrt_nonneg (1 - 2 * s)]
    · rw [diameter_of_ge hs.le]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- The diameter begins at `-1`. -/
@[simp]
theorem diameter_zero : diameter 0 = -1 := by
  rw [diameter_of_le (by norm_num)]
  simp

/-- The diameter ends at `1`. -/
@[simp]
theorem diameter_one : diameter 1 = 1 := by
  rw [diameter_of_ge (by norm_num)]
  norm_num

/-- The diameter runs through all numbers from `-1` to `1`. -/
theorem image_diameter : diameter '' Icc 0 1 = Icc (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    have h0 := strictMono_diameter.monotone ht.1
    have h1 := strictMono_diameter.monotone ht.2
    rw [diameter_zero] at h0
    rw [diameter_one] at h1
    exact ⟨h0, h1⟩
  · have h := intermediate_value_Icc zero_le_one continuous_diameter.continuousOn
    rwa [diameter_zero, diameter_one] at h

/-- The points of the upper half of the unit circle. -/
theorem exists_turn_eq_of_im_nonneg {z : ℂ} (hz : ‖z‖ = 1) (him : 0 ≤ z.im) :
    ∃ s ∈ Icc (0 : ℝ) (1 / 2), turn s = z := by
  obtain ⟨s, hs, rfl⟩ := exists_turn_eq 0 (mem_sphere_zero_iff_norm.2 hz)
  refine ⟨s, ⟨hs.1, ?_⟩, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  rw [turn_im] at him
  have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := 2 * Real.pi * s - 2 * Real.pi)
    (by nlinarith [Real.pi_pos, hs.2]) (by nlinarith [Real.pi_pos])
  rw [Real.sin_sub_two_pi] at h
  linarith

/-- Between its ends the diameter lies in the open disc. -/
theorem abs_diameter_lt_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : |diameter t| < 1 := by
  have h0 := strictMono_diameter ht.1
  have h1 := strictMono_diameter ht.2
  rw [diameter_zero] at h0
  rw [diameter_one] at h1
  exact abs_lt.2 ⟨h0, h1⟩

/-- The open upper half of the unit disc is bounded by half of the circle and the diameter. -/
theorem inside_halfDisc :
    inside (turn '' Icc 0 (1 / 2) ∪ (fun t => (diameter t : ℂ)) '' Icc 0 1) =
      {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := by
  have hcut := isCut_chord (r := 1 / 2) (by norm_num) (by norm_num)
    (c := fun t => (diameter t : ℂ))
    (Complex.continuous_ofReal.comp continuous_diameter).continuousOn
    (fun s _ t _ h => strictMono_diameter.injective (Complex.ofReal_injective h))
    (by rw [turn_half, diameter_zero]; norm_num) (by simp) fun t ht => by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact abs_diameter_lt_one ht
  have hopen : IsOpen {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hball : {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 hz.1
  have hconv : Convex ℝ {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := by
    have h : {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} = ball 0 1 ∩ {z | 0 < z.im} := by
      ext z
      simp
    rw [h]
    exact (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_gt 0)
  refine hcut.isJordanCurve_left.inside_eq_of_frontier_subset hopen
    ⟨⟨Complex.I / 2, by simp; norm_num⟩, hconv.isPreconnected⟩ (isBounded_ball.subset hball) ?_ ?_
  · intro z hz
    have hcl : ‖z‖ ≤ 1 ∧ 0 ≤ z.im := by
      refine closure_minimal (t := {z : ℂ | ‖z‖ ≤ 1} ∩ {z | 0 ≤ z.im}) (fun z hz => ?_)
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le continuous_const Complex.continuous_im)) hz.1
      exact ⟨hz.1.le, hz.2.le⟩
    rcases hcl.1.eq_or_lt with h1 | h1
    · exact Or.inl (exists_turn_eq_of_im_nonneg h1 hcl.2)
    · have him : z.im = 0 := by
        by_contra hne
        exact hz.2 (hopen.interior_eq.symm ▸ ⟨h1, lt_of_le_of_ne hcl.2 (Ne.symm hne)⟩)
      have hre : z.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_re_le_norm z).trans h1.le)
      rw [← image_diameter] at hre
      obtain ⟨t, ht, hte⟩ := hre
      exact Or.inr ⟨t, ht, Complex.ext (by simp [hte]) (by simp [him])⟩
  · rw [disjoint_left]
    rintro z ⟨h1, h2⟩ (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · rw [norm_turn] at h1
      exact lt_irrefl _ h1
    · simp at h2

/-- The square maps the open upper half of the unit disc onto the disc without a radius. -/
theorem sq_image_halfDisc :
    (fun z : ℂ => z ^ 2) '' {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} =
      ball 0 1 \ (fun t : ℝ => (t : ℂ)) '' Icc 0 1 := by
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) h1 two_ne_zero
    · rintro ⟨t, ht, hte⟩
      have h3 := congrArg Complex.im hte
      have h4 := congrArg Complex.re hte
      simp only [Complex.ofReal_im, Complex.ofReal_re, sq, Complex.mul_im, Complex.mul_re] at h3 h4
      have h5 : z.re = 0 := by
        have h6 : z.re * z.im = 0 := by linarith
        exact (mul_eq_zero.1 h6).resolve_right h2.ne'
      rw [h5] at h4
      nlinarith [ht.1]
  · rintro ⟨hw, hw'⟩
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = w := ⟨_, Complex.cpow_nat_inv_pow w two_ne_zero⟩
    have hnorm : ‖z‖ < 1 := by
      rw [mem_ball_zero_iff, ← hz, norm_pow] at hw
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 hw
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact ⟨-z, ⟨by rwa [norm_neg], by simpa using h⟩, by simpa using hz⟩
    · refine absurd ⟨z.re ^ 2, ⟨sq_nonneg _, ?_⟩, ?_⟩ hw'
      · have h1 : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hnorm
        exact (sq_lt_one_iff_abs_lt_one _).2 h1 |>.le
      · have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h)
        simp only [Complex.ofReal_pow]
        rw [← h2, hz]
    · exact ⟨z, ⟨hnorm, h⟩, hz⟩

/-- On the first half of the interval the square of the diameter is `1 - 2 t`. -/
theorem diameter_sq_of_le {t : ℝ} (ht : t ≤ 1 / 2) : diameter t ^ 2 = 1 - 2 * t := by
  rw [diameter_of_le ht, neg_sq, Real.sq_sqrt (by linarith)]

/-- On the second half of the interval the square of the diameter is `2 t - 1`. -/
theorem diameter_sq_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : diameter t ^ 2 = 2 * t - 1 := by
  rw [diameter_of_ge ht, Real.sq_sqrt (by linarith)]

/-- Some map of the disc onto the disc without the radius at `1` follows the boundary at constant
speed. -/
theorem exists_radius_map {n : ℝ} (hn : 0 < n) :
    ∃ Q : ℂ → ℂ, ContinuousOn Q (closedBall 0 1) ∧ InjOn Q (ball 0 1) ∧
      Q '' ball 0 1 = ball 0 1 \ (fun t : ℝ => (t : ℂ)) '' Icc 0 1 ∧
      (∀ s ∈ Icc 0 n, Q (turn (s / (n + 2))) = turn (s / n)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Q (turn ((n + t) / (n + 2))) = (1 - t : ℝ)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Q (turn ((n + 1 + t) / (n + 2))) = t := by
  obtain ⟨H, hH, hinj, himg, h1, h2⟩ := exists_chord_map (a := 0) (k := n / 2) (n := n)
    (by positivity) (by linarith) (c := fun t => (diameter t : ℂ))
    (Complex.continuous_ofReal.comp continuous_diameter).continuousOn
    (fun s _ t _ h => strictMono_diameter.injective (Complex.ofReal_injective h))
    (by
      have h : 0 + n / 2 / n = 1 / 2 := by field_simp; ring
      rw [h, turn_half, diameter_zero]
      norm_num) (by simp) fun t ht => by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact abs_diameter_lt_one ht
  have hhalf : 0 + n / 2 / n = 1 / 2 := by field_simp; ring
  rw [hhalf, inside_halfDisc] at himg
  refine ⟨fun z => H z ^ 2, hH.pow 2, ?_, ?_, fun s hs => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · intro z hz w hw hzw
    have hz' : H z ∈ {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := himg ▸ mem_image_of_mem H hz
    have hw' : H w ∈ {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := himg ▸ mem_image_of_mem H hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzw with h | h
    · exact hinj (ball_subset_closedBall hz) (ball_subset_closedBall hw) h
    · have h3 := hz'.2
      rw [h, Complex.neg_im] at h3
      linarith [hw'.2]
  · rw [← sq_image_halfDisc, ← himg, image_image]
  · have h3 : s / (n + 2) = s / 2 / (n / 2 + 1) := by field_simp
    have h4 : s / n = s / 2 / n + s / 2 / n := by field_simp; ring
    simp only
    rw [h3, h1 (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩, h4, zero_add, turn_add, sq]
  · have h3 : (n + t) / (n + 2) = (n / 2 + t / 2) / (n / 2 + 1) := by field_simp
    simp only
    rw [h3, h2 (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩, ← Complex.ofReal_pow,
      diameter_sq_of_le (by linarith [ht.2])]
    congr 1
    ring
  · have h3 : (n + 1 + t) / (n + 2) = (n / 2 + (1 + t) / 2) / (n / 2 + 1) := by field_simp; ring
    simp only
    rw [h3, h2 ((1 + t) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩, ← Complex.ofReal_pow,
      diameter_sq_of_ge (by linarith [ht.1])]
    congr 1
    ring

/-- A homeomorphism of the closed disc that fixes the circle carries the radius at `1` to a given
slit at `1`. -/
theorem exists_map_radius {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (hinj : InjOn c (Icc 0 1))
    (h0 : c 0 = 1) (hball : ∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' ball 0 1 = ball 0 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, Φ z = z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Φ (1 - t : ℝ) = c t := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hα : IsArc (c '' Icc 0 1) 1 (c 1) := ⟨c, hc, hinj, rfl, h0, rfl⟩
  have hsph : ∀ z ∈ c '' Icc 0 1, ‖z‖ = 1 → z = 1 := by
    rintro _ ⟨t, ht, rfl⟩ hz
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact h0
    · exact absurd hz (mem_ball_zero_iff.1 (hball t ⟨ht0, ht.2⟩)).ne
  obtain ⟨C, hC, hCsub, hCα⟩ := hα.symm.exists_isArc_to_sphere
    (mem_ball_zero_iff.1 (hball 1 ⟨one_pos, le_rfl⟩)) (q := -1)
    (fun z hz w hw => (hsph z hz.1 (mem_sphere_zero_iff_norm.1 hz.2)).trans
      (hsph w hw.1 (mem_sphere_zero_iff_norm.1 hw.2)).symm) (by simp)
    (fun h => by
      have h1 := hsph _ h (by simp)
      norm_num [Complex.ext_iff] at h1)
  have hL' : IsArc (c '' Icc 0 1 ∪ C) 1 (-1) := hα.union hC.symm (by rw [inter_comm, hCα])
  obtain ⟨d, hd, hdinj, hdC, hd0, hd1⟩ := hC
  -- the map of the diameter
  set κ : ℝ → ℂ := fun x => if 0 ≤ x then c (1 - x) else d (1 + x) with hκ
  have hκ1 : ∀ x, 0 ≤ x → κ x = c (1 - x) := fun x hx => if_pos hx
  have hκ2 : ∀ x, x ≤ 0 → κ x = d (1 + x) := fun x hx => by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hκ1 0 le_rfl, sub_zero, add_zero, hd1]
    · exact if_neg (not_le.2 hx)
  have hm1 : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hm2 : MapsTo (fun x : ℝ => 1 + x) (Icc (-1) 0) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hκc : ContinuousOn κ (Icc (-1) 1) := by
    have hcover : Icc (-1 : ℝ) 1 = Icc (-1) 0 ∪ Icc 0 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) zero_le_one).symm
    rw [hcover]
    exact ContinuousOn.union_of_isClosed
      ((hd.comp (by fun_prop) hm2).congr fun x hx => hκ2 x hx.2)
      ((hc.comp (by fun_prop) hm1).congr fun x hx => hκ1 x hx.1) isClosed_Icc isClosed_Icc
  have hκne : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ico (-1 : ℝ) 0, κ x ≠ κ y := by
    intro x hx y hy h
    rw [hκ1 x hx.1, hκ2 y hy.2.le] at h
    have hy' : 1 + y ∈ Icc (0 : ℝ) 1 := hm2 ⟨hy.1, hy.2.le⟩
    have hmem : d (1 + y) ∈ C ∩ c '' Icc 0 1 :=
      ⟨hdC ▸ mem_image_of_mem d hy', h ▸ mem_image_of_mem c (hm1 hx)⟩
    rw [hCα, mem_singleton_iff, ← hd1] at hmem
    linarith [hdinj hy' h11 hmem, hy.2]
  have hκinj : InjOn κ (Icc (-1) 1) := by
    intro x hx y hy h
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · rw [hκ1 x hx0, hκ1 y hy0] at h
      linarith [hinj (hm1 ⟨hx0, hx.2⟩) (hm1 ⟨hy0, hy.2⟩) h]
    · exact absurd h (hκne x ⟨hx0, hx.2⟩ y ⟨hy.1, hy0⟩)
    · exact absurd h.symm (hκne y ⟨hy0, hy.2⟩ x ⟨hx.1, hx0⟩)
    · rw [hκ2 x hx0.le, hκ2 y hy0.le] at h
      linarith [hdinj (hm2 ⟨hx.1, hx0.le⟩) (hm2 ⟨hy.1, hy0.le⟩) h]
  have hκimg : κ '' Icc (-1) 1 = c '' Icc 0 1 ∪ C := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases le_total 0 x with hx0 | hx0
      · exact Or.inl ⟨1 - x, hm1 ⟨hx0, hx.2⟩, (hκ1 x hx0).symm⟩
      · exact Or.inr (hdC ▸ ⟨1 + x, hm2 ⟨hx.1, hx0⟩, (hκ2 x hx0).symm⟩)
    · rintro (⟨t, ht, rfl⟩ | hz)
      · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        rw [hκ1 _ (by linarith [ht.2]), sub_sub_cancel]
      · rw [← hdC] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        refine ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hκ2 _ (by linarith [ht.2]), add_sub_cancel]
  set L : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1 with hL
  have hLarc : IsArc L 1 (-1) := by
    have h := IsArc.of_Icc (a := -1) (b := 1) (by norm_num)
      (Complex.continuous_ofReal.continuousOn) (Complex.ofReal_injective.injOn)
    simpa using h.symm
  have hre : MapsTo Complex.re L (Icc (-1) 1) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsphere : ∀ z : ℂ, ‖z‖ < 1 → z ∈ inside (sphere (0 : ℂ) 1) := fun z hz => by
    rw [inside_sphere one_pos]
    exact mem_ball_zero_iff.2 hz
  have hLsub : L ⊆ inside (sphere 0 1) ∪ {1, -1} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with rfl | h1
    · exact Or.inr (Or.inr (by simp))
    rcases hx.2.eq_or_lt with rfl | h2
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (hsphere _ (by rw [Complex.norm_real]; exact abs_lt.2 ⟨h1, h2⟩))
  have hLsub' : c '' Icc 0 1 ∪ C ⊆ inside (sphere 0 1) ∪ {1, -1} := by
    rintro z (⟨t, ht, rfl⟩ | hz)
    · rcases ht.1.eq_or_lt with rfl | ht0
      · exact Or.inr (Or.inl h0)
      · exact Or.inl (hsphere _ (mem_ball_zero_iff.1 (hball t ⟨ht0, ht.2⟩)))
    · rcases hCsub hz with h | rfl | h
      · exact Or.inl (hsphere _ (mem_ball_zero_iff.1 h.1))
      · exact Or.inr (Or.inr rfl)
      · rw [mem_singleton_iff] at h
        rw [h]
        exact Or.inl (hsphere _ (mem_ball_zero_iff.1 (hball 1 ⟨one_pos, le_rfl⟩)))
  have hg : ContinuousOn (fun z : ℂ => κ z.re) L ∧ InjOn (fun z : ℂ => κ z.re) L ∧
      (fun z : ℂ => κ z.re) '' L = c '' Icc 0 1 ∪ C ∧ κ (1 : ℂ).re = 1 ∧ κ (-1 : ℂ).re = -1 := by
    refine ⟨hκc.comp Complex.continuous_re.continuousOn hre, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      exact congrArg _ (hκinj hx hy h)
    · rw [← hκimg, hL, image_image]
      rfl
    · simp [hκ1 1 zero_le_one, h0]
    · simp [hκ2 (-1) (by norm_num), hd0]
  obtain ⟨Φ, hΦ, hΦinj, hΦimg, hΦ0, hΦL⟩ := exists_homeomorph_cell_extending_crosscuts
    ({()} : Finset Unit) (isJordanCurve_sphere one_pos) (isJordanCurve_sphere one_pos)
    (h₀ := id) continuousOn_id (injOn_id _) (image_id _) (fun _ => L) (fun _ => c '' Icc 0 1 ∪ C)
    (fun _ => 1) (fun _ => -1) (fun _ _ => hLarc) (fun _ _ => hLsub) (by simp) (by simp) (by simp)
    (fun _ _ => hL') (fun _ _ => hLsub') (by simp) (fun _ z => κ z.re) (fun _ _ => hg)
  rw [cell_sphere one_pos] at hΦ hΦinj hΦimg
  refine ⟨Φ, hΦ, hΦinj, ?_, hΦ0, fun t ht => ?_⟩
  · have h : Φ '' sphere 0 1 = sphere 0 1 := by
      rw [hΦ0.image_eq, image_id]
    rw [← inside_image_sphere hΦ hΦinj, h, inside_sphere one_pos]
  · have ht' : (1 - t : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hΦL () (Finset.mem_singleton_self _) ⟨1 - t, ht', rfl⟩]
    simp only [Complex.ofReal_re]
    rw [hκ1 _ (by linarith [ht.2]), sub_sub_cancel]

/-- Some map of the disc onto the disc without a slit follows the boundary at constant speed: once
around the circle, then along the slit to its end and back. -/
theorem exists_slit_map {n : ℝ} (hn : 0 < n) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hinj : InjOn c (Icc 0 1)) (h0 : c 0 = 1)
    (hball : ∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (ball 0 1) ∧
      H '' ball 0 1 = ball 0 1 \ c '' Icc 0 1 ∧
      (∀ s ∈ Icc 0 n, H (turn (s / (n + 2))) = turn (s / n)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (turn ((n + t) / (n + 2))) = c t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, H (turn ((n + 1 + t) / (n + 2))) = c (1 - t) := by
  obtain ⟨Q, hQ, hQinj, hQimg, hQ1, hQ2, hQ3⟩ := exists_radius_map hn
  obtain ⟨Φ, hΦ, hΦinj, hΦimg, hΦ0, hΦc⟩ := exists_map_radius hc hinj h0 hball
  have hQball : MapsTo Q (ball 0 1) (ball 0 1) := fun z hz =>
    (hQimg ▸ mem_image_of_mem Q hz : Q z ∈ ball (0 : ℂ) 1 \ _).1
  have hQcl : MapsTo Q (closedBall 0 1) (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hQ ⊢
    exact hQball.closure_of_continuousOn hQ
  have hΦr : ∀ t ∈ Icc (0 : ℝ) 1, Φ t = c (1 - t) := fun t ht => by
    rw [← hΦc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
  refine ⟨Φ ∘ Q, hΦ.comp hQ hQcl, hΦinj.comp hQinj (hQball.mono_right ball_subset_closedBall), ?_,
    fun s hs => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [image_comp, hQimg]
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨hΦimg ▸ mem_image_of_mem Φ hz, ?_⟩
      rintro ⟨t, ht, hte⟩
      refine hz' ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [← hΦc t ht] at hte
      refine hΦinj ?_ (ball_subset_closedBall hz) hte
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rintro ⟨hw, hw'⟩
      rw [← hΦimg] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rintro ⟨t, ht, rfl⟩
      exact hw' ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (hΦr t ht).symm⟩
  · rw [Function.comp_apply, hQ1 s hs, hΦ0 _ (turn_mem_sphere _)]
  · rw [Function.comp_apply, hQ2 t ht, hΦc t ht]
  · rw [Function.comp_apply, hQ3 t ht, hΦr t ht]

end Checks.PlaneMap

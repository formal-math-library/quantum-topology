/-
The crossing function of the two sheets of the Y-clasper of the 3-torus on the parallel of the
solid torus around the leaf at slot `0`.
-/
import Canon.Lemmas.Clasper.TorusY.LoopsPlanar

/-!
# The crossing function on the parallel around the leaf at slot `0`

The leaf at slot `0` of the Y-clasper of the torus is an annulus unrolled along a planar strip
in the direction of the period `28πi`, lowered by `3` away from its band.  The parallel
`s ↦ leafP (stdTube (s, 1))` of the solid torus around it stays away from the second sheet of
`Clasper.TorusY.sheetA`, `Clasper.TorusY.sheetB` (where its strip crosses the strip of the leaf
at slot `2` it runs below the sheet, `Clasper.TorusY.dip_eq_one_of_leafS_eq_leafP`), and crosses
the first sheet twice, in the same direction: once through the cone over the component of the
node at slot `0`, with which the component around the leaf is clasped, and once through the
wall, which the unrolled part of the parallel meets as the straight planar loop does, in the
opposite direction (`Clasper.TorusY.IsSheetData.exists_lift_wallT`).  The two arcs from `-40°`
to `40°` and from `40°` to `320°` give the value `x⁻¹` each, and the crossing function is
trivial on the parallel as soon as `x² = 1`.
-/

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace Clasper.TorusY

/-! ### The parallel -/

/-- The height of the point of angle `s` of the parallel of the standard solid torus. -/
theorem stdTube_one_fst (s : ℝ) : (stdTube (s, 1)).1 = -(Real.sin (3 * s) / 4) := by
  simp [stdTube]

/-- The planar component of the point of angle `s` of the parallel of the standard solid torus:
the point of argument `s` of the circle of radius `41/20` about the point `1`. -/
theorem stdTube_one_snd (s : ℝ) :
    (stdTube (s, 1)).2 = 1 + ((41 / 20 : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := by
  simp only [stdTube, Complex.one_re]
  norm_num

/-- The real part of the planar component of a point of the parallel. -/
theorem stdTube_one_snd_re (s : ℝ) : (stdTube (s, 1)).2.re = 1 + 41 / 20 * Real.cos s := by
  rw [stdTube_one_snd, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the planar component of a point of the parallel. -/
theorem stdTube_one_snd_im (s : ℝ) : (stdTube (s, 1)).2.im = 41 / 20 * Real.sin s := by
  rw [stdTube_one_snd, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, zero_add]

/-- The square of the distance of a point of the parallel from the axis. -/
theorem norm_sq_stdTube_one_snd (s : ℝ) :
    ‖(stdTube (s, 1)).2‖ ^ 2 = 2081 / 400 + 41 / 10 * Real.cos s := by
  rw [Complex.sq_norm, Complex.normSq_apply, stdTube_one_snd_re, stdTube_one_snd_im]
  linear_combination (1681 / 400 : ℝ) * Real.sin_sq_add_cos_sq s

/-- The distance of a point of the parallel from the axis is at least `21/20`. -/
theorem le_norm_stdTube_one_snd (s : ℝ) : 21 / 20 ≤ ‖(stdTube (s, 1)).2‖ := by
  have hn := norm_sq_stdTube_one_snd s
  have hc := Real.neg_one_le_cos s
  have hn0 := norm_nonneg (stdTube (s, 1)).2
  nlinarith

/-- The points of the parallel of the standard solid torus lie in the domain of a leaf. -/
theorem stdTube_one_mem_leafDomain (s : ℝ) : stdTube (s, 1) ∈ leafDomain := by
  have hn := norm_sq_stdTube_one_snd s
  have hc' := Real.cos_le_one s
  have hn0 := norm_nonneg (stdTube (s, 1)).2
  have hh : |(stdTube (s, 1)).1| < 1 := (abs_stdTube_one_fst_le s).trans_lt (by norm_num)
  refine ⟨?_, by linarith [le_norm_stdTube_one_snd s]⟩
  rcases lt_or_ge ‖(stdTube (s, 1)).2‖ 3 with h3 | h3
  · exact Or.inl ⟨hh, h3⟩
  · refine Or.inr ⟨hh, ?_, ?_, ?_⟩
    · rw [stdTube_one_snd_re]
      nlinarith
    · rw [stdTube_one_snd_re]
      linarith
    · rw [stdTube_one_snd_im, abs_lt]
      constructor <;> linarith [Real.neg_one_le_sin s, Real.sin_le_one s]

/-- The points of height `0` over the closed collar `8/5 ≤ |ζ - 1| ≤ 12/5` of the circle
`|ζ - 1| = 2` lie in the domain of a leaf. -/
theorem zero_mk_mem_leafDomain {ζ : ℂ} (h1 : 8 / 5 ≤ ‖ζ - 1‖) (h2 : ‖ζ - 1‖ ≤ 12 / 5) :
    ((0 : ℝ), ζ) ∈ leafDomain := by
  have hn1 : ‖ζ - 1‖ ≤ ‖ζ‖ + 1 := by
    have h3 := norm_sub_le ζ 1
    rwa [norm_one] at h3
  have hsq : ‖ζ - 1‖ ^ 2 = ζ.re ^ 2 - 2 * ζ.re + 1 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  have hsq' : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h144 : ‖ζ - 1‖ ^ 2 ≤ 144 / 25 := by nlinarith [norm_nonneg (ζ - 1)]
  have hh : |((0 : ℝ), ζ).1| < 1 := by simp
  refine ⟨?_, by show 2 / 5 < ‖ζ‖; linarith⟩
  rcases lt_or_ge ‖ζ‖ 3 with h3 | h3
  · exact Or.inl ⟨hh, h3⟩
  · have h9 : 9 ≤ ‖ζ‖ ^ 2 := by nlinarith
    have hre : 53 / 25 ≤ ζ.re := by linarith
    refine Or.inr ⟨hh, by show 0 < ζ.re; linarith, ?_, ?_⟩
    · show ζ.re < 7 / 2
      nlinarith [sq_nonneg ζ.im]
    · show |ζ.im| < 11 / 5
      rw [abs_lt]
      constructor <;> nlinarith

/-- Where `cos s ≥ 3/4` the point of the parallel lies in the sector `Re ζ ≥ (11/20) |ζ|`. -/
theorem rigid_stdTube_one {s : ℝ} (hs : 3 / 4 ≤ Real.cos s) :
    11 / 20 * ‖(stdTube (s, 1)).2‖ ≤ (stdTube (s, 1)).2.re := by
  refine rigid_of_le_re_of_abs_im_le ?_ ?_
  · rw [stdTube_one_snd_re]
    linarith
  · rw [stdTube_one_snd_im, abs_le]
    constructor <;> linarith [Real.neg_one_le_sin s, Real.sin_le_one s]

/-- Where `cos s ≥ 3/4` the leaf at slot `0` is not unrolled along the parallel: the point is
`(-sin (3 s) / 4, 21/5 - (41/20) e^{is})`. -/
theorem leafP_stdTube_one_of_le_cos {s : ℝ} (hs : 3 / 4 ≤ Real.cos s) :
    leafP (stdTube (s, 1)) = (-(Real.sin (3 * s) / 4),
      21 / 5 - ((41 / 20 : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
  have hr := rigid_stdTube_one hs
  rw [leafP, dip_of_rigid hr, unroll_of_rigid hr, stdTube_one_fst, stdTube_one_snd]
  refine Prod.ext (by simp) ?_
  show (26 / 5 : ℂ) - (1 + ((41 / 20 : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) = _
  ring

/-- The parallel around the leaf at slot `0` is a continuous curve in the model space at the
angles at which the parallel of the standard solid torus lies in the slit plane. -/
theorem continuousAt_leafP_stdTube_one {s : ℝ} (hs : (stdTube (s, 1)).2 ∈ Complex.slitPlane) :
    ContinuousAt (fun t : ℝ => leafP (stdTube (t, 1))) s := by
  have h1 : Continuous fun t : ℝ => stdTube (t, 1) :=
    contDiff_stdTube.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  exact ContinuousAt.comp (f := fun t : ℝ => stdTube (t, 1)) (contDiffAt_leafP hs).continuousAt
    h1.continuousAt

/-- Where `cos s ≥ 3/4` the parallel of the standard solid torus lies in the slit plane. -/
theorem stdTube_one_snd_mem_slitPlane {s : ℝ} (hs : 3 / 4 ≤ Real.cos s) :
    (stdTube (s, 1)).2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, stdTube_one_snd_re]
  exact Or.inl (by linarith)

/-! ### The level of the parallel with respect to the core at slot `0` -/

/-- The planar component of a point of the parallel around the leaf at slot `0`, measured from
the point `1`, where the leaf is not unrolled. -/
theorem leafP_stdTube_one_snd_sub_one {s : ℝ}
    (hr : 11 / 20 * ‖(stdTube (s, 1)).2‖ ≤ (stdTube (s, 1)).2.re) :
    (leafP (stdTube (s, 1))).2 - 1 =
      ⟨16 / 5 - 41 / 20 * Real.cos s, -(41 / 20 * Real.sin s)⟩ := by
  have e : (leafP (stdTube (s, 1))).2 - 1 = 21 / 5 - (stdTube (s, 1)).2 := by
    show (26 / 5 : ℂ) - unroll (stdTube (s, 1)).2 - 1 = _
    rw [unroll_of_rigid hr]
    ring
  rw [e]
  refine Complex.ext ?_ ?_
  · rw [Complex.sub_re, stdTube_one_snd_re]
    norm_num
    ring
  · rw [Complex.sub_im, stdTube_one_snd_im]
    norm_num

/-- The square of the distance from the point `1` of the planar component of a point of the
parallel around the leaf at slot `0`, where the leaf is not unrolled. -/
theorem norm_sq_leafP_stdTube_one_snd_sub_one {s : ℝ}
    (hr : 11 / 20 * ‖(stdTube (s, 1)).2‖ ≤ (stdTube (s, 1)).2.re) :
    ‖(leafP (stdTube (s, 1))).2 - 1‖ ^ 2 = 5777 / 400 - 328 / 25 * Real.cos s := by
  rw [leafP_stdTube_one_snd_sub_one hr, Complex.sq_norm, Complex.normSq_apply]
  linear_combination (1681 / 400 : ℝ) * Real.sin_sq_add_cos_sq s

/-- The imaginary part of the level of a point of the parallel around the leaf at slot `0` with
respect to the core of the standard solid torus, where `cos s ≥ 3/4`: minus the sine of `s`
times a function of `s` which is positive. -/
theorem coreLevel_leafP_stdTube_one_im {s : ℝ} (hs : 3 / 4 ≤ Real.cos s) :
    (coreLevel (leafP (stdTube (s, 1)))).im = -Real.sin s * ((4 * Real.cos s ^ 2 - 1) / 4 +
      41 / 640 * (3 * (16 / 5 - 41 / 20 * Real.cos s) ^ 2 - 1681 / 400 * Real.sin s ^ 2)) := by
  have hr := rigid_stdTube_one hs
  have h1 : (leafP (stdTube (s, 1))).1 = -(Real.sin (3 * s) / 4) := by
    rw [leafP_stdTube_one_of_le_cos hs]
  show (leafP (stdTube (s, 1))).1 + (((leafP (stdTube (s, 1))).2 - 1) ^ 3).im / 32 = _
  rw [h1, leafP_stdTube_one_snd_sub_one hr, im_pow_three, Real.sin_three_mul]
  linear_combination Real.sin s * Real.sin_sq_add_cos_sq s

/-- The positive factor of the imaginary part of the level is at least `81/128` where
`cos s ≥ 3/4`. -/
theorem le_coreLevel_factor {c σ : ℝ} (h : σ ^ 2 + c ^ 2 = 1) (hc : 3 / 4 ≤ c) :
    81 / 128 ≤ (4 * c ^ 2 - 1) / 4 +
      41 / 640 * (3 * (16 / 5 - 41 / 20 * c) ^ 2 - 1681 / 400 * σ ^ 2) := by
  nlinarith [sq_nonneg (c - 3 / 4)]

/-- Where `cos s > 4/5` the parallel around the leaf at slot `0` runs over the disc
`|z - 1| < 2`: the real part of its level is negative. -/
theorem coreLevel_leafP_stdTube_one_re_neg {s : ℝ} (hs : 4 / 5 < Real.cos s) :
    (coreLevel (leafP (stdTube (s, 1)))).re < 0 := by
  have hsq := norm_sq_leafP_stdTube_one_snd_sub_one (rigid_stdTube_one (s := s) (by linarith))
  have h0 := norm_nonneg ((leafP (stdTube (s, 1))).2 - 1)
  show ‖(leafP (stdTube (s, 1))).2 - 1‖ - 2 < 0
  nlinarith

/-- Where `3/4 ≤ cos s ≤ 4/5` and `sin s > 0` the level of the parallel around the leaf at slot
`0`, sheared upwards, has negative imaginary part: the parallel is below the cone. -/
theorem coreLevel_leafP_stdTube_one_im_add_re_neg {s : ℝ} (hs : 3 / 4 ≤ Real.cos s)
    (hs' : Real.cos s ≤ 4 / 5) (hσ : 0 < Real.sin s) :
    (coreLevel (leafP (stdTube (s, 1)))).im + (coreLevel (leafP (stdTube (s, 1)))).re < 0 := by
  have hsq := norm_sq_leafP_stdTube_one_snd_sub_one (rigid_stdTube_one hs)
  have h0 := norm_nonneg ((leafP (stdTube (s, 1))).2 - 1)
  have h1 := Real.sin_sq_add_cos_sq s
  have hK := le_coreLevel_factor h1 hs
  have hσ' : 3 / 5 ≤ Real.sin s := by nlinarith
  have hN : ‖(leafP (stdTube (s, 1))).2 - 1‖ ≤ 2146 / 1000 := by nlinarith
  have hm := mul_le_mul hσ' hK (by norm_num) hσ.le
  have hre : (coreLevel (leafP (stdTube (s, 1)))).re = ‖(leafP (stdTube (s, 1))).2 - 1‖ - 2 :=
    rfl
  rw [coreLevel_leafP_stdTube_one_im hs, hre]
  linarith

/-- Where `3/4 ≤ cos s ≤ 4/5` and `sin s < 0` the level of the parallel around the leaf at slot
`0`, sheared upwards, has positive imaginary part: the parallel is above the cone. -/
theorem coreLevel_leafP_stdTube_one_im_add_re_pos {s : ℝ} (hs : 3 / 4 ≤ Real.cos s)
    (hs' : Real.cos s ≤ 4 / 5) (hσ : Real.sin s < 0) :
    0 < (coreLevel (leafP (stdTube (s, 1)))).im + (coreLevel (leafP (stdTube (s, 1)))).re := by
  have hsq := norm_sq_leafP_stdTube_one_snd_sub_one (rigid_stdTube_one hs)
  have h0 := norm_nonneg ((leafP (stdTube (s, 1))).2 - 1)
  have h1 := Real.sin_sq_add_cos_sq s
  have hK := le_coreLevel_factor h1 hs
  have hσ' : 3 / 5 ≤ -Real.sin s := by nlinarith
  have hN : 198 / 100 ≤ ‖(leafP (stdTube (s, 1))).2 - 1‖ := by nlinarith
  have hm := mul_le_mul hσ' hK (by norm_num) (by linarith)
  have hre : (coreLevel (leafP (stdTube (s, 1)))).re = ‖(leafP (stdTube (s, 1))).2 - 1‖ - 2 :=
    rfl
  rw [coreLevel_leafP_stdTube_one_im hs, hre]
  linarith

/-! ### Forty degrees -/


/-- The cosine is at least `3/4` up to `40°`. -/
theorem three_quarters_le_cos_of_abs_le {s : ℝ} (h : |s| ≤ 40 * Real.pi / 180) :
    3 / 4 ≤ Real.cos s := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h2 : s ^ 2 ≤ (40 * Real.pi / 180) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg s) h 2
  nlinarith

/-- The cosine of `40°` is at most `39/50`. -/
theorem cos_forty_le : Real.cos (40 * Real.pi / 180) ≤ 39 / 50 := by
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have ht1 : (0.6977 : ℝ) < 40 * Real.pi / 180 := by linarith
  have ht2 : 40 * Real.pi / 180 < (0.7 : ℝ) := by linarith
  have hx1 : |40 * Real.pi / 180| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    linarith
  have h := (abs_le.1 (Real.cos_bound hx1)).2
  rw [abs_of_pos (by positivity)] at h
  have h2 : (0.48 : ℝ) < (40 * Real.pi / 180) ^ 2 := by nlinarith
  have h3 : (40 * Real.pi / 180) ^ 2 < (0.49 : ℝ) := by nlinarith
  have h4 : (40 * Real.pi / 180) ^ 4 < (0.2401 : ℝ) := by
    have e : (40 * Real.pi / 180) ^ 4 = ((40 * Real.pi / 180) ^ 2) ^ 2 := by ring
    rw [e]
    nlinarith
  linarith

/-- The cosine is at most `39/50` between `40°` and `320°`. -/
theorem cos_le_of_mem_Icc {s : ℝ}
    (hs : s ∈ Set.Icc (40 * Real.pi / 180) (320 * Real.pi / 180)) : Real.cos s ≤ 39 / 50 := by
  refine le_trans ?_ cos_forty_le
  have hpi := Real.pi_pos
  rcases le_total s Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h hs.1
  · rw [← Real.cos_two_pi_sub s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith [hs.2])

/-! ### Away from the cone and the wall -/

/-- Away from the band (`cos s ≤ 39/50`) the planar component of a point of the parallel around
the leaf at slot `0` is at distance more than `2` from the point `1`. -/
theorem two_lt_norm_leafP_stdTube_one_snd_sub_one {s : ℝ} (hs : Real.cos s ≤ 39 / 50) :
    2 < ‖(leafP (stdTube (s, 1))).2 - 1‖ := by
  rcases le_or_gt (11 / 20 * ‖(stdTube (s, 1)).2‖) (stdTube (s, 1)).2.re with hr | hr
  · have hsq := norm_sq_leafP_stdTube_one_snd_sub_one hr
    by_contra hle
    rw [not_lt] at hle
    nlinarith [norm_nonneg ((leafP (stdTube (s, 1))).2 - 1)]
  · have hsnd : (leafP (stdTube (s, 1))).2 - 1 = 21 / 5 - unroll (stdTube (s, 1)).2 := by
      show (26 / 5 : ℂ) - unroll (stdTube (s, 1)).2 - 1 = _
      ring
    have hre : (stdTube (s, 1)).2.re < 17 / 10 := by
      by_contra hge
      rw [not_lt] at hge
      refine absurd (rigid_of_le_re_of_abs_im_le hge ?_) (not_le.2 hr)
      rw [stdTube_one_snd_im, abs_le]
      constructor <;> linarith [Real.neg_one_le_sin s, Real.sin_le_one s]
    have hn3 : ‖(stdTube (s, 1)).2‖ < 3 := by
      have hn := norm_sq_stdTube_one_snd s
      rw [stdTube_one_snd_re] at hre
      nlinarith [norm_nonneg (stdTube (s, 1)).2]
    have h0 : (stdTube (s, 1)).2 ≠ 0 :=
      norm_pos_iff.1 (by linarith [le_norm_stdTube_one_snd s])
    rw [hsnd]
    rcases le_or_gt (unroll (stdTube (s, 1)).2).re (17 / 10) with hX | hX
    · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, lt_abs]
      left
      norm_num
      linarith
    · have him := le_abs_unroll_im_of_not_rigid h0 hn3 hr hX
      refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im]
      norm_num
      linarith

/-- The planar coordinate of a point at distance at most `41/20` from the point `21/5`, rotated
by a unit complex number of real part `-1/2`, does not lie over the part `3/10 ≤ X ≤ 17/5` of
the strip of the leaf at slot `2`, modulo the lattice. -/
theorem sub_mul_re_add_notMem_of_norm_sub_le {u z : ℂ} (hu : ‖u‖ = 1) (hre : u.re = -1 / 2)
    (hz : ‖z - 21 / 5‖ ≤ 41 / 20) (b : ℤ) :
    26 / 5 - (u * z).re + 14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5) := by
  have h1 : u * z = u * ((21 / 5 : ℝ) : ℂ) + u * (z - 21 / 5) := by
    push_cast
    ring
  have h2 := Complex.abs_re_le_norm (u * (z - 21 / 5))
  rw [norm_mul, hu, one_mul, abs_le] at h2
  rw [h1, Complex.add_re, Complex.re_mul_ofReal, hre]
  rintro ⟨hlo, hhi⟩
  rcases period_re_mul_int_cases b with rfl | hb | hb
  · rw [Int.cast_zero, mul_zero] at hhi
    linarith
  · linarith
  · linarith

/-! ### The model curve of the unrolled arc -/

/-- The period `28πi` of the lattice. -/
theorem period_zero_one_zero :
    period 0 1 0 = (0, ((28 * Real.pi : ℝ) : ℂ) * Complex.I) := by
  refine Prod.ext ?_ ?_
  · simp [period]
  · simp [period]

/-- The part of the parallel around the leaf at slot `0` from `40°` to `320°`, in the model
space: a continuous curve over the parallel which ends one period `28πi` below the point of the
parallel. -/
theorem exists_continuousOn_leafP_arc :
    ∃ m : ℝ → ℝ × ℂ, ContinuousOn m (Set.Icc (40 * Real.pi / 180) (320 * Real.pi / 180)) ∧
      (∀ s, toTorus (m s) = toTorus (leafP (stdTube (s, 1)))) ∧
      m (40 * Real.pi / 180) = leafP (stdTube (40 * Real.pi / 180, 1)) ∧
      m (320 * Real.pi / 180) = leafP (stdTube (320 * Real.pi / 180, 1)) - period 0 1 0 := by
  have hpi := Real.pi_pos
  refine ⟨fun s => if s ≤ Real.pi then leafP (stdTube (s, 1))
    else leafP (stdTube (s, 1)) - period 0 1 0, fun s hs => ?_, fun s => ?_, ?_, ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy s Real.pi with hlt | rfl | hgt
    · have hev : (fun t : ℝ => leafP (stdTube (t, 1))) =ᶠ[nhds s] fun t =>
          if t ≤ Real.pi then leafP (stdTube (t, 1))
          else leafP (stdTube (t, 1)) - period 0 1 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
        exact (if_pos (le_of_lt ht)).symm
      refine ContinuousAt.congr (continuousAt_leafP_stdTube_one ?_) hev
      rw [Complex.mem_slitPlane_iff, stdTube_one_snd_im]
      have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) hlt
      exact Or.inr (by positivity)
    · have hopen : IsOpen ({t : ℝ | 1 + 41 / 20 * Real.cos t < 0} ∩ Set.Ioo 0 (2 * Real.pi)) :=
        (isOpen_lt (by fun_prop) continuous_const).inter isOpen_Ioo
      have hmem : Real.pi ∈ {t : ℝ | 1 + 41 / 20 * Real.cos t < 0} ∩ Set.Ioo 0 (2 * Real.pi) := by
        refine ⟨?_, hpi, by linarith⟩
        show 1 + 41 / 20 * Real.cos Real.pi < 0
        rw [Real.cos_pi]
        norm_num
      have hev : (fun t : ℝ => leafPLeft (stdTube (t, 1))) =ᶠ[nhds Real.pi] fun t =>
          if t ≤ Real.pi then leafP (stdTube (t, 1))
          else leafP (stdTube (t, 1)) - period 0 1 0 := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        have hre : (stdTube (t, 1)).2.re < 0 := by
          rw [stdTube_one_snd_re]
          exact ht.1
        have hL := leafP_eq_leafPLeft hre
        rw [stdTube_one_snd_im] at hL
        by_cases htπ : t ≤ Real.pi
        · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.2.1.le htπ
          rw [if_neg (not_lt.2 (by positivity))] at hL
          rw [if_pos htπ, hL]
          exact (add_zero _).symm
        · have hsin : Real.sin t < 0 := by
            rw [← Real.sin_sub_two_pi]
            exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2.2])
              (by linarith [not_le.1 htπ])
          rw [if_pos (by nlinarith)] at hL
          rw [if_neg htπ, hL, period_zero_one_zero, add_sub_cancel_right]
      refine ContinuousAt.congr ?_ hev
      have h1 : Continuous fun t : ℝ => stdTube (t, 1) :=
        contDiff_stdTube.continuous.comp (Continuous.prodMk continuous_id continuous_const)
      refine ContinuousAt.comp (f := fun t : ℝ => stdTube (t, 1))
        (contDiffAt_leafPLeft ?_).continuousAt h1.continuousAt
      rw [stdTube_one_snd_re, Real.cos_pi]
      norm_num
    · have hev : (fun t : ℝ => leafP (stdTube (t, 1)) - period 0 1 0) =ᶠ[nhds s] fun t =>
          if t ≤ Real.pi then leafP (stdTube (t, 1))
          else leafP (stdTube (t, 1)) - period 0 1 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        exact (if_neg (not_le.2 ht)).symm
      refine ContinuousAt.congr ((continuousAt_leafP_stdTube_one ?_).sub continuousAt_const) hev
      rw [Complex.mem_slitPlane_iff, stdTube_one_snd_im]
      have hsin : Real.sin s < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith)
      exact Or.inr (by nlinarith)
  · show toTorus (if s ≤ Real.pi then leafP (stdTube (s, 1))
      else leafP (stdTube (s, 1)) - period 0 1 0) = _
    split_ifs
    · rfl
    · exact toTorus_eq_toTorus_iff.2 ⟨0, 1, 0, (sub_add_cancel _ _).symm⟩
  · exact if_pos (by linarith)
  · exact if_neg (not_le.2 (by linarith))

/-- A continuous real lift of a constant function to the circle on an interval takes the same
value at the two ends. -/
theorem eq_of_continuousOn_of_circleExp_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (h : ∀ s ∈ Set.Icc a b, Circle.exp (f s) = Circle.exp (f a)) : f b = f a := by
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq (ContinuousMap.const _ (f a))
    ⟨fun t : unitInterval => f (a + t * (b - a)),
      hf.comp_continuous (by fun_prop) (add_mul_sub_mem_Icc hab)⟩
    fun t => h _ (add_mul_sub_mem_Icc hab t)
  have h0 : f a = f a + m * (2 * Real.pi) := by
    have h := hm 0
    change f (a + ((0 : unitInterval) : ℝ) * (b - a)) = f a + m * (2 * Real.pi) at h
    rwa [Set.Icc.coe_zero, zero_mul, add_zero] at h
  have h1 : f b = f a + m * (2 * Real.pi) := by
    have h := hm 1
    change f (a + ((1 : unitInterval) : ℝ) * (b - a)) = f a + m * (2 * Real.pi) at h
    rwa [Set.Icc.coe_one, one_mul, add_sub_cancel] at h
  linarith

/-! ### The crossing function on the two arcs -/

section Crossing

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle} {A B : C(LinkCompl, Circle)}
  {H : Type*} [Group H] {x y : H} {Ψ : ∀ p q : LinkCompl, Path p q → H}

/-- The second sheet function avoids `1` along the parallel around the leaf at slot `0`. -/
theorem sheetB_leafP_ne_one (hd : IsSheetData wallT liftT conePT coneVT) (s : ℝ) :
    sheetB liftT coneVT (toTorus (leafP (stdTube (s, 1)))) ≠ 1 := by
  have hX := unroll_re_le (stdTube (s, 1)).2
  have hY := half_norm_le_unroll_re (stdTube (s, 1)).2
  have hn1 := le_norm_stdTube_one_snd s
  have hn2 := norm_stdTube_one_snd_le s
  have hh := abs_le.1 (abs_stdTube_one_fst_le s)
  have hd0 := dip_nonneg (stdTube (s, 1)).2
  have hfst : (leafP (stdTube (s, 1))).1 = (stdTube (s, 1)).1 - 3 * dip (stdTube (s, 1)).2 := rfl
  have hcv : coneVT (toTorus (leafP (stdTube (s, 1)))) = 1 := by
    refine hd.coneVT_eq_one_of_forall _ fun a b n => Or.inr ?_
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    have hre : ((leafP (stdTube (s, 1))).2 + (period a b n).2 - slotDir 1).re =
        26 / 5 - (unroll (stdTube (s, 1)).2).re + 14 * Real.pi * Real.sqrt 3 * n + 1 / 2 := by
      rw [Complex.sub_re, Complex.add_re, period_snd_re, slotDir_one]
      simp only [leafP, Complex.sub_re]
      norm_num
    rw [hre, lt_abs]
    rcases period_re_mul_int_cases n with rfl | hb | hb
    · left
      rw [Int.cast_zero, mul_zero]
      linarith
    · left
      linarith
    · right
      linarith
  intro hB
  rw [sheetB, hcv, mul_one, toTorus_apply_zero, neg_eq_iff_eq_neg] at hB
  by_cases hq : ∀ (h : ℝ) (ζ : ℂ), 8 / 5 ≤ ‖ζ - 1‖ → ‖ζ - 1‖ ≤ 12 / 5 →
      toTorus (leafS (h, ζ)) ≠ toTorus (leafP (stdTube (s, 1)))
  · have hl : liftT (toTorus (leafP (stdTube (s, 1)))) =
        Circle.exp (2 * Real.pi * (8 - 8) / 16) := by
      rw [hd.liftT_eq_one _ hq, sub_self, mul_zero, zero_div, Circle.exp_zero]
    rw [hl] at hB
    obtain ⟨m, hm⟩ := exists_eq_add_of_wedgeCollapse_eq_neg_one hB
    rw [hfst] at hm
    have hm1 : (m : ℝ) < 0 := by linarith
    have hm2 : (-1 : ℝ) < m := by linarith [dip_le_one (stdTube (s, 1)).2]
    have hm1' : m < 0 := by exact_mod_cast hm1
    have hm2' : -1 < m := by exact_mod_cast hm2
    omega
  · push Not at hq
    obtain ⟨h', ζ', h1, h2, he⟩ := hq
    have hζ' : ζ' ≠ 1 := fun h => by
      rw [h, sub_self, norm_zero] at h1
      norm_num at h1
    obtain ⟨a, b, n, hab⟩ := toTorus_eq_toTorus_iff.1 he.symm
    have hsnd : (leafS ((0 : ℝ), ζ')).2 = (leafP (stdTube (s, 1))).2 + (period a b n).2 :=
      congrArg Prod.snd hab
    have hdip : dip (stdTube (s, 1)).2 = 1 :=
      dip_eq_one_of_leafS_eq_leafP (stdTube_one_mem_leafDomain s) (zero_mk_mem_leafDomain h1 h2)
        hsnd
    rw [← he, hd.liftT_leafS h' ζ' (by linarith) (by linarith), liftFn] at hB
    obtain ⟨m, hm⟩ := exists_eq_add_of_wedgeCollapse_eq_neg_one hB
    obtain ⟨hσ1, hσ2⟩ := sheetHeight_mem hζ'
    rw [hfst, hdip] at hm
    have hm1 : (m : ℝ) < 0 := by linarith
    have hm2 : (-1 : ℝ) < m := by linarith
    have hm1' : m < 0 := by exact_mod_cast hm1
    have hm2' : -1 < m := by exact_mod_cast hm2
    omega

/-- The cone function at slot `0` is `1` on the part `cos s ≤ 39/50` of the parallel around the
leaf at slot `0`. -/
theorem conePT_leafP_of_cos_le (hd : IsSheetData wallT liftT conePT coneVT) {s : ℝ}
    (hs : Real.cos s ≤ 39 / 50) : conePT (toTorus (leafP (stdTube (s, 1)))) = 1 := by
  refine hd.conePT_eq_one_of_forall _ fun a b n => Or.inr ?_
  have hX := unroll_re_le (stdTube (s, 1)).2
  have hY := half_norm_le_unroll_re (stdTube (s, 1)).2
  have hn1 := le_norm_stdTube_one_snd s
  have hn2 := norm_stdTube_one_snd_le s
  have hre : ((leafP (stdTube (s, 1))).2 + (period a b n).2 - 1).re =
      21 / 5 - (unroll (stdTube (s, 1)).2).re + 14 * Real.pi * Real.sqrt 3 * n := by
    rw [Complex.sub_re, Complex.add_re, period_snd_re]
    simp only [leafP, Complex.sub_re, Complex.one_re]
    norm_num
    ring
  have him : ((leafP (stdTube (s, 1))).2 + (period a b n).2 - 1).im =
      -(unroll (stdTube (s, 1)).2).im + (28 * Real.pi * b - 14 * Real.pi * n) := by
    rw [Complex.sub_im, Complex.add_im, period_snd_im]
    simp only [leafP, Complex.sub_im, Complex.one_im]
    norm_num
  rcases period_re_mul_int_cases n with rfl | hn | hn
  · rcases eq_or_ne b 0 with rfl | hb
    · have h0 : (period a 0 0).2 = 0 := by simp [period]
      rw [h0, add_zero]
      exact two_lt_norm_leafP_stdTube_one_snd_sub_one hs
    · refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
      have hu := abs_le.1 (abs_unroll_im_le_pi (ζ := (stdTube (s, 1)).2) (by linarith))
      have hpi := Real.pi_gt_three
      rw [him, Int.cast_zero, mul_zero, sub_zero, lt_abs]
      rcases lt_or_gt_of_ne hb with hb' | hb'
      · right
        have hb1 : (b : ℝ) ≤ -1 := by exact_mod_cast (by lia : b ≤ -1)
        nlinarith
      · left
        have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by lia : 1 ≤ b)
        nlinarith
  · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    rw [hre, lt_abs]
    left
    linarith
  · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    rw [hre, lt_abs]
    right
    linarith

/-- The wall function is `-1` on the part `cos s ≥ 3/4` of the parallel around the leaf at slot
`0`. -/
theorem wallT_leafP_of_le_cos (hd : IsSheetData wallT liftT conePT coneVT) {s : ℝ}
    (hs : 3 / 4 ≤ Real.cos s) : wallT (toTorus (leafP (stdTube (s, 1)))) = -1 := by
  rw [leafP_stdTube_one_of_le_cos hs]
  refine hd.wallT_eq_neg_one_of_re _ fun b =>
    sub_mul_re_add_notMem_of_norm_sub_le (by rw [RCLike.norm_conj, norm_slotDir_eq_one])
      (by rw [Complex.conj_re, slotDir_two]) (le_of_eq ?_) b
  rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

/-- The cone function at slot `0` is the cone function of the model space on the part
`cos s ≥ 3/4` of the parallel around the leaf at slot `0`. -/
theorem conePT_leafP_of_le_cos (hd : IsSheetData wallT liftT conePT coneVT) {s : ℝ}
    (hs : 3 / 4 ≤ Real.cos s) :
    conePT (toTorus (leafP (stdTube (s, 1)))) = coneP (leafP (stdTube (s, 1))) := by
  have hr := rigid_stdTube_one hs
  refine hd.conePT_toTorus _ ?_ ?_
  · show |(stdTube (s, 1)).1 - 3 * dip (stdTube (s, 1)).2| < 8
    rw [dip_of_rigid hr, mul_zero, sub_zero]
    exact (abs_stdTube_one_fst_le s).trans_lt (by norm_num)
  · show ‖(26 / 5 : ℂ) - unroll (stdTube (s, 1)).2‖ < 40
    rw [unroll_of_rigid hr]
    have h26 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by simp
    have h := norm_sub_le (26 / 5 : ℂ) (stdTube (s, 1)).2
    rw [h26] at h
    linarith [norm_stdTube_one_snd_le s]

/-- On the arc from `-40°` to `40°` the parallel around the leaf at slot `0` crosses the cone of
the first sheet once. -/
theorem psi_leafP_arc_one (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafP (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-40 * Real.pi / 180) (40 * Real.pi / 180)) = x⁻¹ := by
  have hpi := Real.pi_pos
  have hab : -40 * Real.pi / 180 ≤ 40 * Real.pi / 180 := by linarith
  have hcos : ∀ s ∈ Set.Icc (-40 * Real.pi / 180) (40 * Real.pi / 180), 3 / 4 ≤ Real.cos s :=
    fun s hs => three_quarters_le_cos_of_abs_le (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
  have hu : ContinuousOn (fun s : ℝ => (⟨(coreLevel (leafP (stdTube (s, 1)))).re,
      (coreLevel (leafP (stdTube (s, 1)))).im + (coreLevel (leafP (stdTube (s, 1)))).re⟩ : ℂ))
      (Set.Icc (-40 * Real.pi / 180) (40 * Real.pi / 180)) := fun s hs =>
    (ContinuousAt.comp (f := fun t : ℝ => leafP (stdTube (t, 1)))
      (continuous_complexMk (Complex.continuous_re.comp continuous_coreLevel)
        ((Complex.continuous_im.comp continuous_coreLevel).add
          (Complex.continuous_re.comp continuous_coreLevel))).continuousAt
      (continuousAt_leafP_stdTube_one
        (stdTube_one_snd_mem_slitPlane (hcos s hs)))).continuousWithinAt
  have h40 : 3 / 4 ≤ Real.cos (40 * Real.pi / 180) :=
    hcos _ ⟨hab, le_rfl⟩
  have hsin : 0 < Real.sin (40 * Real.pi / 180) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hb : (coreLevel (leafP (stdTube (40 * Real.pi / 180, 1)))).im +
      (coreLevel (leafP (stdTube (40 * Real.pi / 180, 1)))).re < 0 :=
    coreLevel_leafP_stdTube_one_im_add_re_neg h40 (cos_forty_le.trans (by norm_num)) hsin
  have ha : 0 < (coreLevel (leafP (stdTube (-40 * Real.pi / 180, 1)))).im +
      (coreLevel (leafP (stdTube (-40 * Real.pi / 180, 1)))).re := by
    have e : -40 * Real.pi / 180 = -(40 * Real.pi / 180) := by ring
    refine coreLevel_leafP_stdTube_one_im_add_re_pos ?_ ?_ ?_
    · rw [e, Real.cos_neg]
      exact h40
    · rw [e, Real.cos_neg]
      exact cos_forty_le.trans (by norm_num)
    · rw [e, Real.sin_neg]
      linarith
  rw [hΨ.arcPath_left_wedge c hab hu (fun s hs => ?_)
    (fun s _ => by rw [hB, hc]; exact sheetB_leafP_ne_one hd s) (fun s hs => ?_)]
  · show x ^ ((if 0 ≤ (coreLevel (leafP (stdTube (40 * Real.pi / 180, 1)))).im +
        (coreLevel (leafP (stdTube (40 * Real.pi / 180, 1)))).re then (1 : ℤ) else 0) -
      if 0 ≤ (coreLevel (leafP (stdTube (-40 * Real.pi / 180, 1)))).im +
        (coreLevel (leafP (stdTube (-40 * Real.pi / 180, 1)))).re then 1 else 0) = x⁻¹
    rw [if_neg (not_le.2 hb), if_pos ha.le, zero_sub, zpow_neg_one]
  · show (coreLevel (leafP (stdTube (s, 1)))).re < 0 ∨
      (coreLevel (leafP (stdTube (s, 1)))).im + (coreLevel (leafP (stdTube (s, 1)))).re ≠ 0
    rcases lt_or_ge (4 / 5) (Real.cos s) with h45 | h45
    · exact Or.inl (coreLevel_leafP_stdTube_one_re_neg h45)
    · rcases lt_trichotomy (Real.sin s) 0 with hσ | hσ | hσ
      · exact Or.inr (coreLevel_leafP_stdTube_one_im_add_re_pos (hcos s hs) h45 hσ).ne'
      · have h1 := Real.sin_sq_add_cos_sq s
        rw [hσ] at h1
        nlinarith [hcos s hs]
      · exact Or.inr (coreLevel_leafP_stdTube_one_im_add_re_neg (hcos s hs) h45 hσ).ne
  · rw [hA, hc, sheetA, wallT_leafP_of_le_cos hd (hcos s hs),
      conePT_leafP_of_le_cos hd (hcos s hs), neg_one_mul]
    rfl

/-- On the arc from `40°` to `320°` the parallel around the leaf at slot `0` runs once along the
strip of the leaf, against the direction of the period, and crosses the wall once. -/
theorem psi_leafP_arc_two (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafP (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (40 * Real.pi / 180) (320 * Real.pi / 180)) = x⁻¹ := by
  obtain ⟨L, hL, hLp⟩ := hd.exists_lift_wallT
  obtain ⟨m, hm, hmT, hm0, hm1⟩ := exists_continuousOn_leafP_arc
  have hpi := Real.pi_pos
  have hab : 40 * Real.pi / 180 ≤ 320 * Real.pi / 180 := by linarith
  have hab' : -40 * Real.pi / 180 ≤ 40 * Real.pi / 180 := by linarith
  have hcos : ∀ s ∈ Set.Icc (-40 * Real.pi / 180) (40 * Real.pi / 180), 3 / 4 ≤ Real.cos s :=
    fun s hs => three_quarters_le_cos_of_abs_le (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
  have h1 : L (leafP (stdTube (320 * Real.pi / 180, 1))) =
      L (leafP (stdTube (320 * Real.pi / 180, 1)) - period 0 1 0) + 2 * Real.pi := by
    have h := hLp (leafP (stdTube (320 * Real.pi / 180, 1)) - period 0 1 0)
    rwa [sub_add_cancel] at h
  have h2 : stdTube (320 * Real.pi / 180, 1) = stdTube (-40 * Real.pi / 180, 1) := by
    rw [← stdTube_add_two_pi (-40 * Real.pi / 180) 1]
    congr 2
    ring
  have h3 : L (leafP (stdTube (40 * Real.pi / 180, 1))) =
      L (leafP (stdTube (-40 * Real.pi / 180, 1))) := by
    refine eq_of_continuousOn_of_circleExp_eq (f := fun s => L (leafP (stdTube (s, 1)))) hab'
      (fun s hs => (ContinuousAt.comp (f := fun t : ℝ => leafP (stdTube (t, 1)))
        L.continuous.continuousAt (continuousAt_leafP_stdTube_one
          (stdTube_one_snd_mem_slitPlane (hcos s hs)))).continuousWithinAt) fun s hs => ?_
    show Circle.exp (L (leafP (stdTube (s, 1)))) =
      Circle.exp (L (leafP (stdTube (-40 * Real.pi / 180, 1))))
    rw [hL, hL, wallT_leafP_of_le_cos hd (hcos s hs),
      wallT_leafP_of_le_cos hd (hcos _ ⟨le_rfl, hab'⟩)]
  have hk : L (m (320 * Real.pi / 180)) =
      L (m (40 * Real.pi / 180)) + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
    rw [hm0, hm1, h3, ← h2]
    push_cast
    linarith
  rw [hΨ.arcPath_left_of_sub_eq c hab (Γ := fun s => L (m s))
    (L.continuous.comp_continuousOn hm)
    (fun s _ => by rw [hB, hc]; exact sheetB_leafP_ne_one hd s) (fun s hs => ?_) hk,
    zpow_neg_one]
  show Circle.exp (L (m s)) = A (c s)
  rw [hL, hmT, hA, hc, sheetA, conePT_leafP_of_cos_le hd (cos_le_of_mem_Icc hs), mul_one]

/-- **The parallel of the solid torus around the leaf at slot `0`**: the crossing function is
trivial on it as soon as the square of `x` is trivial. -/
theorem psi_parallel_leafP (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (hx : x * x = 1) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafP (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-40 * Real.pi / 180) (-40 * Real.pi / 180 + 2 * Real.pi)) = 1 := by
  have e : -40 * Real.pi / 180 + 2 * Real.pi = 320 * Real.pi / 180 := by ring
  rw [e, hΨ.arcPath_mul c _ (40 * Real.pi / 180) _, psi_leafP_arc_one hd hA hB hΨ c hc,
    psi_leafP_arc_two hd hA hB hΨ c hc, ← mul_inv_rev, hx, inv_one]

end Crossing

end Clasper.TorusY

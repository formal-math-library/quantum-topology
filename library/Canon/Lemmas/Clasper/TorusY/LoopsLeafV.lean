/-
The crossing function of the two sheets of the Y-clasper of the 3-torus on the parallel of the
solid torus around the leaf at slot `1`.
-/
import Canon.Lemmas.Clasper.TorusY.LoopsBasic

/-!
# The crossing function on the parallel around the leaf at slot `1`

The leaf at slot `1` of the Y-clasper of the torus is a helicoidal ramp, which rises by the
vertical period `16` in one turn.  The parallel `s ↦ leafV (stdTube (s, 1))` of the solid torus
around it stays away from the first sheet of `Clasper.TorusY.sheetA`, `Clasper.TorusY.sheetB`,
and crosses the second sheet twice, in the same direction: once through the cone under the
component of the node at slot `1`, with which the component around the leaf is clasped, and once
through the horizontal sheet at height `8`, on the way up the ramp.  Cut into four arcs at the
angles `-90°, -40°, 40°, 90°, 270°`, it gives the values

`1, y⁻¹, 1, y⁻¹`

of the crossing function `Ψ`, whose product is trivial as soon as `y² = 1`.
-/

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace Clasper.TorusY

/-! ### The parallel in the model space -/

/-- The coordinates of the parallel `w = 1` of the standard solid torus. -/
theorem stdTube_one_coords (s : ℝ) :
    (stdTube (s, 1)).1 = -(Real.sin (3 * s) / 4) ∧
      (stdTube (s, 1)).2.re = 1 + 41 / 20 * Real.cos s ∧
      (stdTube (s, 1)).2.im = 41 / 20 * Real.sin s := by
  obtain ⟨h1, h2, h3⟩ := stdTube_coords s 1
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Complex.one_im]
    ring
  · rw [h2, Complex.one_re]
    ring
  · rw [h3, Complex.one_re]
    ring

/-- The distance of a point rotated by `e^{2πik/3}` from a point `c` is the distance of the
point from the rotation of `c` by `e^{-2πik/3}`. -/
theorem norm_slotDir_mul_sub (k : Fin 3) (x c : ℂ) :
    ‖slotDir k * x - c‖ = ‖x - (starRingEnd ℂ) (slotDir k) * c‖ := by
  have e : x - (starRingEnd ℂ) (slotDir k) * c =
      (starRingEnd ℂ) (slotDir k) * (slotDir k * x - c) := by
    rw [mul_sub, ← mul_assoc, conj_slotDir_mul_self_eq_one, one_mul]
  rw [e, norm_mul, RCLike.norm_conj, norm_slotDir_eq_one, one_mul]

/-- A point at distance more than `2` and at most `80` from a point `c` of the plane stays at
distance more than `2` from `c` under the translations of the lattice. -/
theorem two_lt_norm_add_period_snd_sub {z c : ℂ} (h0 : 2 < ‖z - c‖) (h1 : ‖z - c‖ ≤ 80)
    (a b n : ℤ) : 2 < ‖z + (period a b n).2 - c‖ := by
  by_cases hbn : ‖(period a b n).2‖ < 28 * Real.pi
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_norm_period_snd_lt hbn
    have e : (period a 0 0).2 = 0 := by simp [period]
    rw [e, add_zero]
    exact h0
  · rw [not_lt] at hbn
    have h3 := norm_sub_norm_le (period a b n).2 (-(z - c))
    rw [norm_neg, sub_neg_eq_add] at h3
    have e : z + (period a b n).2 - c = (period a b n).2 + (z - c) := by ring
    rw [e]
    linarith [Real.pi_gt_three]

/-- The planar coordinate of the parallel around the leaf at slot `1`, in the frame of the leaf
at slot `2`, does not lie over the part `3/10 ≤ X ≤ 17/5` of the strip, modulo the lattice. -/
theorem leafV_re_notMem (s : ℝ) (b : ℤ) :
    26 / 5 - ((starRingEnd ℂ) (slotDir 2) * (slotDir 1 * (26 / 5 - (stdTube (s, 1)).2))).re +
      14 * Real.pi * Real.sqrt 3 * b ∉ Set.Icc (3 / 10 : ℝ) (17 / 5) := by
  have hun : ‖(starRingEnd ℂ) (slotDir 2) * slotDir 1‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, norm_slotDir_eq_one, norm_slotDir_eq_one, one_mul]
  have hure := conj_slotDir_two_mul_slotDir_one_re
  have e : (starRingEnd ℂ) (slotDir 2) * (slotDir 1 * (26 / 5 - (stdTube (s, 1)).2)) =
      (starRingEnd ℂ) (slotDir 2) * slotDir 1 * ((21 / 5 : ℝ) : ℂ) -
        (starRingEnd ℂ) (slotDir 2) * slotDir 1 * ((stdTube (s, 1)).2 - 1) := by
    push_cast
    ring
  have h2 := Complex.abs_re_le_norm
    ((starRingEnd ℂ) (slotDir 2) * slotDir 1 * ((stdTube (s, 1)).2 - 1))
  rw [norm_mul, hun, one_mul, norm_stdTube_one_snd_sub_one, abs_le] at h2
  rw [e, Complex.sub_re, Complex.re_mul_ofReal, hure]
  rintro ⟨hlo, hhi⟩
  rcases period_re_mul_int_cases b with rfl | hb | hb
  · rw [Int.cast_zero, mul_zero] at hhi
    linarith
  · linarith
  · linarith

/-- The planar coordinate of the parallel around the leaf at slot `1` is at distance more than
`2`, and at most `80`, from the point `1`. -/
theorem two_lt_norm_leafV_sub_one (s : ℝ) :
    2 < ‖slotDir 1 * (26 / 5 - (stdTube (s, 1)).2) - 1‖ ∧
      ‖slotDir 1 * (26 / 5 - (stdTube (s, 1)).2) - 1‖ ≤ 80 := by
  obtain ⟨-, hre, -⟩ := stdTube_one_coords s
  constructor
  · rw [norm_slotDir_mul_sub, mul_one]
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    have h265 : ((26 / 5 : ℂ)).re = 26 / 5 := by norm_num
    rw [Complex.sub_re, Complex.sub_re, h265, hre, Complex.conj_re, slotDir_one]
    show 2 < 26 / 5 - (1 + 41 / 20 * Real.cos s) - -1 / 2
    linarith [Real.cos_le_one s]
  · have h3 := norm_sub_le (slotDir 1 * (26 / 5 - (stdTube (s, 1)).2)) 1
    have h4 := norm_sub_le (26 / 5 : ℂ) (stdTube (s, 1)).2
    have h5 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by norm_num
    rw [norm_mul, norm_slotDir_eq_one, one_mul, norm_one] at h3
    linarith [norm_stdTube_one_snd_le s]

/-- On the part `cos s ≤ 39/50` of the parallel around the leaf at slot `1`, the planar
coordinate is at distance more than `2`, and at most `80`, from the point `e^{2πi/3}`. -/
theorem two_lt_norm_leafV_sub_slotDir {s : ℝ} (hs : Real.cos s ≤ 39 / 50) :
    2 < ‖slotDir 1 * (26 / 5 - (stdTube (s, 1)).2) - slotDir 1‖ ∧
      ‖slotDir 1 * (26 / 5 - (stdTube (s, 1)).2) - slotDir 1‖ ≤ 80 := by
  obtain ⟨-, hre, him⟩ := stdTube_one_coords s
  have e : slotDir 1 * (26 / 5 - (stdTube (s, 1)).2) - slotDir 1 =
      slotDir 1 * (21 / 5 - (stdTube (s, 1)).2) := by ring
  rw [e, norm_mul, norm_slotDir_eq_one, one_mul]
  constructor
  · have h215 : ((21 / 5 : ℂ)).re = 21 / 5 := by norm_num
    have h215' : ((21 / 5 : ℂ)).im = 0 := by norm_num
    have hsq : ‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ ^ 2 = 5777 / 400 - 328 / 25 * Real.cos s := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, h215, h215', hre,
        him]
      nlinarith [Real.sin_sq_add_cos_sq s]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hsq]
    linarith
  · have h4 := norm_sub_le (21 / 5 : ℂ) (stdTube (s, 1)).2
    have h5 : ‖(21 / 5 : ℂ)‖ = 21 / 5 := by norm_num
    linarith [norm_stdTube_one_snd_le s]

/-! ### Estimates of angles -/

/-- The cosine of `40°` is at most `77/100`. -/
theorem cos_two_pi_div_nine_le : Real.cos (2 * Real.pi / 9) ≤ 77 / 100 := by
  have h1 : (697 / 1000 : ℝ) ≤ 2 * Real.pi / 9 := by linarith [Real.pi_gt_d2]
  have h2 : 2 * Real.pi / 9 ≤ 7 / 10 := by linarith [Real.pi_lt_d2]
  have habs : |2 * Real.pi / 9| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hb := (abs_le.1 (Real.cos_bound habs)).2
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.pi / 9)] at hb
  have hx2 : (697 / 1000 : ℝ) ^ 2 ≤ (2 * Real.pi / 9) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hx4 : (2 * Real.pi / 9) ^ 4 ≤ (7 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) h2 4
  norm_num at hx2 hx4
  linarith

/-- The cosine is at least `3/4` on the interval `[-7/10, 7/10]`. -/
theorem three_quarters_le_cos {s : ℝ} (hs : |s| ≤ 7 / 10) : 3 / 4 ≤ Real.cos s := by
  have h := Real.one_sub_sq_div_two_le_cos (x := s)
  have h2 : s ^ 2 ≤ (7 / 10) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  norm_num at h2
  linarith

/-- Between `40°` and `90°` in absolute value the cosine lies between `0` and `77/100`. -/
theorem cos_mem_of_abs_mem {s : ℝ} (h1 : 2 * Real.pi / 9 ≤ |s|) (h2 : |s| ≤ Real.pi / 2) :
    0 ≤ Real.cos s ∧ Real.cos s ≤ 77 / 100 := by
  have hpi := Real.pi_pos
  rw [← Real.cos_abs s]
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg s], h2⟩,
    (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h1).trans
      cos_two_pi_div_nine_le⟩

/-- The turn of the argument of a point `ζ` with `Re ζ ≥ 1` and `|Im ζ| ≤ 41/20` is at most
`π/2 - 2/5` in absolute value. -/
theorem abs_turn_arg_le {ζ : ℂ} (h1 : 1 ≤ ζ.re) (h2 : |ζ.im| ≤ 41 / 20) :
    |turn ζ.arg| ≤ Real.pi / 2 - 2 / 5 := by
  have hζ : ζ ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at h1
    norm_num at h1
  refine (abs_turn_le_abs ζ.arg).trans ?_
  by_contra hcon
  rw [not_le] at hcon
  have hlt : Real.cos |ζ.arg| < Real.cos (Real.pi / 2 - 2 / 5) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_gt_three])
      (Complex.abs_arg_le_pi ζ) hcon
  rw [Real.cos_abs, Real.cos_pi_div_two_sub, Complex.cos_arg hζ] at hlt
  have hsin : Real.sin (2 / 5) ≤ 2 / 5 := Real.sin_le (by norm_num)
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hlt' : ζ.re < 2 / 5 * ‖ζ‖ := by
    have h3 := lt_of_lt_of_le hlt hsin
    rwa [div_lt_iff₀ hn] at h3
  have hsq : ‖ζ‖ ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have him : ζ.im * ζ.im ≤ (41 / 20) ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hre2 : 1 ≤ ζ.re * ζ.re := by nlinarith
  have hpos : 0 < 2 / 5 * ‖ζ‖ + ζ.re := by linarith
  nlinarith [mul_pos (sub_pos.2 hlt') hpos]

/-- The height of the parallel around the leaf at slot `1` is at most `4` in absolute value on
the part `cos s ≥ 0`. -/
theorem abs_leafV_fst_le {s : ℝ} (hs : 0 ≤ Real.cos s) : |(leafV (stdTube (s, 1))).1| ≤ 4 := by
  obtain ⟨-, hre, him⟩ := stdTube_one_coords s
  have ht := abs_turn_arg_le (ζ := (stdTube (s, 1)).2) (by rw [hre]; linarith)
    (by
      rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 20)]
      nlinarith [Real.abs_sin_le_one s])
  have h0 := abs_stdTube_one_fst_le s
  have hpi := Real.pi_pos
  have hk : 8 / Real.pi * Real.pi = 8 := div_mul_cancel₀ 8 hpi.ne'
  have hk2 : 2 < 8 / Real.pi := by
    rw [lt_div_iff₀ hpi]
    linarith [Real.pi_lt_d2]
  have h3 : |8 / Real.pi * turn (stdTube (s, 1)).2.arg| ≤
      8 / Real.pi * (Real.pi / 2 - 2 / 5) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / Real.pi)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have h4 : 8 / Real.pi * (Real.pi / 2 - 2 / 5) = 4 - 2 / 5 * (8 / Real.pi) := by
    linear_combination hk / 2
  have h5 := abs_add_le (stdTube (s, 1)).1 (8 / Real.pi * turn (stdTube (s, 1)).2.arg)
  show |(stdTube (s, 1)).1 + 8 / Real.pi * turn (stdTube (s, 1)).2.arg| ≤ 4
  linarith

/-! ### The ramp -/

/-- The planar coordinate of a point of the parallel `w = 1` of the standard solid torus is not
zero. -/
theorem stdTube_one_snd_ne_zero (s : ℝ) : (stdTube (s, 1)).2 ≠ 0 := fun h => by
  have hn := norm_stdTube_one_snd_sub_one s
  rw [h, zero_sub, norm_neg, norm_one] at hn
  norm_num at hn

/-- On the part `cos s ≤ 0` of the parallel `w = 1` of the standard solid torus the planar
coordinate lies in the part `Re ζ ≤ |ζ| / 2` of the plane, where the leaf at slot `1` is a
ramp. -/
theorem stdTube_one_snd_free {s : ℝ} (hs : Real.cos s ≤ 0) :
    (stdTube (s, 1)).2.re ≤ ‖(stdTube (s, 1)).2‖ / 2 := by
  obtain ⟨-, hre, him⟩ := stdTube_one_coords s
  have hsq : ‖(stdTube (s, 1)).2‖ ^ 2 =
      (stdTube (s, 1)).2.re * (stdTube (s, 1)).2.re +
        (stdTube (s, 1)).2.im * (stdTube (s, 1)).2.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hn := norm_nonneg (stdTube (s, 1)).2
  rcases le_or_gt (stdTube (s, 1)).2.re 0 with h | h
  · linarith
  · rw [hre, him] at hsq
    rw [hre] at h ⊢
    have h1 := Real.sin_sq_add_cos_sq s
    by_contra hcon
    rw [not_le] at hcon
    nlinarith

/-- Where the planar coordinate `ζ` of a point lies in the part `Re ζ ≤ |ζ| / 2` of the plane,
the phase `exp (2πi H / 16)` of the height `H` of its image under the leaf map at slot `1` is
the phase of its own height times `ζ / |ζ|`: the ramp rises by `16` in one turn. -/
theorem circleExp_leafV_fst {p : ℝ × ℂ} (h0 : p.2 ≠ 0) (hfree : p.2.re ≤ ‖p.2‖ / 2) :
    (Circle.exp (2 * Real.pi * (leafV p).1 / 16) : ℂ) =
      Complex.exp (((Real.pi * p.1 / 8 : ℝ) : ℂ) * Complex.I) * (p.2 / (‖p.2‖ : ℂ)) := by
  have hc := cos_arg_le_of_free h0 hfree
  have hH : (leafV p).1 = p.1 + 8 / Real.pi * p.2.arg := by
    show p.1 + 8 / Real.pi * turn p.2.arg = _
    rw [turn_of_cos_le hc]
  have hpi := Real.pi_pos.ne'
  have e : 2 * Real.pi * (leafV p).1 / 16 = Real.pi * p.1 / 8 + p.2.arg := by
    rw [hH]
    field_simp
    ring
  have hn : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  rw [Circle.coe_exp, e, Complex.ofReal_add, add_mul, Complex.exp_add]
  congr 1
  rw [eq_div_iff hn, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I p.2

/-- The signs of the imaginary and real parts of `e^{iε} ζ / |ζ|` for a small angle `ε` and a
point `ζ` with `|Re ζ| ≤ 21/20`: the imaginary part has the sign of `Im ζ` where
`|Im ζ| ≥ 1/5`, and the real part is negative where `|Im ζ| < 1/5` and `Re ζ ≤ -1`. -/
theorem phase_im_re {ε : ℝ} {ζ : ℂ} (hε : |ε| ≤ 1 / 10) (hζ : ζ ≠ 0) (hre : |ζ.re| ≤ 21 / 20) :
    (1 / 5 ≤ ζ.im → 0 < (Complex.exp ((ε : ℂ) * Complex.I) * (ζ / (‖ζ‖ : ℂ))).im) ∧
      (ζ.im ≤ -1 / 5 → (Complex.exp ((ε : ℂ) * Complex.I) * (ζ / (‖ζ‖ : ℂ))).im < 0) ∧
        (|ζ.im| < 1 / 5 → ζ.re ≤ -1 →
          (Complex.exp ((ε : ℂ) * Complex.I) * (ζ / (‖ζ‖ : ℂ))).re < 0) := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hcos : 199 / 200 ≤ Real.cos ε := by
    have h := Real.one_sub_sq_div_two_le_cos (x := ε)
    have h2 : ε ^ 2 ≤ (1 / 10) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg ε) hε 2
    norm_num at h2
    linarith
  have hsin : |Real.sin ε| ≤ 1 / 10 := Real.abs_sin_le_abs.trans hε
  have him : (Complex.exp ((ε : ℂ) * Complex.I) * (ζ / (‖ζ‖ : ℂ))).im =
      (Real.cos ε * ζ.im + Real.sin ε * ζ.re) / ‖ζ‖ := by
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.div_ofReal_im, Complex.div_ofReal_re]
    ring
  have hre' : (Complex.exp ((ε : ℂ) * Complex.I) * (ζ / (‖ζ‖ : ℂ))).re =
      (Real.cos ε * ζ.re - Real.sin ε * ζ.im) / ‖ζ‖ := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.div_ofReal_im, Complex.div_ofReal_re]
    ring
  have hsr : |Real.sin ε * ζ.re| ≤ 1 / 10 * (21 / 20) := by
    rw [abs_mul]
    exact mul_le_mul hsin hre (abs_nonneg _) (by norm_num)
  rw [abs_le] at hsr
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [him]
    refine div_pos ?_ hn
    nlinarith [mul_nonneg (sub_nonneg.2 hcos) (sub_nonneg.2 h)]
  · rw [him]
    refine div_neg_of_neg_of_pos ?_ hn
    nlinarith [mul_nonneg (sub_nonneg.2 hcos) (by linarith : (0 : ℝ) ≤ -1 / 5 - ζ.im)]
  · rw [hre']
    refine div_neg_of_neg_of_pos ?_ hn
    have hsi : |Real.sin ε * ζ.im| ≤ 1 / 10 * (1 / 5) := by
      rw [abs_mul]
      exact mul_le_mul hsin h.le (abs_nonneg _) (by norm_num)
    rw [abs_le] at hsi
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.cos ε) (by linarith : (0 : ℝ) ≤ -1 - ζ.re)]

/-! ### The cone under the component of the node at slot `1` -/

/-- The square of the distance of the planar coordinate of the parallel `w = 1` of the standard
solid torus from the point `21/5`. -/
theorem norm_sub_stdTube_one_snd_sq (s : ℝ) :
    ‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ ^ 2 = 5777 / 400 - 328 / 25 * Real.cos s := by
  obtain ⟨-, hre, him⟩ := stdTube_one_coords s
  have h215 : ((21 / 5 : ℂ)).re = 21 / 5 := by norm_num
  have h215' : ((21 / 5 : ℂ)).im = 0 := by norm_num
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, h215, h215', hre, him]
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- The cone function at slot `1` at a point rotated to slot `1`. -/
theorem coneV_slotDir_mul (h : ℝ) (x : ℂ) :
    coneV (h, slotDir 1 * x) =
      wedgeCollapse ⟨‖x - 1‖ - 2, h + ((x - 1) ^ 3).im / 32 - (‖x - 1‖ - 2)⟩ := by
  have e : (starRingEnd ℂ) (slotDir 1) * (slotDir 1 * x) = x := by
    rw [← mul_assoc, conj_slotDir_mul_self_eq_one, one_mul]
  rw [coneV]
  simp only [e]
  rfl

/-- The real inequality behind the crossing of the cone: for `c = cos s` between `3/4` and
`4177/5248`, `σ = sin s` and `N = |16/5 - (41/20) e^{is}|`, the height of the parallel above the
cone `v - (N - 2)` has the sign opposite to that of `σ`. -/
theorem leafV_cone_aux {c σ N : ℝ} (h1 : c ^ 2 + σ ^ 2 = 1) (hc : 3 / 4 ≤ c)
    (hc' : c ≤ 4177 / 5248) (hN0 : 0 ≤ N) (hN : N ^ 2 = 5777 / 400 - 328 / 25 * c) :
    (0 < σ → -(3 * σ - 4 * σ ^ 3) / 4 + (3 * (16 / 5 - 41 / 20 * c) ^ 2 * -(41 / 20 * σ) -
        (-(41 / 20 * σ)) ^ 3) / 32 - (N - 2) < 0) ∧
      (σ < 0 → 0 < -(3 * σ - 4 * σ ^ 3) / 4 + (3 * (16 / 5 - 41 / 20 * c) ^ 2 * -(41 / 20 * σ) -
        (-(41 / 20 * σ)) ^ 3) / 32 - (N - 2)) := by
  have hσ2 : σ ^ 2 ≤ 7 / 16 := by nlinarith
  have hσ2' : 9 / 25 ≤ σ ^ 2 := by nlinarith
  have hN2 : 2 ≤ N := by nlinarith
  have hN3 : N ≤ 43 / 20 := by nlinarith
  have ha : 3 / 2 ≤ 16 / 5 - 41 / 20 * c := by linarith
  have ha2 : 9 / 4 ≤ (16 / 5 - 41 / 20 * c) ^ 2 := by nlinarith
  have hG : 3 / 5 ≤ (3 - 4 * σ ^ 2) / 4 +
      41 / 20 * (3 * (16 / 5 - 41 / 20 * c) ^ 2 - (41 / 20) ^ 2 * σ ^ 2) / 32 := by linarith
  have e : -(3 * σ - 4 * σ ^ 3) / 4 + (3 * (16 / 5 - 41 / 20 * c) ^ 2 * -(41 / 20 * σ) -
      (-(41 / 20 * σ)) ^ 3) / 32 = -σ * ((3 - 4 * σ ^ 2) / 4 +
        41 / 20 * (3 * (16 / 5 - 41 / 20 * c) ^ 2 - (41 / 20) ^ 2 * σ ^ 2) / 32) := by ring
  rw [e]
  constructor
  · intro hσ
    nlinarith [mul_pos hσ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 5) hG)]
  · intro hσ
    have hσ3 : 3 / 5 ≤ -σ := by nlinarith
    nlinarith [mul_le_mul hσ3 hG (by norm_num) (by linarith : (0 : ℝ) ≤ -σ)]

/-- The level of the parallel around the leaf at slot `1` with respect to the cone under the
component of the node at slot `1`, for `|s| ≤ 7/10`: the parallel is outside the disc under the
cone for `cos s > 4177/5248`, and otherwise above the cone for `sin s < 0` and below it for
`sin s > 0`. -/
theorem leafV_coneLevel {s : ℝ} (hs : |s| ≤ 7 / 10) :
    (4177 / 5248 < Real.cos s → ‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2 < 0) ∧
      (Real.cos s ≤ 4177 / 5248 → 0 < Real.sin s →
        (stdTube (s, 1)).1 + (((21 / 5 : ℂ) - (stdTube (s, 1)).2) ^ 3).im / 32 -
          (‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2) < 0) ∧
        (Real.cos s ≤ 4177 / 5248 → Real.sin s < 0 →
          0 < (stdTube (s, 1)).1 + (((21 / 5 : ℂ) - (stdTube (s, 1)).2) ^ 3).im / 32 -
            (‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2)) := by
  obtain ⟨hfst, hre, him⟩ := stdTube_one_coords s
  have hN := norm_sub_stdTube_one_snd_sq s
  have hN0 := norm_nonneg ((21 / 5 : ℂ) - (stdTube (s, 1)).2)
  have h215 : ((21 / 5 : ℂ)).re = 21 / 5 := by norm_num
  have h215' : ((21 / 5 : ℂ)).im = 0 := by norm_num
  have hv : (stdTube (s, 1)).1 + (((21 / 5 : ℂ) - (stdTube (s, 1)).2) ^ 3).im / 32 =
      -(3 * Real.sin s - 4 * Real.sin s ^ 3) / 4 +
        (3 * (16 / 5 - 41 / 20 * Real.cos s) ^ 2 * -(41 / 20 * Real.sin s) -
          (-(41 / 20 * Real.sin s)) ^ 3) / 32 := by
    rw [hfst, Real.sin_three_mul, im_pow_three, Complex.sub_re, Complex.sub_im, h215, h215', hre,
      him]
    ring
  have h1 : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  have hc := three_quarters_le_cos hs
  refine ⟨fun h => ?_, fun h hσ => ?_, fun h hσ => ?_⟩
  · nlinarith
  · rw [hv]
    exact (leafV_cone_aux h1 hc h hN0 hN).1 hσ
  · rw [hv]
    exact (leafV_cone_aux h1 hc h hN0 hN).2 hσ

section Crossing

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle} {A B : C(LinkCompl, Circle)}
  {H : Type*} [Group H] {x y : H} {Ψ : ∀ p q : LinkCompl, Path p q → H}

/-- The wall function is `-1` along the parallel around the leaf at slot `1`. -/
theorem wallT_leafV (hd : IsSheetData wallT liftT conePT coneVT) (s : ℝ) :
    wallT (toTorus (leafV (stdTube (s, 1)))) = -1 :=
  hd.wallT_eq_neg_one_of_re _ (leafV_re_notMem s)

/-- The cone function at slot `0` is `1` along the parallel around the leaf at slot `1`. -/
theorem conePT_leafV (hd : IsSheetData wallT liftT conePT coneVT) (s : ℝ) :
    conePT (toTorus (leafV (stdTube (s, 1)))) = 1 :=
  hd.conePT_eq_one_of_forall _ fun a b n =>
    Or.inr (two_lt_norm_add_period_snd_sub (two_lt_norm_leafV_sub_one s).1
      (two_lt_norm_leafV_sub_one s).2 a b n)

/-- The first sheet function is `-1` along the parallel around the leaf at slot `1`. -/
theorem sheetA_leafV (hd : IsSheetData wallT liftT conePT coneVT) (s : ℝ) :
    sheetA wallT conePT (toTorus (leafV (stdTube (s, 1)))) = -1 := by
  rw [sheetA, wallT_leafV hd, conePT_leafV hd, mul_one]

/-- The phase of the sheet is `1` along the parallel around the leaf at slot `1`. -/
theorem liftT_leafV (hd : IsSheetData wallT liftT conePT coneVT) (s : ℝ) :
    liftT (toTorus (leafV (stdTube (s, 1)))) = 1 :=
  hd.liftT_eq_one_of_re _ (leafV_re_notMem s)

/-- The cone function at slot `1` is `1` on the part `cos s ≤ 39/50` of the parallel around the
leaf at slot `1`. -/
theorem coneVT_leafV_of_cos_le (hd : IsSheetData wallT liftT conePT coneVT) {s : ℝ}
    (hs : Real.cos s ≤ 39 / 50) : coneVT (toTorus (leafV (stdTube (s, 1)))) = 1 :=
  hd.coneVT_eq_one_of_forall _ fun a b n =>
    Or.inr (two_lt_norm_add_period_snd_sub (two_lt_norm_leafV_sub_slotDir hs).1
      (two_lt_norm_leafV_sub_slotDir hs).2 a b n)

/-- The second sheet function along the part `|s| ≤ 7/10` of the parallel around the leaf at
slot `1`, where the leaf is not yet a ramp: minus the collapse of the level with respect to the
cone under the component of the node at slot `1`. -/
theorem sheetB_leafV_of_abs_le (hd : IsSheetData wallT liftT conePT coneVT) {s : ℝ}
    (hs : |s| ≤ 7 / 10) :
    sheetB liftT coneVT (toTorus (leafV (stdTube (s, 1)))) =
      -wedgeCollapse ⟨‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2,
        (stdTube (s, 1)).1 + (((21 / 5 : ℂ) - (stdTube (s, 1)).2) ^ 3).im / 32 -
          (‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2)⟩ := by
  have hc := three_quarters_le_cos hs
  obtain ⟨-, hre, him⟩ := stdTube_one_coords s
  have hrig : 11 / 20 * ‖(stdTube (s, 1)).2‖ ≤ (stdTube (s, 1)).2.re :=
    rigid_of_le_re_of_abs_im_le (by rw [hre]; linarith)
      (by
        rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 20)]
        nlinarith [Real.abs_sin_le_one s])
  have hp : leafV (stdTube (s, 1)) =
      ((stdTube (s, 1)).1, slotDir 1 * (26 / 5 - (stdTube (s, 1)).2)) := by
    show ((stdTube (s, 1)).1 + 8 / Real.pi * turn (stdTube (s, 1)).2.arg, _) = _
    rw [turn_of_le_cos (le_cos_arg_of_rigid hrig), mul_zero, add_zero]
  have h4 := abs_leafV_fst_le (s := s) (by linarith)
  have hphase :
      wedgeCollapse (Circle.exp (2 * Real.pi * (leafV (stdTube (s, 1))).1 / 16) : ℂ) = 1 := by
    refine wedgeCollapse_of_re_nonneg ?_
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have h5 := abs_le.1 h4
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, h5.1], by nlinarith [Real.pi_pos, h5.2]⟩
  have hnorm : ‖(leafV (stdTube (s, 1))).2‖ < 40 := by
    show ‖slotDir 1 * (26 / 5 - (stdTube (s, 1)).2)‖ < 40
    have h6 := norm_sub_le (26 / 5 : ℂ) (stdTube (s, 1)).2
    have h7 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by norm_num
    rw [norm_mul, norm_slotDir_eq_one, one_mul]
    linarith [norm_stdTube_one_snd_le s]
  have e : (26 / 5 : ℂ) - (stdTube (s, 1)).2 - 1 = 21 / 5 - (stdTube (s, 1)).2 := by ring
  rw [IsSheetData.sheetB_toTorus, liftT_leafV hd, Circle.coe_one, mul_one, hphase,
    hd.coneVT_toTorus _ (h4.trans_lt (by norm_num)) hnorm, hp, coneV_slotDir_mul, e, neg_one_mul]

/-- On the arc from `-90°` to `-40°` the parallel around the leaf at slot `1` crosses neither
sheet. -/
theorem psi_leafV_arc_one (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafV (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-90 * Real.pi / 180) (-40 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  have key : ∀ s ∈ Set.Icc (-90 * Real.pi / 180) (-40 * Real.pi / 180),
      0 ≤ Real.cos s ∧ Real.cos s ≤ 77 / 100 := fun s hs =>
    cos_mem_of_abs_mem (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
      (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])
  exact psi_arcPath_eq_one_of_forall hA hB hΨ c (p := fun s => leafV (stdTube (s, 1)))
    (by linarith) (fun s _ => hc s) (fun s hs => abs_leafV_fst_le (key s hs).1)
    (fun s _ => wallT_leafV hd s) (fun s _ => liftT_leafV hd s) (fun s _ => conePT_leafV hd s)
    fun s hs => coneVT_leafV_of_cos_le hd ((key s hs).2.trans (by norm_num))

/-- On the arc from `-40°` to `40°` the parallel around the leaf at slot `1` crosses the cone of
the second sheet once. -/
theorem psi_leafV_arc_two (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafV (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-40 * Real.pi / 180) (40 * Real.pi / 180)) = y⁻¹ := by
  have hpi := Real.pi_pos
  have habs : ∀ s ∈ Set.Icc (-40 * Real.pi / 180) (40 * Real.pi / 180), |s| ≤ 7 / 10 :=
    fun s hs => abs_le.2 ⟨by linarith [hs.1, Real.pi_lt_d2], by linarith [hs.2, Real.pi_lt_d2]⟩
  have hst : Continuous fun s : ℝ => stdTube (s, 1) :=
    contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)
  have hN : Continuous fun s : ℝ => ‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2 :=
    (continuous_const.sub hst.snd).norm.sub continuous_const
  have hu : Continuous fun s : ℝ => (⟨‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2,
      (stdTube (s, 1)).1 + (((21 / 5 : ℂ) - (stdTube (s, 1)).2) ^ 3).im / 32 -
        (‖(21 / 5 : ℂ) - (stdTube (s, 1)).2‖ - 2)⟩ : ℂ) :=
    continuous_complexMk hN ((hst.fst.add ((Complex.continuous_im.comp
      ((continuous_const.sub hst.snd).pow 3)).div_const 32)).sub hN)
  -- the cosine at the ends
  have hcos : ∀ s : ℝ, |s| = 40 * Real.pi / 180 → Real.cos s ≤ 4177 / 5248 := fun s hs => by
    rw [← Real.cos_abs, hs, show 40 * Real.pi / 180 = 2 * Real.pi / 9 by ring]
    exact cos_two_pi_div_nine_le.trans (by norm_num)
  rw [hΨ.arcPath_right_wedge c (by linarith) hu.continuousOn (fun s hs => ?_)
    (fun s _ => by rw [hA, hc, sheetA_leafV hd]; exact circle_neg_one_ne_one)
    fun s hs => by rw [hB, hc, sheetB_leafV_of_abs_le hd (habs s hs)]]
  · -- the ends: below the cone at `40°`, above it at `-40°`
    have hb : (0 : ℝ) < Real.sin (40 * Real.pi / 180) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have ha : Real.sin (-40 * Real.pi / 180) < 0 := by
      rw [show -40 * Real.pi / 180 = -(40 * Real.pi / 180) by ring, Real.sin_neg]
      linarith
    have h1 := (leafV_coneLevel (habs _ (Set.left_mem_Icc.2 (by linarith)))).2.2
      (hcos _ (by rw [abs_of_nonpos (by linarith)]; ring)) ha
    have h2 := (leafV_coneLevel (habs _ (Set.right_mem_Icc.2 (by linarith)))).2.1
      (hcos _ (abs_of_nonneg (by linarith))) hb
    rw [if_neg (not_le.2 h2), if_pos h1.le, zero_sub, zpow_neg, zpow_one]
  · -- the level avoids the non-negative real axis
    obtain ⟨k1, k2, k3⟩ := leafV_coneLevel (habs s hs)
    rcases lt_or_ge (4177 / 5248) (Real.cos s) with h | h
    · exact Or.inl (k1 h)
    · have hσ : Real.sin s ≠ 0 := fun h0 => by
        have h3 := Real.sin_sq_add_cos_sq s
        rw [h0] at h3
        nlinarith [three_quarters_le_cos (habs s hs)]
      rcases lt_or_gt_of_ne hσ with h' | h'
      · exact Or.inr (k3 h h').ne'
      · exact Or.inr (k2 h h').ne

/-- On the arc from `40°` to `90°` the parallel around the leaf at slot `1` crosses neither
sheet. -/
theorem psi_leafV_arc_three (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafV (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (40 * Real.pi / 180) (90 * Real.pi / 180)) = 1 := by
  have hpi := Real.pi_pos
  have key : ∀ s ∈ Set.Icc (40 * Real.pi / 180) (90 * Real.pi / 180),
      0 ≤ Real.cos s ∧ Real.cos s ≤ 77 / 100 := fun s hs =>
    cos_mem_of_abs_mem (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
      (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
  exact psi_arcPath_eq_one_of_forall hA hB hΨ c (p := fun s => leafV (stdTube (s, 1)))
    (by linarith) (fun s _ => hc s) (fun s hs => abs_leafV_fst_le (key s hs).1)
    (fun s _ => wallT_leafV hd s) (fun s _ => liftT_leafV hd s) (fun s _ => conePT_leafV hd s)
    fun s hs => coneVT_leafV_of_cos_le hd ((key s hs).2.trans (by norm_num))

/-- On the arc from `90°` to `270°` the parallel around the leaf at slot `1` climbs the ramp
through the horizontal part of the second sheet, which it crosses once. -/
theorem psi_leafV_arc_four (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafV (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (90 * Real.pi / 180) (270 * Real.pi / 180)) = y⁻¹ := by
  have hpi := Real.pi_pos
  have hcos : ∀ s ∈ Set.Icc (90 * Real.pi / 180) (270 * Real.pi / 180), Real.cos s ≤ 0 :=
    fun s hs => Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])
  -- the phase of the height along the ramp
  have hst : Continuous fun s : ℝ => stdTube (s, 1) :=
    contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)
  have hu : Continuous fun s : ℝ =>
      Complex.exp (((Real.pi * (stdTube (s, 1)).1 / 8 : ℝ) : ℂ) * Complex.I) *
        ((stdTube (s, 1)).2 / (‖(stdTube (s, 1)).2‖ : ℂ)) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul hst.fst).div_const 8)).mul continuous_const)).mul
      (hst.snd.div (Complex.continuous_ofReal.comp hst.snd.norm) fun s =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (stdTube_one_snd_ne_zero s)))
  have key : ∀ s : ℝ, Real.cos s ≤ 0 → _ := fun s hs =>
    phase_im_re (ε := Real.pi * (stdTube (s, 1)).1 / 8) (ζ := (stdTube (s, 1)).2)
      (by
        have h0 := abs_le.1 (abs_stdTube_one_fst_le s)
        rw [abs_le]
        constructor <;> nlinarith [Real.pi_lt_d2, h0.1, h0.2])
      (stdTube_one_snd_ne_zero s)
      (by
        rw [(stdTube_one_coords s).2.1, abs_le]
        constructor <;> linarith [Real.neg_one_le_cos s])
  have hB' : ∀ s ∈ Set.Icc (90 * Real.pi / 180) (270 * Real.pi / 180), B (c s) =
      -wedgeCollapse (Complex.exp (((Real.pi * (stdTube (s, 1)).1 / 8 : ℝ) : ℂ) * Complex.I) *
        ((stdTube (s, 1)).2 / (‖(stdTube (s, 1)).2‖ : ℂ))) := fun s hs => by
    rw [hB, hc, IsSheetData.sheetB_toTorus, liftT_leafV hd,
      coneVT_leafV_of_cos_le hd ((hcos s hs).trans (by norm_num)), mul_one, Circle.coe_one,
      mul_one, circleExp_leafV_fst (stdTube_one_snd_ne_zero s) (stdTube_one_snd_free (hcos s hs))]
  rw [hΨ.arcPath_right_wedge c (by linarith) hu.continuousOn (fun s hs => ?_)
    (fun s _ => by rw [hA, hc, sheetA_leafV hd]; exact circle_neg_one_ne_one) hB']
  · -- the ends: the planar coordinate is `1 + (41/20) i` at `90°` and `1 - (41/20) i` at `270°`
    have ha : Real.sin (90 * Real.pi / 180) = 1 := by
      rw [show 90 * Real.pi / 180 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hb : Real.sin (270 * Real.pi / 180) = -1 := by
      rw [show 270 * Real.pi / 180 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have h1 := (key _ (hcos _ (Set.left_mem_Icc.2 (by linarith)))).1
      (by rw [(stdTube_one_coords _).2.2, ha]; norm_num)
    have h2 := (key _ (hcos _ (Set.right_mem_Icc.2 (by linarith)))).2.1
      (by rw [(stdTube_one_coords _).2.2, hb]; norm_num)
    rw [if_neg (not_le.2 h2), if_pos h1.le, zero_sub, zpow_neg, zpow_one]
  · -- the phase avoids the non-negative real axis
    obtain ⟨k1, k2, k3⟩ := key s (hcos s hs)
    rcases le_or_gt (1 / 5) (stdTube (s, 1)).2.im with h | h
    · exact Or.inr (k1 h).ne'
    rcases le_or_gt (stdTube (s, 1)).2.im (-1 / 5) with h' | h'
    · exact Or.inr (k2 h').ne
    refine Or.inl (k3 (abs_lt.2 ⟨by linarith, h⟩) ?_)
    obtain ⟨-, hre, him⟩ := stdTube_one_coords s
    rw [him] at h h'
    rw [hre]
    have h3 := Real.sin_sq_add_cos_sq s
    have h4 := hcos s hs
    nlinarith

/-- **The parallel of the solid torus around the leaf at slot `1`**: the crossing function is
trivial on it as soon as the square of `y` is trivial. -/
theorem psi_parallel_leafV (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (hy : y * y = 1) (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) = toTorus (leafV (stdTube (s, 1)))) :
    Ψ _ _ (arcPath c (-90 * Real.pi / 180) (-90 * Real.pi / 180 + 2 * Real.pi)) = 1 := by
  have e : -90 * Real.pi / 180 + 2 * Real.pi = 270 * Real.pi / 180 := by ring
  rw [e, hΨ.arcPath_mul c (-90 * Real.pi / 180) (-40 * Real.pi / 180),
    hΨ.arcPath_mul c (-40 * Real.pi / 180) (40 * Real.pi / 180),
    hΨ.arcPath_mul c (40 * Real.pi / 180) (90 * Real.pi / 180),
    psi_leafV_arc_one hd hA hB hΨ c hc, psi_leafV_arc_two hd hA hB hΨ c hc,
    psi_leafV_arc_three hd hA hB hΨ c hc, psi_leafV_arc_four hd hA hB hΨ c hc, one_mul, one_mul,
    ← mul_inv_rev, hy, inv_one]

end Crossing

end Clasper.TorusY

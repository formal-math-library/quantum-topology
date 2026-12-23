/-
The crossing function of the two sheets of the Y-clasper of the 3-torus on a planar loop: the
wall function winds once in the planar direction.
-/
import Canon.Lemmas.Clasper.TorusY.LoopsBasic

/-!
# The wall winds once in the planar direction

The wall function of `Clasper.TorusY.IsSheetData` is `1` on a vertical torus over the planar
circle under the component around the leaf at slot `2` of the Y-clasper of the torus; this
circle is unrolled along the strip of the leaf and closes up around the torus.  The straight
planar loop through the point `(-6, 82/5)` in the direction of the period `28πi` crosses the
strip once, and along it the wall function is explicit.  Hence every continuous real lift of the
wall function to the model space increases by `2π` under the translation by this period
(`Clasper.TorusY.IsSheetData.exists_lift_wallT`), and the crossing function `Ψ` of the two
sheets takes the value `x` on the planar loop (`Clasper.TorusY.psi_planar`).
-/

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace Clasper.TorusY

/-! ### The planar line misses the link -/

/-- No translate of the height `-6` by a multiple of `16` is at most `3` in absolute value. -/
theorem three_lt_abs_neg_six_add (a : ℤ) : 3 < |(-6 : ℝ) + 16 * a| := by
  obtain ha | ha : a ≤ 0 ∨ 1 ≤ a := by omega
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- A height between `-13/4` and `1/4` is not a translate of the height `-6` by a multiple of
`16`. -/
theorem neg_six_ne_add_sixteen_mul {h : ℝ} (h1 : -13 / 4 ≤ h) (h2 : h ≤ 1 / 4) (a : ℤ) :
    (-6 : ℝ) ≠ h + 16 * a := by
  intro he
  obtain ha | ha : a ≤ -1 ∨ 0 ≤ a := by omega
  · have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast ha
    linarith
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    linarith

/-- The planar line through the point `(-6, 82/5)` in the direction of the period `28πi` does
not meet the link. -/
theorem toTorus_planar_notMem (s : ℝ) :
    toTorus (-6, 82 / 5 + s * (28 * Real.pi * Complex.I)) ∉ torusYCores := by
  intro hmem
  simp only [torusYCores, Set.mem_iUnion, Set.mem_range] at hmem
  obtain ⟨x, t, ht⟩ := hmem
  have hh := abs_stdTube_core_fst_le t
  rw [abs_le] at hh
  have hz3 := norm_stdTube_zero_snd_le t
  have hre0 : (82 / 5 + (s : ℂ) * (28 * Real.pi * Complex.I)).re = 82 / 5 := by simp
  rcases x with k | i | ⟨j, k⟩
  · change toTorus (torusYModel (Sum.inl k) (slotRot 0 (stdTube (t, 0)))) = _ at ht
    rw [slotRot_zero_apply] at ht
    obtain ⟨a, b, n, hp⟩ := toTorus_eq_toTorus_iff.1 ht
    have hp1 : (-6 : ℝ) = (torusYModel (Sum.inl k) (stdTube (t, 0))).1 + 16 * a :=
      congrArg Prod.fst hp
    have hp2 : (82 / 5 + (s : ℂ) * (28 * Real.pi * Complex.I)) =
        (torusYModel (Sum.inl k) (stdTube (t, 0))).2 + (period a b n).2 :=
      congrArg Prod.snd hp
    fin_cases k
    · have hd0 := dip_nonneg (stdTube (t, 0)).2
      have hd1 := dip_le_one (stdTube (t, 0)).2
      exact neg_six_ne_add_sixteen_mul (h := (stdTube (t, 0)).1 - 3 * dip (stdTube (t, 0)).2)
        (by linarith) (by linarith) a hp1
    · have hre := congrArg Complex.re hp2
      change _ = (slotDir 1 * (26 / 5 - (stdTube (t, 0)).2) + (period a b n).2).re at hre
      have h1 := Complex.abs_re_le_norm (slotDir 1 * (26 / 5 - (stdTube (t, 0)).2))
      have h2 : ‖(26 / 5 : ℂ) - (stdTube (t, 0)).2‖ ≤ 26 / 5 + 3 :=
        (norm_sub_le _ _).trans (add_le_add (by norm_num) hz3)
      rw [norm_mul, norm_slotDir_eq_one, one_mul, abs_le] at h1
      rw [hre0, Complex.add_re, period_snd_re] at hre
      rcases period_re_mul_int_cases n with rfl | hn | hn
      · rw [Int.cast_zero, mul_zero] at hre
        linarith
      · linarith
      · linarith
    · exact neg_six_ne_add_sixteen_mul (h := (stdTube (t, 0)).1) (by linarith) hh.2 a hp1
  · exact i.elim0
  · change toTorus (slotRot k (stdTube (t, 0))) = _ at ht
    obtain ⟨a, b, n, hp⟩ := toTorus_eq_toTorus_iff.1 ht
    have hp1 : (-6 : ℝ) = (stdTube (t, 0)).1 + 16 * a := congrArg Prod.fst hp
    exact neg_six_ne_add_sixteen_mul (by linarith) hh.2 a hp1

/-! ### The strip of the leaf at slot `2` along the planar line -/

/-- The square root of three lies between `1.732` and `1.7321`. -/
theorem sqrt_three_mem_Ioo : Real.sqrt 3 ∈ Set.Ioo (1.732 : ℝ) 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- The radius `r = 67/5 - 14π√3 + (√3/2) t` of the point of the strip of the leaf at slot `2`
over the point `82/5 + t i`. -/
def planarRadius (t : ℝ) : ℝ := 67 / 5 - 14 * Real.pi * Real.sqrt 3 + Real.sqrt 3 / 2 * t

/-- The angle `θ = (t/2 - (41/5)√3 - 14π) / 14` of the point of the strip of the leaf at slot
`2` over the point `82/5 + t i`. -/
def planarAngle (t : ℝ) : ℝ := (t / 2 - 41 / 5 * Real.sqrt 3 - 14 * Real.pi) / 14

/-- The point `r e^{iθ}` of the annulus of the leaf at slot `2` over the point `82/5 + t i` of
the plane. -/
def planarPoint (t : ℝ) : ℂ :=
  (planarRadius t : ℂ) * Complex.exp ((planarAngle t : ℂ) * Complex.I)

/-- A continuous real lift of the wall function along the line `Re z = 82/5`, from `t = 0` to
`t = 28π`: the lift `π s` of the wall function of the leaf over the segment `363/5 ≤ t ≤ 77`,
continued by constants. -/
def planarLift (t : ℝ) : ℝ :=
  Real.pi * max (-1) (min 1 (5 / 2 * (‖planarPoint (max (363 / 5) (min 77 t)) - 1‖ - 2)))

/-- The explicit lift along the line is continuous. -/
theorem continuous_planarLift : Continuous planarLift := by
  unfold planarLift planarPoint planarRadius planarAngle
  fun_prop

/-- Over the segment `363/5 ≤ t ≤ 77` the radius is positive and at most `7`. -/
theorem planarRadius_bounds {t : ℝ} (ht : t ∈ Set.Icc (363 / 5 : ℝ) 77) :
    0 < planarRadius t ∧ planarRadius t ≤ 7 := by
  obtain ⟨hs1, hs2⟩ := sqrt_three_mem_Ioo
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  obtain ⟨ht1, ht2⟩ := ht
  unfold planarRadius
  constructor <;> nlinarith

/-- Over the segment `363/5 ≤ t ≤ 77` the point of the annulus has modulus
`planarRadius t`. -/
theorem norm_planarPoint {t : ℝ} (ht : t ∈ Set.Icc (363 / 5 : ℝ) 77) :
    ‖planarPoint t‖ = planarRadius t := by
  rw [planarPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (planarRadius_bounds ht).1.le]

/-- At the lower end of the segment the point of the annulus is at distance less than `8/5`
from the point `1`. -/
theorem norm_planarPoint_sub_one_lt : ‖planarPoint (363 / 5) - 1‖ < 8 / 5 := by
  obtain ⟨hs1, hs2⟩ := sqrt_three_mem_Ioo
  have hp1 := Real.pi_gt_d4
  have h1 : ‖planarPoint (363 / 5) - 1‖ ≤ ‖planarPoint (363 / 5)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
  rw [norm_planarPoint ⟨le_rfl, by norm_num⟩, norm_one] at h1
  have h2 : planarRadius (363 / 5) < 3 / 5 := by
    unfold planarRadius
    nlinarith
  linarith

/-- At the upper end of the segment the point of the annulus is at distance more than `12/5`
from the point `1`. -/
theorem lt_norm_planarPoint_sub_one : 12 / 5 < ‖planarPoint 77 - 1‖ := by
  obtain ⟨hs1, hs2⟩ := sqrt_three_mem_Ioo
  have hp2 := Real.pi_lt_d4
  have h1 : ‖planarPoint 77‖ - ‖(1 : ℂ)‖ ≤ ‖planarPoint 77 - 1‖ := norm_sub_norm_le _ _
  rw [norm_planarPoint ⟨by norm_num, le_rfl⟩, norm_one] at h1
  have h2 : 17 / 5 < planarRadius 77 := by
    unfold planarRadius
    nlinarith
  linarith

/-- Below the segment the explicit lift is `-π`. -/
theorem planarLift_of_le {t : ℝ} (ht : t ≤ 363 / 5) : planarLift t = -Real.pi := by
  have h1 : max (363 / 5 : ℝ) (min 77 t) = 363 / 5 :=
    max_eq_left ((min_le_right _ _).trans ht)
  have h2 := norm_planarPoint_sub_one_lt
  have h3 : max (-1 : ℝ) (min 1 (5 / 2 * (‖planarPoint (363 / 5) - 1‖ - 2))) = -1 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [planarLift, h1, h3, mul_neg, mul_one]

/-- Above the segment the explicit lift is `π`. -/
theorem planarLift_of_ge {t : ℝ} (ht : 77 ≤ t) : planarLift t = Real.pi := by
  have h1 : max (363 / 5 : ℝ) (min 77 t) = 77 := by
    rw [min_eq_left ht, max_eq_right (by norm_num)]
  have h2 := lt_norm_planarPoint_sub_one
  have h3 : max (-1 : ℝ) (min 1 (5 / 2 * (‖planarPoint 77 - 1‖ - 2))) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  rw [planarLift, h1, h3, mul_one]

/-- The explicit lift is a lift of the wall function of the point of the annulus over the
projection of `t` to the segment. -/
theorem circle_exp_planarLift (t : ℝ) :
    Circle.exp (planarLift t) = wallFn (planarPoint (max (363 / 5) (min 77 t))) :=
  rfl

/-- Over the segment `363/5 ≤ t ≤ 77` the angle lies between `-π` and `-π/3`. -/
theorem planarAngle_bounds {t : ℝ} (ht : t ∈ Set.Icc (363 / 5 : ℝ) 77) :
    -Real.pi ≤ planarAngle t ∧ planarAngle t ≤ -(Real.pi / 3) := by
  obtain ⟨hs1, hs2⟩ := sqrt_three_mem_Ioo
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  obtain ⟨ht1, ht2⟩ := ht
  unfold planarAngle
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_le_iff₀ (by norm_num)]
    nlinarith

/-- The point `82/5 + t i` of the plane, read in the strip of the leaf at slot `2`, one period
below. -/
theorem planar_eq_strip_add_period (h t : ℝ) :
    ((h, 82 / 5 + t * Complex.I) : ℝ × ℂ) =
      (h, slotDir 2 * (26 / 5 - ((planarRadius t : ℂ) + 14 * planarAngle t * Complex.I))) +
        period 0 1 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [period]
  · simp only [Prod.snd_add, Complex.add_re, period_snd_re, slotDir_two, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_re, Complex.div_ofNat_im, planarRadius, planarAngle]
    linear_combination (-41 / 10 : ℝ) * h3
  · simp only [Prod.snd_add, Complex.add_im, period_snd_im, slotDir_two, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_re, Complex.div_ofNat_im, planarRadius, planarAngle]
    linear_combination (7 * Real.pi - t / 4) * h3

/-- The real part of a complex number rotated by `e^{-4πi/3}`. -/
theorem re_conj_slotDir_two_mul (z : ℂ) :
    ((starRingEnd ℂ) (slotDir 2) * z).re = -z.re / 2 - Real.sqrt 3 / 2 * z.im := by
  rw [slotDir_two, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The point `exp (iπ)` of the circle is `-1`. -/
theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

namespace IsSheetData

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle}

/-- The wall function on the vertical planar line `Re z = 82/5`, where the line crosses the
strip of the leaf at slot `2`: at the point `82/5 + t i` with `363/5 ≤ t ≤ 77` it is the wall
function of `r e^{iθ}` for `r = 67/5 - 14π√3 + (√3/2) t` and
`θ = (t/2 - (41/5)√3 - 14π) / 14`. -/
theorem wallT_planar_of_mem (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (363 / 5 : ℝ) 77) :
    wallT (toTorus (h, 82 / 5 + t * Complex.I)) =
      wallFn (((67 / 5 - 14 * Real.pi * Real.sqrt 3 + Real.sqrt 3 / 2 * t : ℝ) : ℂ) *
        Complex.exp ((((t / 2 - 41 / 5 * Real.sqrt 3 - 14 * Real.pi) / 14 : ℝ) : ℂ) *
          Complex.I)) := by
  obtain ⟨hr, hr'⟩ := planarRadius_bounds ht
  obtain ⟨hθ1, hθ2⟩ := planarAngle_bounds ht
  have hπ := Real.pi_pos
  have hθ : |planarAngle t| ≤ Real.pi := abs_le.2 ⟨hθ1, by linarith⟩
  have hc : Real.cos (planarAngle t) ≤ 1 / 2 := by
    rw [← Real.cos_neg, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [planar_eq_strip_add_period, toTorus_add_period]
  exact hd.wallT_of_free h hr hr' hθ hc

/-- The wall function is `-1` on the rest of one period of the vertical planar line
`Re z = 82/5`. -/
theorem wallT_planar_of_notMem (hd : IsSheetData wallT liftT conePT coneVT) (h : ℝ) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 28 * Real.pi) (ht : t ≤ 363 / 5 ∨ 77 ≤ t) :
    wallT (toTorus (h, 82 / 5 + t * Complex.I)) = -1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hs1, hs2⟩ := sqrt_three_mem_Ioo
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  refine hd.wallT_eq_neg_one_of_re h fun b hb => ?_
  rw [re_conj_slotDir_two_mul] at hb
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Set.mem_Icc] at hb
  norm_num at hb
  obtain ⟨hlo, hhi⟩ := hb
  have hP : 0 < Real.pi * Real.sqrt 3 := by positivity
  obtain hb | rfl | hb : b ≤ -2 ∨ b = -1 ∨ 0 ≤ b := by omega
  · have hb' : (b : ℝ) ≤ -2 := by exact_mod_cast hb
    nlinarith
  · push_cast at hlo hhi
    rcases ht with ht | ht <;> nlinarith
  · have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith

/-- **The wall winds once in the planar direction**: the wall function has a continuous real
lift to the model space which increases by `2π` under the translation by the period `28πi`. -/
theorem exists_lift_wallT (hd : IsSheetData wallT liftT conePT coneVT) :
    ∃ L : C(ℝ × ℂ, ℝ), (∀ p, Circle.exp (L p) = wallT (toTorus p)) ∧
      ∀ p, L (p + period 0 1 0) = L p + 2 * Real.pi := by
  obtain ⟨L, k, hL, hk⟩ := exists_lift_toTorus ⟨wallT, hd.continuous_wallT⟩
  have hπ := Real.pi_gt_d4
  suffices h : k 0 1 0 = 1 by
    refine ⟨L, hL, fun p => ?_⟩
    rw [hk, h, Int.cast_one, mul_one]
  -- the two lifts along the line, on the unit interval
  let Γ : C(unitInterval, ℝ) :=
    ⟨fun u => L (-6, 82 / 5 + ((u : ℝ) * (28 * Real.pi) : ℝ) * Complex.I), by fun_prop⟩
  let Γ₀ : C(unitInterval, ℝ) :=
    ⟨fun u => planarLift ((u : ℝ) * (28 * Real.pi)), by
      have := continuous_planarLift
      fun_prop⟩
  have hexp : ∀ u, Circle.exp (Γ u) = Circle.exp (Γ₀ u) := by
    intro u
    have hu0 : (0 : ℝ) ≤ (u : ℝ) * (28 * Real.pi) := mul_nonneg u.2.1 (by positivity)
    have hu1 : (u : ℝ) * (28 * Real.pi) ≤ 28 * Real.pi :=
      mul_le_of_le_one_left (by positivity) u.2.2
    change Circle.exp (L (-6, 82 / 5 + ((u : ℝ) * (28 * Real.pi) : ℝ) * Complex.I)) =
      Circle.exp (planarLift ((u : ℝ) * (28 * Real.pi)))
    rw [hL]
    change wallT (toTorus (-6, 82 / 5 + ((u : ℝ) * (28 * Real.pi) : ℝ) * Complex.I)) = _
    rcases le_or_gt ((u : ℝ) * (28 * Real.pi)) (363 / 5) with h1 | h1
    · rw [hd.wallT_planar_of_notMem (-6) hu0 hu1 (Or.inl h1), planarLift_of_le h1,
        Circle.exp_neg, circle_exp_pi, inv_neg, inv_one]
    · rcases le_or_gt 77 ((u : ℝ) * (28 * Real.pi)) with h2 | h2
      · rw [hd.wallT_planar_of_notMem (-6) hu0 hu1 (Or.inr h2), planarLift_of_ge h2,
          circle_exp_pi]
      · rw [hd.wallT_planar_of_mem (-6) ⟨h1.le, h2.le⟩, circle_exp_planarLift,
          min_eq_right h2.le, max_eq_right h1.le]
        rfl
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq Γ₀ Γ hexp
  have e0 : Γ 0 = -Real.pi + m * (2 * Real.pi) := by
    rw [hm 0]
    change planarLift (((0 : unitInterval) : ℝ) * (28 * Real.pi)) + _ = _
    rw [Set.Icc.coe_zero, zero_mul, planarLift_of_le (by norm_num)]
  have e1 : Γ 1 = Real.pi + m * (2 * Real.pi) := by
    rw [hm 1]
    change planarLift (((1 : unitInterval) : ℝ) * (28 * Real.pi)) + _ = _
    rw [Set.Icc.coe_one, one_mul, planarLift_of_ge (by linarith)]
  have e2 : Γ 1 = Γ 0 + 2 * Real.pi * k 0 1 0 := by
    change L (-6, 82 / 5 + (((1 : unitInterval) : ℝ) * (28 * Real.pi) : ℝ) * Complex.I) =
      L (-6, 82 / 5 + (((0 : unitInterval) : ℝ) * (28 * Real.pi) : ℝ) * Complex.I) + _
    rw [← hk]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [period]
    · simp only [period, Set.Icc.coe_one, Set.Icc.coe_zero, Prod.snd_add]
      push_cast
      ring
  have e3 : (2 * Real.pi) * (k 0 1 0 : ℝ) = (2 * Real.pi) * 1 := by linarith
  have e4 : (k 0 1 0 : ℝ) = 1 := mul_left_cancel₀ (by positivity) e3
  exact_mod_cast e4

end IsSheetData

section Crossing

variable {wallT liftT conePT coneVT : Manifold.FlatTorus 3 → Circle} {A B : C(LinkCompl, Circle)}
  {H : Type*} [Group H] {x y : H} {Ψ : ∀ p q : LinkCompl, Path p q → H}

/-- The second sheet function avoids `1` at the points of height `-6`. -/
theorem sheetB_ne_one_of_height (hd : IsSheetData wallT liftT conePT coneVT) (z : ℂ) :
    sheetB liftT coneVT (toTorus (-6, z)) ≠ 1 := by
  have hπ := Real.pi_pos
  obtain ⟨σ, ⟨hσ1, hσ2⟩, hσ⟩ := hd.exists_liftT_eq (toTorus (-6, z))
  rw [IsSheetData.sheetB_toTorus, hd.coneVT_eq_one_of_forall (-6, z) fun a b n =>
    Or.inl (three_lt_abs_neg_six_add a), mul_one, hσ, ← Circle.coe_mul, ← Circle.exp_add]
  intro h
  have e : 2 * Real.pi * ((-6, z) : ℝ × ℂ).1 / 16 + 2 * Real.pi * (8 - σ) / 16 =
      Real.pi * (2 - σ) / 8 := by
    change 2 * Real.pi * (-6 : ℝ) / 16 + 2 * Real.pi * (8 - σ) / 16 = _
    ring
  rw [e] at h
  have h1 : wedgeCollapse (Circle.exp (Real.pi * (2 - σ) / 8) : ℂ) = -1 := by
    rw [← h, neg_neg]
  rw [wedgeCollapse_eq_neg_one_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h1
  obtain ⟨hre, him⟩ := h1
  have h0 : Real.pi * (2 - σ) / 8 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 him
  rw [h0, Real.cos_zero] at hre
  linarith

/-- **The planar loop** through the point `(-6, 82/5)` in the direction of the period `28πi`
crosses the first sheet once and does not meet the second: the crossing function takes the value
`x` on it. -/
theorem psi_planar (hd : IsSheetData wallT liftT conePT coneVT)
    (hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q)
    (hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q) (hΨ : IsSheetCocycle A B x y Ψ)
    (c : C(ℝ, LinkCompl))
    (hc : ∀ s, (c s : Manifold.FlatTorus 3) =
      toTorus (-6, 82 / 5 + s * (28 * Real.pi * Complex.I))) :
    Ψ _ _ (arcPath c 0 1) = x := by
  obtain ⟨L, hL, hL'⟩ := hd.exists_lift_wallT
  have key := hΨ.arcPath_left_of_sub_eq c zero_le_one
    (Γ := fun s => L (-6, 82 / 5 + s * (28 * Real.pi * Complex.I))) (k := 1)
    (by fun_prop) (fun s _ => by rw [hB, hc]; exact sheetB_ne_one_of_height hd _)
    (fun s _ => by
      rw [hL, hA, sheetA, hc, hd.conePT_eq_one_of_forall _ fun a b n =>
        Or.inl (three_lt_abs_neg_six_add a), mul_one])
    (by
      rw [Int.cast_one, mul_one, ← hL']
      congr 1
      refine Prod.ext ?_ ?_
      · simp [period]
      · simp only [period, Prod.snd_add]
        push_cast
        ring)
  rw [key, zpow_one]

end Crossing

end Clasper.TorusY

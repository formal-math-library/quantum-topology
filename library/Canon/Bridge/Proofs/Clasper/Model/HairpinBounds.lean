/-
Bounds of the polar curves of hairpins in star charts.
-/
import Canon.Bridge.Proofs.Clasper.Model.HairpinTarget
import Canon.Bridge.Proofs.Clasper.Polar.Signs

/-!
# The polar curves of hairpins lie where the isotopy of cores can carry them

Near the band the polar curve of a hairpin is the standard core, everywhere it is within the
bounds of `Clasper.Polar.exists_polarIsotopy`, and at a node its turned copies are separated as
those of the auxiliary height.

## Main results

* `Clasper.ModelBridge.hairpin_radius_band`, `Clasper.ModelBridge.hairpin_radius_bounds`,
  `Clasper.ModelBridge.hairpin_node_sep`.
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (Constituent nodeTurn hairpinProfile profile_eq_of_le half_le_profile
  profile_le_one neg_three_half_le_of_mem)

/-- A point at most slightly outside the circle of the core is within the bound of the radius. -/
theorem le_radiusBound_of_sq {φ R : ℝ} (h : R ^ 2 - 2 * cos φ * R + 1 ≤ 401 / 100) :
    R ≤ Polar.radiusBound φ := by
  refine le_max_of_le_left ?_
  by_contra hR
  rw [not_le] at hR
  have hc := Polar.coreRadius_sq φ
  have hs : 8 / 5 ≤ Polar.coreRadius φ - cos φ := by
    rw [Polar.coreRadius, add_sub_cancel_left]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (cos φ)])
  nlinarith [mul_pos (sub_pos.2 hR) (show 0 < R + Polar.coreRadius φ - 2 * cos φ by linarith)]

/-- Behind the middle the squeezed coordinates of the hairpin are within the disc that the
auxiliary stage allows. -/
theorem back_quad_le {a b : ℝ} (ha : a < -1 / 2) (h : b ^ 2 = hairpinProfile a) :
    squeeze a ^ 2 + |squeeze a| * |b| + b ^ 2 ≤ 232 / 100 := by
  have hA := abs_lt.1 (abs_squeeze_lt a)
  have hneg : squeeze a ≤ -1 / 2 := by
    have := strictMono_squeeze.monotone ha.le
    rwa [squeeze_eq_self (by norm_num : |(-1 : ℝ) / 2| ≤ 1)] at this
  have hn := abs_nonneg b
  rw [abs_of_neg (by linarith : squeeze a < 0), ← sq_abs b]
  rw [← sq_abs b] at h
  rcases le_or_gt a (-1) with h1 | h1
  · rw [profile_eq_of_le h1] at h
    have hb : |b| ≤ 708 / 1000 := by nlinarith
    nlinarith [mul_le_mul (show -squeeze a ≤ 101 / 100 by linarith) hb hn (by norm_num)]
  have e : squeeze a = a := squeeze_eq_self (abs_le.2 ⟨h1.le, by linarith⟩)
  rw [e]
  rcases le_or_gt a (-3 / 4) with h3 | h3
  · have hq := h ▸ profile_le_quad h1 h3
    nlinarith [sq_nonneg (|b| - 83 / 100)]
  · have hb := h ▸ profile_le_one a
    have hb1 : |b| ≤ 1 := by nlinarith
    nlinarith [mul_le_mul (show -a ≤ 3 / 4 by linarith) hb1 hn (by norm_num),
      mul_le_mul (show -a ≤ 3 / 4 by linarith) (show -a ≤ 3 / 4 by linarith) (by linarith)
          (by norm_num)]

variable {arm : V → ℝ × ℂ} {k m : ℝ}

/-- Behind the middle, and where it passes the next arm, the loop keeps away from the middle and
within the disc that the bound of the radius contains. -/
theorem IsPlaneShape.norm_loop_back (h : IsPlaneShape arm k m) {t R : ℝ} (hR : 0 < R)
    (hp : loopA t < -1 / 2 ∨ loopA t < 0 ∧ 0 < loopB t)
    (hn : (loop arm t).2.re ^ 2 + (loop arm t).2.im ^ 2 = R ^ 2) :
    1 / 2 < R ∧ R ≤ 219 / 100 := by
  have hbs := breadth_sq
  have hk := h.one_le
  have ha : loopA t < 0 := by rcases hp with hp | hp <;> linarith [hp]
  obtain ⟨c, hc0, hc1, hfree, hmin, ec⟩ := h.loop_centre (t := t) (by linarith)
  rw [ec] at hn
  simp only at hn
  have hb := loopB_sq.1 (by linarith : loopA t ≤ 6)
  have hB1 := abs_loopB_le t
  obtain ⟨m0, m1⟩ := h.mem_Icc
  set A := squeeze (loopA t) with hAdef
  set C := c * loopB t with hC
  have hA := abs_lt.1 (abs_squeeze_lt (loopA t))
  have hCle : |C| ≤ |loopB t| := by
    rw [hC, abs_mul, abs_of_pos hc0]
    exact mul_le_of_le_one_left (abs_nonneg _) hc1
  have hmB : |m * C| ≤ |C| / 2 := by
    rw [abs_mul, abs_of_nonneg m0]
    nlinarith [abs_nonneg C]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (1 / 5) (C ^ 2) with hB | hB
    · nlinarith [sq_nonneg (k * (A - m * C))]
    · have hC2 : |C| < 9 / 20 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
      have eC : C = loopB t := by
        rcases le_or_gt (loopB t) 0 with hb0 | hb0
        · rw [hC, hfree (.inr hb0), one_mul]
        · refine le_antisymm (mul_le_of_le_one_left hb0.le hc1) ?_
          rcases min_le_iff.1 hmin with h' | h'
          · exact h'
          · nlinarith [(abs_lt.1 hC2).2]
      have ha : loopA t < -1 := by
        by_contra ha
        rw [eC, hb] at hB
        linarith [half_le_profile (not_lt.1 ha)]
      have : A < -1 := by
        have := strictMono_squeeze ha
        rwa [squeeze_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)] at this
      have hneg : A - m * C ≤ -3 / 4 := by linarith [(abs_le.1 hmB).1]
      have : k * (A - m * C) ≤ -3 / 4 := by nlinarith
      nlinarith [sq_nonneg (breadth * C)]
  · have hq : A ^ 2 + |A| * |C| + C ^ 2 ≤ 232 / 100 := by
      rcases lt_or_ge (loopA t) (-1 / 2) with h0 | h0
      · have := back_quad_le h0 hb
        rw [← hAdef] at this
        linarith [sq_le_sq.2 hCle, mul_le_mul_of_nonneg_left hCle (abs_nonneg A)]
      · have e : A = loopA t := squeeze_eq_self (abs_le.2 ⟨by linarith, by linarith⟩)
        have hA2 : |A| ≤ 1 / 2 := by rw [e, abs_le]; constructor <;> linarith
        have hC1 := hCle.trans hB1
        have h4 : A ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (hA2.trans (le_abs_self _))
        linarith [mul_le_mul hA2 hC1 (abs_nonneg C) (by norm_num),
            (sq_le_one_iff_abs_le_one C).2 hC1]
    have hd : (A - m * C) ^ 2 ≤ (|A| + |C| / 2) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;>
        linarith [(abs_le.1 hmB).1, (abs_le.1 hmB).2, le_abs_self A, neg_abs_le A]
    have hk2 : k ^ 2 ≤ 4 / 3 * breadth ^ 2 := by
      rw [← reach_sq]; exact pow_le_pow_left₀ h.pos.le h.le_reach 2
    have : R ^ 2 ≤ (219 / 100) ^ 2 := by
      rw [← hn, mul_pow, mul_pow]
      have := mul_le_mul hk2 hd (sq_nonneg _) (by positivity)
      nlinarith [sq_abs A, sq_abs C]
    exact (pow_le_pow_iff_left₀ hR.le (by norm_num) two_ne_zero).1 this

/-- The loop keeps away from the middle and within the bound of the radius. -/
theorem IsPlaneShape.norm_loop (h : IsPlaneShape arm k m) {t φ R : ℝ} (hR : 0 < R)
    (e : (loop arm t).2 = (R : ℂ) * Complex.exp (φ * Complex.I)) :
    1 / 2 < R ∧ R ≤ Polar.radiusBound φ := by
  have hre : (loop arm t).2.re = R * cos φ := by simp [e, Complex.exp_ofReal_mul_I_re]
  have him : (loop arm t).2.im = R * sin φ := by simp [e, Complex.exp_ofReal_mul_I_im]
  have hn : (loop arm t).2.re ^ 2 + (loop arm t).2.im ^ 2 = R ^ 2 := by
    rw [hre, him]; linear_combination R ^ 2 * Real.sin_sq_add_cos_sq φ
  have hbs := breadth_sq
  have hk := h.one_le
  by_cases hp : loopA t < -1 / 2 ∨ loopA t < 0 ∧ 0 < loopB t
  · exact (h.norm_loop_back hR hp hn).imp_right le_max_of_le_right
  push Not at hp
  obtain ⟨h0, hpull⟩ : -1 / 2 ≤ loopA t ∧ (0 ≤ loopA t ∨ loopB t ≤ 0) :=
    ⟨hp.1, (lt_or_ge (loopA t) 0).elim (fun h' => .inr (hp.2 h')) .inl⟩
  rcases lt_or_ge (loopA t) (79 / 8) with h1 | h1
  · obtain ⟨f1, f2, f3, f4, -, -⟩ := h.loop_front h0 h1 hpull
    refine ⟨by nlinarith only [hn, f3, hR, sq_nonneg (loop arm t).2.re], ?_⟩
    rcases le_or_gt (loop arm t).2.re 0 with hz | hz
    · refine le_max_of_le_right
        ((pow_le_pow_iff_left₀ hR.le (by norm_num) two_ne_zero).1 ?_)
      nlinarith
    · refine le_radiusBound_of_sq ?_
      rcases le_or_gt (loop arm t).2.re 1 with h1' | h1'
      · nlinarith
      · nlinarith
  · obtain ⟨g1, g2, -, -⟩ := h.loop_far h1
    have : R ^ 2 - 2 * cos φ * R + 1 = 4 := by
      have : ‖(loop arm t).2 - 1‖ ^ 2 = 4 := by rw [g1]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simp at this
      linear_combination this - hn + 2 * hre
    exact ⟨by nlinarith, le_radiusBound_of_sq (by linarith)⟩

/-- In the directions near the band the loop is the standard core. -/
theorem IsPlaneShape.loop_band (h : IsPlaneShape arm k m) {t φ R : ℝ} (hR : 0 < R)
    (hc : 9 / 10 ≤ cos φ) (e : (loop arm t).2 = (R : ℂ) * Complex.exp (φ * Complex.I)) :
    R = Polar.coreRadius φ ∧ (loop arm t).1 = Polar.coreHeight φ := by
  have hre : (loop arm t).2.re = R * cos φ := by simp [e, Complex.exp_ofReal_mul_I_re]
  have him : (loop arm t).2.im = R * sin φ := by simp [e, Complex.exp_ofReal_mul_I_im]
  have hpos : 0 < (loop arm t).2.re := by rw [hre]; positivity
  have hsc : 81 * (loop arm t).2.im ^ 2 ≤ 19 * (loop arm t).2.re ^ 2 := by
    rw [hre, him]
    nlinarith [mul_nonneg (sq_nonneg R) (show 0 ≤ 19 * cos φ ^ 2 - 81 * sin φ ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq φ])]
  by_cases hp : loopA t < -1 / 2 ∨ loopA t < 0 ∧ 0 < loopB t
  · exact absurd (h.loop_back hp) hpos.not_gt
  push Not at hp
  rcases lt_or_ge (loopA t) (79 / 8) with h1 | h1
  · obtain ⟨-, f2, f3, -, -, -⟩ := h.loop_front hp.1 h1
      ((lt_or_ge (loopA t) 0).elim (fun h' => .inr (hp.2 h')) .inl)
    nlinarith
  obtain ⟨g1, -, -, g4⟩ := h.loop_far h1
  have hRc : R = Polar.coreRadius φ := by
    have hn := Polar.norm_eq_coreRadius_arg g1
    rw [e, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hR.le] at hn
    rw [hn]
    exact Polar.periodic_eq Polar.periodic_coreRadius (Polar.exp_arg_polarPoint hR)
  exact ⟨hRc, by rw [g4, e, hRc, Polar.coreHeight]⟩

/-- The loop keeps to the heights less than `1` in absolute value. -/
theorem abs_loop_height_lt (c : Constituent) (t : ℝ) : |(loop (kindMap c) t).1| < 1 := by
  obtain ⟨h1, h2⟩ := loopA_bounds t
  have harm := isArmMap_kindMap c
  rcases le_or_gt (loopA t) 5 with h | h
  · have hb := abs_le.1 (abs_loopB_le t)
    have hp : planePoint (loopA t) (loopB t) ∈ c.region := by
      have hs : planePoint (loopA t) (loopB t) ∈ Canon.Clasper.slab := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp [planePoint] <;> linarith
      cases c
      · refine mem_iUnion.2 ⟨0, _, hs, ?_⟩
        ext i; simp [nodeTurn]
      · exact ⟨hs, by simpa [planePoint, loopParam] using (loopParam_mem t).2.2.1.le⟩
      · exact hs
    rw [loop, planeArm_eq_arm harm (by linarith) (loopB_lt t)]
    have hm := mapsTo_kindMap c (region_subset_kindNhd c hp)
    cases c
    · rcases hm with hm | hm
      · exact hm.1
      · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hm
        rw [← e]; exact hq.1
    · exact hm.1.elim (fun h => h.1) fun h => h.1
    · exact hm.elim (fun h => h.1) fun h => h.1
  rcases lt_or_ge (loopA t) (79 / 8) with h3 | h3
  · rw [loop, planeArm_eq_edge harm (by linarith) (loopB_lt t), planeChart_apply]
    exact (halfStages_bounds (by simp [planePoint]; linarith)
        (by simp [planePoint]; linarith)).2.2.2
  · obtain ⟨_, _, hS⟩ := exists_isPlaneShape c
    rw [(hS.loop_far h3).2.2.2]
    exact (Polar.abs_coreSurface_le _).trans_lt (by norm_num)

/-- **Near the band the polar curve is the standard core.** -/
theorem hairpin_radius_band (c : Constituent) (φ : ℝ) (hc : 9 / 10 ≤ cos φ) :
    hairpinRadius c φ = Polar.coreRadius φ ∧ hairpinHeight c φ 0 = Polar.coreHeight φ := by
  obtain ⟨t, ht⟩ := exists_loop_eq_polarPoint c φ
  obtain ⟨_, _, hS⟩ := exists_isPlaneShape c
  obtain ⟨e1, e2⟩ := hS.loop_band (hairpinRadius_pos c φ) hc (congrArg Prod.snd ht)
  exact ⟨e1, by rw [← e2, ht]; rfl⟩

/-- **The bounds of the polar curve.** -/
theorem hairpin_radius_bounds (c : Constituent) (φ : ℝ) :
    1 / 2 < hairpinRadius c φ ∧ hairpinRadius c φ ≤ Polar.radiusBound φ ∧
      |hairpinHeight c φ 0| < 1 := by
  obtain ⟨t, ht⟩ := exists_loop_eq_polarPoint c φ
  obtain ⟨_, _, hS⟩ := exists_isPlaneShape c
  obtain ⟨e1, e2⟩ := hS.norm_loop (hairpinRadius_pos c φ) (congrArg Prod.snd ht)
  exact ⟨e1, e2, by simpa [ht, Polar.polarPoint] using abs_loop_height_lt c t⟩

/-! ### At a node -/

/-- The possible positions `(A, B)` of a point of the loop at a node in the squeezed coordinates:
behind the middle, on one of the two lines, pulled off the second line where that passes the next
arm, or on the arm. -/
def IsNodePoint (A B : ℝ) : Prop :=
  |B| ≤ 1 ∧
    ((A < -1 / 2 ∧ -101 / 100 < A ∧ (A ≤ -1 → B ^ 2 ≤ 1 / 2) ∧ (-1 ≤ A → 1 / 2 ≤ |B|)) ∨
      ((|B| = 1 ∨ A < 0 ∧ 1 + A / 2 ≤ B) ∧ -1 / 2 ≤ A) ∨ 89 / 50 ≤ A - B / 2)

/-- The point of the polar curve at a node in the squeezed coordinates `(A, B)`, and its
height short of the arm, up to what the pull adds where it passes an arm. -/
theorem hairpin_node_point (φ : ℝ) :
    ∃ L A B : ℝ, 0 < L ∧ hairpinRadius .node φ = breadth * L ∧
      A = L * (√3 / 2 * cos φ + sin φ / 2) ∧ B = L * sin φ ∧ IsNodePoint A B ∧
      (A - B / 2 < 141 / 100 → ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 2 ∧
        hairpinHeight .node φ 0 = (A + B + δ) / 100 ∧
          (A - B / 2 ≤ 1 ∧ B - A / 2 < 1 → δ = 0)) := by
  obtain ⟨t, ht⟩ := exists_loop_eq_polarPoint .node φ
  change loop nodeMap t = _ at ht
  have hS := isPlaneShape_nodeMap
  have hb0 : (0 : ℝ) < breadth := by norm_num [breadth]
  have hr0 := reach_pos
  set z := (loop nodeMap t).2 with hz
  have hre : z.re = hairpinRadius .node φ * cos φ := by
    simp [hz, ht, Polar.polarPoint, Complex.exp_ofReal_mul_I_re]
  have him : z.im = hairpinRadius .node φ * sin φ := by
    simp [hz, ht, Polar.polarPoint, Complex.exp_ofReal_mul_I_im]
  set L := hairpinRadius .node φ / breadth with hL
  set A := z.re / reach + z.im / breadth / 2 with hA
  set B := z.im / breadth with hB
  have hBle : |B| ≤ 1 := by
    rw [hB, abs_div, abs_of_pos hb0, div_le_one hb0]
    exact abs_le_of_sq_le_sq (hS.im_sq_le t) hb0.le
  have hh : z.re < reach * (141 / 100) → ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 2 ∧
      hairpinHeight .node φ 0 = (A + B + δ) / 100 ∧
        (A - B / 2 ≤ 1 ∧ B - A / 2 < 1 → δ = 0) := fun hlt => by
    obtain ⟨δ, d0, d1, dh, dz⟩ := nodeLoop_height hlt
    refine ⟨δ, d0, d1, ?_, fun ⟨u, v⟩ => dz ⟨?_, ?_⟩⟩
    · rw [congrArg Prod.fst ht] at dh
      rw [show hairpinHeight .node φ 0 = _ from dh, hA, hB, ← hz]
      ring
    · rw [hA, hB, add_sub_cancel_right, div_le_one hr0] at u
      exact u
    · rw [← hz, hA] at *
      have : z.re / (2 * reach) = z.re / reach / 2 := by ring
      rw [hB] at v
      linarith
  refine ⟨L, A, B, div_pos (hairpinRadius_pos _ _) hb0, by rw [hL]; field_simp, ?_,
    by rw [hB, him, hL]; ring, ⟨hBle, ?_⟩, fun hlt => hh ?_⟩
  · have h3 : √3 ≠ 0 := by positivity
    rw [hA, hB, hre, him, hL, reach]
    field_simp
  · rcases lt_or_ge (loopA t) (-1 / 2) with h0 | h0
    · obtain ⟨c, hc0, hc1, hfree, hmin, e⟩ :=
        hS.loop_centre (by linarith : loopA t < 1 / 2)
      rw [← hz] at e
      have eB : B = c * loopB t := by rw [hB, e]; field_simp
      have eA : A = squeeze (loopA t) := by
        rw [hA, eB, e]; field_simp; ring
      have hA1 := abs_lt.1 (abs_squeeze_lt (loopA t))
      have hb := loopB_sq.1 (by linarith : loopA t ≤ 6)
      refine .inl ⟨?_, by rw [eA]; linarith, fun hle => ?_, fun hge => ?_⟩
      · have := strictMono_squeeze h0
        rw [squeeze_eq_self (by norm_num : |(-1 : ℝ) / 2| ≤ 1)] at this
        linarith
      · have : loopA t ≤ -1 := by
          by_contra hc
          have := strictMono_squeeze (not_le.1 hc)
          rw [squeeze_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)] at this
          linarith
        have hb2 : B ^ 2 ≤ loopB t ^ 2 := sq_le_sq.2 <| by
          rw [eB, abs_mul, abs_of_pos hc0]
          exact mul_le_of_le_one_left (abs_nonneg _) hc1
        rw [hb, profile_eq_of_le this] at hb2
        linarith
      · have : -1 ≤ loopA t := by
          by_contra hc
          have := strictMono_squeeze (not_le.1 hc)
          rw [squeeze_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)] at this
          linarith
        have hb' : (1 : ℝ) / 2 ≤ |loopB t| := by
          nlinarith [hb ▸ half_le_profile this, sq_abs (loopB t), abs_nonneg (loopB t)]
        rcases le_or_gt (loopB t) 0 with hb0 | hb0
        · rwa [eB, hfree (.inr hb0), one_mul]
        · rw [eB, abs_of_pos (mul_pos hc0 hb0)]
          rw [abs_of_pos hb0] at hb'
          rw [← eA] at hmin
          exact (le_min hb' (by linarith)).trans hmin
    have hfar : 513 / 200 ≤ z.re → 89 / 50 ≤ A - B / 2 := fun hre' => by
      rw [hA, hB, add_sub_cancel_right, le_div_iff₀ hr0]
      linarith [reach_bounds.2]
    by_cases hp : loopA t < 0 ∧ 0 < loopB t
    · obtain ⟨c, hc0, hc1, -, hmin, e⟩ := hS.loop_centre (t := t) (by linarith [hp.1])
      rw [← hz] at e
      have eB : B = c * loopB t := by rw [hB, e]; field_simp
      have eA : A = squeeze (loopA t) := by
        rw [hA, eB, e]; field_simp; ring
      have es : squeeze (loopA t) = loopA t :=
        squeeze_eq_self (abs_le.2 ⟨by linarith, by linarith [hp.1]⟩)
      have hb1 : loopB t = 1 := by
        rcases sq_eq_one_iff.1 (loopB_sq_eq_one h0 (by linarith [hp.1])) with e' | e'
        · exact e'
        · linarith [hp.2]
      refine .inr (.inl ⟨.inr ⟨?_, ?_⟩, ?_⟩)
      · rw [eA, es]; exact hp.1
      · rw [hb1] at hmin
        rw [eB, hb1]
        rw [← eA] at hmin
        exact le_trans (le_min (by rw [eA, es]; linarith [hp.1]) (by linarith)) hmin
      · rw [eA, es]; exact h0
    have hpull : 0 ≤ loopA t ∨ loopB t ≤ 0 := by
      rcases not_and_or.1 hp with h' | h' <;> [exact .inl (not_lt.1 h'); exact .inr (not_lt.1 h')]
    rcases lt_or_ge (loopA t) (79 / 8) with h1 | h1
    · obtain ⟨-, -, -, -, f5, -⟩ := hS.loop_front h0 h1 hpull
      rcases lt_or_ge z.re (513 / 200) with hlt | hge
      · refine .inr (.inl ⟨.inl ?_, ?_⟩)
        · have hb2 := f5 hlt
          rw [← hz] at hb2
          rw [hB, abs_div, abs_of_pos hb0, div_eq_one_iff_eq hb0.ne']
          exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 hb2).trans (abs_of_pos hb0)
        · rcases lt_or_ge (loopA t) (1 / 2) with hc | hc
          · have eA : A = squeeze (loopA t) := by
              obtain ⟨c, -, -, hfree, -, e⟩ := hS.loop_centre hc
              rw [hA, hB, hz, e, hfree hpull]; field_simp; ring
            have := strictMono_squeeze.monotone h0
            rw [squeeze_eq_self (by norm_num : |(-1 : ℝ) / 2| ≤ 1)] at this
            linarith
          rcases lt_or_ge (loopA t) 4 with h4 | h4
          · have hre' : z.re = reach * nodeU (sideAlong (loopA t) (loopB t)) := by
              rw [hz, loop, planeArm_eq_arm isArmMap_nodeMap (by linarith) (loopB_lt t),
                nodeMap_plane_side (by linarith) (loopB_lt t)]
            have hs : 0 ≤ sideAlong (loopA t) (loopB t) := by
              have hst := strictMono_stretch.monotone hc
              rw [stretch_eq_squeeze (by norm_num : (1 : ℝ) / 2 ≤ 103 / 50),
                squeeze_eq_self (by norm_num : |(1 : ℝ) / 2| ≤ 1)] at hst
              obtain ⟨hl, hu⟩ := abs_le.1 (abs_loopB_le t)
              have hramp : 0 ≤ ramp (stretch (loopA t)) := step_nonneg
              rw [sideAlong, squeeze_eq_self (abs_loopB_le t)]
              nlinarith
            have hU := strictMono_nodeU.monotone hs
            rw [nodeU_eq_self (by norm_num : (0 : ℝ) ≤ 213 / 200)] at hU
            rw [hA, hre', mul_div_cancel_left₀ _ hr0.ne']
            linarith [(abs_le.1 hBle).1]
          · have := (hS.loop_front h0 h1 hpull).2.2.2.2.2 h4
            rw [← hz] at this
            have : 0 ≤ z.re / reach := div_nonneg (by linarith) hr0.le
            linarith [(abs_le.1 hBle).1]
      · exact .inr (.inr (hfar hge))
    · exact .inr (.inr (hfar (hS.loop_far h1).2.1))
  · rw [hA, hB, add_sub_cancel_right, div_lt_iff₀ hr0] at hlt
    linarith

/-- The sign of the auxiliary difference, from that of the cosine of the shifted angle. -/
theorem auxHeight_sub_eq (φ : ℝ) :
    Polar.auxHeight φ - Polar.auxHeight (φ - 2 * π / 3) =
      6 / 35 * (1 / 3 - Polar.auxCos φ) * (Polar.auxCos φ + 3 / 2) := by
  rw [Polar.auxHeight_sub]; ring

/-- Where the auxiliary difference vanishes the node point of the second direction is farther. -/
theorem node_lt_of_auxCos {φ L A B L' A' B' : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hc : Polar.auxCos φ = 1 / 3) (hA : A = L * (√3 / 2 * cos φ + sin φ / 2))
    (hB : B = L * sin φ) (hA' : A' = L' * (sin φ - (√3 / 2 * cos φ + sin φ / 2)))
    (hB' : B' = -(L' * (√3 / 2 * cos φ + sin φ / 2))) (hp : IsNodePoint A B)
    (hp' : IsNodePoint A' B') : L < L' := by
  obtain ⟨hBle, hcase⟩ := hp
  obtain ⟨-, hcase'⟩ := hp'
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hs : sin φ = 1 + 2 * √2 * cos φ := by rw [Polar.auxCos] at hc; linarith
  have hq : cos φ * (9 * cos φ + 4 * √2) = 0 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hs] at hsc
    linear_combination hsc - 4 * cos φ ^ 2 * h2
  rcases mul_eq_zero.1 hq with h' | h'
  · have es : sin φ = 1 := by rw [hs, h']; ring
    have eA : A' = L' / 2 := by rw [hA', es, h']; ring
    have eB : B' = -(L' / 2) := by rw [hB', es, h']; ring
    have eBL : B = L := by rw [hB, es, mul_one]
    by_contra hle
    have hL1 : L' ≤ 1 := by linarith [(abs_le.1 hBle).2]
    rcases hcase' with ⟨ha, -⟩ | ⟨hb, -⟩ | hf
    · linarith
    · rcases hb with hb | ⟨hb, -⟩
      · rw [eB, abs_neg, abs_of_pos (by positivity)] at hb; linarith
      · linarith
    · linarith
  have ec : cos φ = -(4 * √2 / 9) := by linarith
  have es : sin φ = -7 / 9 := by rw [hs, ec]; linear_combination (-8 / 9 : ℝ) * h2
  set q := 2 * (√3 * √2) / 9 + 7 / 18 with hq'
  have eP : √3 / 2 * cos φ + sin φ / 2 = -q := by rw [ec, es, hq']; ring
  obtain ⟨hq1, hq2⟩ : (93 : ℝ) / 100 < q ∧ q < 94 / 100 := by
    have : (√3 * √2) ^ 2 = 6 := by rw [mul_pow, h3, h2]; norm_num
    have hn : 0 ≤ √3 * √2 := by positivity
    constructor <;> nlinarith
  rw [eP] at hA hA' hB'
  rw [es] at hA' hB
  rw [mul_neg, neg_neg] at hB'
  have hLq : L' * q = 1 := by
    rcases hcase' with ⟨ha, -⟩ | ⟨hb, -⟩ | hf
    · nlinarith
    · rcases hb with hb | ⟨hb, -⟩
      · rwa [hB', abs_of_pos (mul_pos hL' (by linarith))] at hb
      · nlinarith
    · nlinarith only [hf, hA', hB', hL', hq1, hq2]
  suffices L * q < 1 by nlinarith only [this, hLq, hq1]
  by_contra hle
  rw [not_lt] at hle
  rcases hcase with ⟨-, -, hb, -⟩ | ⟨-, ha⟩ | hf
  · have := hb (by linarith only [hA, hle])
    rw [hB] at this
    have hL' : 1 ≤ L := by nlinarith only [hle, hq2, hL]
    nlinarith only [this, hL']
  · linarith only [hA, hle, ha]
  · nlinarith only [hf, hA, hB, hle, hq1, hq2, hL]

/-- The crossings of the node loop with its turned copy. -/
theorem node_crossing {A B : ℝ} (hp : IsNodePoint A B) (hp' : IsNodePoint (B - A) (-A)) :
    A - B / 2 < 141 / 100 ∧ B - A - -A / 2 < 141 / 100 ∧
      ((0 < A ∧ ((A < 1 / 100 ∧ B = -1) ∨ (A = 1 ∧ B = 1))) ∨ (A = -1 ∧ B ^ 2 ≤ 1 / 2)) := by
  obtain ⟨hBle, hcase⟩ := hp
  obtain ⟨hAle, hcase'⟩ := hp'
  obtain ⟨hBl, hBu⟩ := abs_le.1 hBle
  rw [abs_neg] at hAle
  obtain ⟨hAl, hAu⟩ := abs_le.1 hAle
  rcases lt_trichotomy A 0 with hneg | h0 | hpos
  · rcases hcase with ⟨ha, -, hb1, -⟩ | ⟨hb, ha⟩ | hf
    · have hA1 : A = -1 := by
        rcases hcase' with ⟨ha', -⟩ | ⟨hb', -⟩ | hf'
        · linarith
        · rcases hb' with hb' | ⟨-, hb'⟩
          · rw [abs_neg, abs_of_neg hneg] at hb'; linarith
          · linarith
        · linarith
      have hB2 := hb1 hA1.le
      have : B ≤ 71 / 100 := by nlinarith
      exact ⟨by linarith, by linarith, .inr ⟨hA1, hB2⟩⟩
    · exfalso
      rcases hcase' with ⟨ha', -, -, hge⟩ | ⟨hb', -⟩ | hf'
      · rcases hb with hb | ⟨-, hb⟩
        · rcases (abs_eq zero_le_one).1 hb with e | e
          · linarith
          · have := hge (by linarith)
            rw [abs_neg, abs_of_neg hneg] at this
            linarith
        · linarith
      · rcases hb' with hb' | ⟨-, hb'⟩
        · rw [abs_neg, abs_of_neg hneg] at hb'; linarith
        · linarith
      · rcases hb with hb | ⟨-, hb⟩
        · linarith [(abs_le.1 hBle).1]
        · linarith
    · linarith
  · exfalso
    subst h0
    rcases hcase' with ⟨ha', -, -, hge⟩ | ⟨hb', -⟩ | hf'
    · have := hge (by linarith)
      norm_num at this
    · rcases hb' with hb' | ⟨-, hb'⟩
      · norm_num at hb'
      · linarith
    · linarith
  · rcases hcase with ⟨ha, -⟩ | ⟨hb, -⟩ | hf
    · linarith
    · replace hb : |B| = 1 := hb.resolve_right fun h' => by linarith [h'.1]
      rcases (abs_eq zero_le_one).1 hb with e | e
      · have hA1 : A = 1 := by
          rcases hcase' with ⟨ha', -⟩ | ⟨hb', -⟩ | hf'
          · linarith
          · rcases hb' with hb' | ⟨-, hb'⟩
            · rwa [abs_neg, abs_of_pos hpos] at hb'
            · linarith
          · linarith
        exact ⟨by linarith, by linarith, .inl ⟨hpos, .inr ⟨hA1, e⟩⟩⟩
      · have hA1 : A < 1 / 100 := by
          rcases hcase' with ⟨-, hl, -⟩ | ⟨-, hl⟩ | hf' <;> linarith
        exact ⟨by linarith, by linarith, .inl ⟨hpos, .inl ⟨hA1, e⟩⟩⟩
    · linarith

/-- The sign of the cosine of the shifted angle at a crossing behind the middle. -/
theorem crossing_sign_of_neg {B N : ℝ} (hB : B ^ 2 ≤ 1 / 2)
    (hN : N ^ 2 = 4 * (1 + B + B ^ 2)) : N < -(2 * √2) * (2 * (-1) - B) + √3 * B := by
  have hB' : B ^ 2 ≤ ((71 : ℝ) / 100) ^ 2 := hB.trans (by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_le_of_sq_le_sq hB' (by norm_num))
  have hs2 : (141 : ℝ) / 100 < √2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt two_pos.le]
  have hs3 : √3 < (174 : ℝ) / 100 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hs3' : (173 : ℝ) / 100 < √3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hlo : 282 / 100 * (2 + B) ≤ -(2 * √2) * (2 * (-1) - B) := by
    linarith [mul_nonneg (show 0 ≤ 2 * √2 - 282 / 100 by linarith) (show 0 ≤ 2 + B by linarith)]
  rcases le_or_gt 0 B with h | h
  · have : 0 ≤ √3 * B := mul_nonneg (Real.sqrt_nonneg 3) h
    have : N < 282 / 100 * (2 + B) := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
    linarith
  · have : 174 / 100 * B ≤ √3 * B := mul_le_mul_of_nonpos_right hs3.le h.le
    have : N < 282 / 100 * (2 + B) + 174 / 100 * B :=
      lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
    linarith

/-- **At a node the turned polar curves are separated.** -/
theorem hairpin_node_sep (φ : ℝ) :
    (Polar.auxHeight φ = Polar.auxHeight (φ - 2 * π / 3) →
      hairpinRadius .node φ < hairpinRadius .node (φ - 2 * π / 3)) ∧
    (hairpinRadius .node φ = hairpinRadius .node (φ - 2 * π / 3) →
      0 < (Polar.auxHeight φ - Polar.auxHeight (φ - 2 * π / 3)) *
        (hairpinHeight .node φ 0 - hairpinHeight .node (φ - 2 * π / 3) 0)) := by
  obtain ⟨L, A, B, hL, hR, hA, hB, hp, hH⟩ := hairpin_node_point φ
  obtain ⟨L', A', B', hL', hR', hA', hB', hp', hH'⟩ := hairpin_node_point (φ - 2 * π / 3)
  have hb0 : (0 : ℝ) < breadth := by norm_num [breadth]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA'' : A' = L' * (sin φ - (√3 / 2 * cos φ + sin φ / 2)) := by
    rw [hA', Polar.cos_sub_third, Polar.sin_sub_third]
    linear_combination (L' / 4 * sin φ) * h3
  have hB'' : B' = -(L' * (√3 / 2 * cos φ + sin φ / 2)) := by
    rw [hB', Polar.sin_sub_third]; ring
  have hsub := auxHeight_sub_eq φ
  have hcpos : 0 < Polar.auxCos φ + 3 / 2 := by
    nlinarith [Polar.auxCos_sq_add φ, sq_nonneg (Polar.auxSin φ)]
  refine ⟨fun haux => ?_, fun hRR => ?_⟩
  · rw [hR, hR']
    refine mul_lt_mul_of_pos_left (node_lt_of_auxCos hL hL' ?_ hA hB hA'' hB'' hp hp') hb0
    rw [sub_eq_zero.2 haux] at hsub
    rcases mul_eq_zero.1 hsub.symm with h' | h' <;> linarith
  have hLL : L' = L := mul_left_cancel₀ hb0.ne' (by rw [← hR, ← hR', hRR])
  rw [hLL] at hA'' hB''
  have eA' : A' = B - A := by rw [hA'', hA, hB]; ring
  have eB' : B' = -A := by rw [hB'', hA]
  rw [eA', eB'] at hp' hH'
  obtain ⟨g1, g2, hkey⟩ := node_crossing hp hp'
  -- the sign of `3 auxCos - 1`, times the radius
  have haux : √3 * (L * (3 * Polar.auxCos φ - 1)) =
      -(2 * √2) * (2 * A - B) + √3 * B - √3 * L := by
    rw [Polar.auxCos, hA, hB]; ring
  have hLsq : (√3 * L) ^ 2 = 4 * (A ^ 2 - A * B + B ^ 2) := by
    rw [hA, hB]
    linear_combination (L ^ 2 * (1 - cos φ ^ 2)) * h3 - 3 * L ^ 2 * Real.sin_sq_add_cos_sq φ
  have hL3 : 0 < √3 * L := by positivity
  have hs2 : (141 : ℝ) / 100 < √2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt two_pos.le]
  have hs3 : (173 : ℝ) / 100 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs3' : √3 < (174 : ℝ) / 100 := by nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨δ, d0, d1, dh, dz⟩ := hH g1
  obtain ⟨δ', d0', d1', dh', dz'⟩ := hH' g2
  rw [hsub, dh, dh',
    show (A + B + δ) / 100 - (B - A + -A + δ') / 100 = (3 * A + δ - δ') / 100 by ring]
  rcases hkey with ⟨hpos, hB1⟩ | ⟨hA1, hB2⟩
  · have : 3 * Polar.auxCos φ - 1 < 0 := by
      refine neg_of_mul_neg_right ?_ hL.le
      refine neg_of_mul_neg_right ?_ (Real.sqrt_nonneg 3)
      rw [haux]
      rcases hB1 with ⟨-, e⟩ | ⟨e1, e⟩
      · rw [e]; nlinarith only [hpos, hs2, hs3, hL3]
      · rw [e1, e]; nlinarith only [hs2, hs3', hL3]
    -- short of both arms the height is not pulled
    have hδ : δ = 0 ∧ δ' = 0 := by
      rcases hB1 with ⟨e0, e⟩ | ⟨e1, e⟩
      · exact ⟨dz ⟨by linarith only [e0, e], by linarith only [hpos, e]⟩,
          dz' ⟨by linarith only [hpos, e], by linarith only [hpos, e]⟩⟩
      · exact ⟨dz ⟨by linarith only [e1, e], by linarith only [e1, e]⟩,
          dz' ⟨by linarith only [e1, e], by linarith only [e1, e]⟩⟩
    rw [hδ.1, hδ.2]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [this])) hcpos)
      (by linarith only [hpos])
  · subst hA1
    have hlin := crossing_sign_of_neg hB2 (by rw [hLsq]; ring)
    have : 0 < 3 * Polar.auxCos φ - 1 := by
      refine pos_of_mul_pos_right ?_ hL.le
      refine pos_of_mul_pos_right ?_ (Real.sqrt_nonneg 3)
      rw [haux]
      linarith only [hlin]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith only [this])) hcpos)
      (by linarith only [d1, d0'])

end Clasper.ModelBridge

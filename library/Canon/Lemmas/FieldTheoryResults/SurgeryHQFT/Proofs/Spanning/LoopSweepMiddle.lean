/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopSweepInner

/-!
# The fibres about the middle holes

Between two neighbouring loops the region is, in polar coordinates about the centre of the first
hole, a rectangle about one hole.  The rim of the hole is star-shaped about the middle of the
rectangle, so the segments from the middle give the fibres.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.middleFlow`: the fibres.

## Main results

* `FieldTheoryResults.SurgeryHQFT.holeDist_lt`: the rim is star-shaped.
* `FieldTheoryResults.SurgeryHQFT.middleFlow_spec`, `FieldTheoryResults.SurgeryHQFT.exists_middleFlow_eq`: their
  positions, and they cover their part.
-/

open Set SkeinStructure.GraphBasis
open scoped Topology unitInterval

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-! ### Distances to a hole in polar coordinates -/

/-- The squared distance to a centre at distance `d` of the point with the radius `d + u` and the
angle `φ`. -/
def holeDist (d u φ : ℝ) : ℝ := u ^ 2 + 2 * d * (d + u) * (1 - Real.cos φ)

/-- The squared distance in polar coordinates. -/
theorem holeDist_eq (j : ℕ) (u φ : ℝ) :
    holeDist (3 * j) u φ =
      ((polarPoint (3 * j + u) φ).1 - centre j) ^ 2 + (polarPoint (3 * j + u) φ).2 ^ 2 := by
  rw [holeDist, sq_sub_centre_polarPoint]
  ring

/-- **The rim is star-shaped**: along a segment from the middle the distance grows past it. -/
theorem holeDist_lt {d u φ t : ℝ} (hd : 3 ≤ d) (ht : 1 < t) (hpos : 0 < holeDist d u φ)
    (hsmall : holeDist d u φ < 25 / 16) (hu : |t * u| ≤ 3 / 2) (hφ : |t * φ| ≤ Real.pi) :
    holeDist d u φ < holeDist d (t * u) (t * φ) := by
  have hd' : 0 ≤ 2 * d * (d + t * u) := by nlinarith [(abs_le.1 hu).1]
  rcases le_or_gt (Real.pi / 2) |t * φ| with h | h
  · have hc : Real.cos (t * φ) ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    have h9 : 9 ≤ 2 * d * (d + t * u) := by nlinarith [(abs_le.1 hu).1]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 - Real.cos (t * φ) by linarith) hd'
    simp only [holeDist] at hsmall ⊢
    nlinarith [sq_nonneg (t * u)]
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    have ht0 : 0 < t := by linarith
    have hinv : 1 / t ≤ 1 := (div_le_one ht0).2 ht.le
    have hcc := strictConcaveOn_cos_Icc.concaveOn.2
      (show t * φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨h₁.le, h₂.le⟩)
      (show (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (show (0 : ℝ) ≤ 1 / t by positivity) (show (0 : ℝ) ≤ 1 - 1 / t by linarith) (by ring)
    simp only [smul_eq_mul, Real.cos_zero, mul_zero, add_zero, mul_one] at hcc
    rw [show 1 / t * (t * φ) = φ by field_simp] at hcc
    have hk : t * (1 - Real.cos φ) ≤ 1 - Real.cos (t * φ) := by
      have := mul_le_mul_of_nonneg_left hcc ht0.le
      rw [mul_add, mul_sub, mul_one, ← mul_assoc, mul_one_div_cancel ht0.ne', one_mul] at this
      linarith
    have hmain := mul_le_mul_of_nonneg_left hk hd'
    have hk0 : 0 ≤ 1 - Real.cos φ := by linarith [Real.cos_le_one φ]
    have hlin : 0 ≤ d + (t + 1) * u := by
      rcases le_or_gt 0 u with hu0 | hu0
      · nlinarith
      · have : -(3 / 2) ≤ u := by nlinarith [(abs_le.1 hu).1]
        nlinarith [(abs_le.1 hu).1]
    have hgap : 0 < (t + 1) * u ^ 2 + 2 * d * (1 - Real.cos φ) * (d + (t + 1) * u) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · have hk' : 0 < 1 - Real.cos φ := by
          simp only [holeDist] at hpos
          nlinarith
        positivity
      · have : 0 < u ^ 2 := by positivity
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 * d by linarith) hk0) hlin]
    simp only [holeDist]
    nlinarith [mul_pos (show (0 : ℝ) < t - 1 by linarith) hgap]

/-! ### The rim -/

/-- The point of the rim of the hole `j` in a direction, about the centre of the first hole. -/
def rimPoint (g j : ℕ) (z : Circle) : ℂ := ((3 * j : ℝ) : ℂ) + (holeRadius g : ℂ) * z

/-- The offset of the radius of a point of a rim from that of the centre. -/
def rimOffset (g j : ℕ) (z : Circle) : ℝ := ‖rimPoint g j z‖ - 3 * j

/-- The angle of a point of a rim. -/
def rimAngle (g j : ℕ) (z : Circle) : ℝ := Complex.arg (rimPoint g j z)

/-- The share of the segment from the middle that is inside the rim. -/
def rimShare (g j : ℕ) (z : Circle) : ℝ :=
  max (|rimOffset g j z| / (3 / 2)) (|rimAngle g j z| / Real.pi)

/-- A rim lies right of the centre of the first hole. -/
theorem re_rimPoint_pos {g j : ℕ} (hj : 0 < j) (z : Circle) : 0 < (rimPoint g j z).re := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨h2, h3⟩ := holeRadius_mem g
  have h4 := (abs_le.1 (Complex.abs_re_le_norm (z : ℂ))).1
  rw [Circle.norm_coe] at h4
  simp only [rimPoint, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  nlinarith

/-- **The rim**: its equation and bounds in polar coordinates. -/
theorem rim_spec {g j : ℕ} (hj : 0 < j) (z : Circle) :
    holeDist (3 * j) (rimOffset g j z) (rimAngle g j z) = holeSq g ∧
      |rimOffset g j z| ≤ holeRadius g ∧ |rimAngle g j z| < Real.pi / 2 ∧
      0 < rimShare g j z ∧ rimShare g j z < 1 := by
  have hre := re_rimPoint_pos (g := g) hj z
  have heq : polarPoint (3 * j + rimOffset g j z) (rimAngle g j z) =
      planePoint (rimPoint g j z) := by
    rw [rimOffset, add_sub_cancel, polarPoint, rimAngle, Complex.norm_mul_exp_arg_mul_I]
  have hdist : holeDist (3 * j) (rimOffset g j z) (rimAngle g j z) = holeSq g := by
    rw [holeDist_eq, heq, ← sq_holeRadius]
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := Canon.sq_re_add_sq_im z
    simp only [planePoint, rimPoint, centre, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
    linear_combination holeRadius g ^ 2 * hz
  have hoff : |rimOffset g j z| ≤ holeRadius g := by
    have h := abs_norm_sub_norm_le (rimPoint g j z) ((3 * j : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), rimPoint, add_sub_cancel_left,
      norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(holeRadius_mem g).1])] at h
    exact h
  have hang : |rimAngle g j z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  refine ⟨hdist, hoff, hang, ?_, max_lt ?_ ?_⟩
  · by_contra h
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h)
    have hu : rimOffset g j z = 0 :=
      abs_nonpos_iff.1 (by rwa [div_le_iff₀ (by norm_num), zero_mul] at h1)
    have hφ : rimAngle g j z = 0 :=
      abs_nonpos_iff.1 (by rwa [div_le_iff₀ Real.pi_pos, zero_mul] at h2)
    rw [hu, hφ] at hdist
    simp [holeDist] at hdist
    linarith [(holeSq_mem g).1]
  · rw [div_lt_one (by norm_num)]
    linarith [(holeRadius_mem g).2]
  · rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_pos]

/-! ### The fibres -/

/-- The factor along a segment from the middle. -/
def middleScale (g j : ℕ) (z : Circle) (s : I) : ℝ := (1 - (s : ℝ)) + (s : ℝ) / rimShare g j z

/-- A fibre of a middle part. -/
def middleFlow (g j : ℕ) (z : Circle) (s : I) : ℝ × ℝ :=
  polarPoint (3 * j + middleScale g j z s * rimOffset g j z)
    (middleScale g j z s * rimAngle g j z)

/-- The factors along a segment. -/
theorem middleScale_mem {g j : ℕ} (hj : 0 < j) (z : Circle) (s : I) :
    1 ≤ middleScale g j z s ∧ middleScale g j z s * rimShare g j z ≤ 1 ∧
      (middleScale g j z s * rimShare g j z = 1 ↔ (s : ℝ) = 1) ∧
      ((s : ℝ) ≠ 0 → 1 < middleScale g j z s) := by
  obtain ⟨-, -, -, hN, hN'⟩ := rim_spec (g := g) hj z
  obtain ⟨hs₀, hs₁⟩ := s.2
  have hm : middleScale g j z s * rimShare g j z =
      (1 - (s : ℝ)) * rimShare g j z + s := by
    rw [middleScale, add_mul, div_mul_cancel₀ _ hN.ne']
  have h1 : (s : ℝ) ≤ (s : ℝ) / rimShare g j z := le_div_self hs₀ hN hN'.le
  refine ⟨by rw [middleScale]; linarith, by rw [hm]; nlinarith, ?_, fun h => ?_⟩
  · rw [hm]
    constructor
    · intro h
      by_contra hne
      nlinarith [lt_of_le_of_ne hs₁ hne]
    · intro h
      rw [h]; ring
  · have hs : 0 < (s : ℝ) := lt_of_le_of_ne hs₀ (Ne.symm h)
    have : (s : ℝ) < (s : ℝ) / rimShare g j z := by
      rw [lt_div_iff₀ hN]; nlinarith
    rw [middleScale]; linarith

/-- The coordinates along a segment stay in the rectangle. -/
theorem abs_middle_le {g j : ℕ} (hj : 0 < j) (z : Circle) (s : I) :
    |middleScale g j z s * rimOffset g j z| ≤ 3 / 2 ∧
      |middleScale g j z s * rimAngle g j z| ≤ Real.pi ∧
      ((s : ℝ) ≠ 1 → |middleScale g j z s * rimOffset g j z| < 3 / 2 ∧
        |middleScale g j z s * rimAngle g j z| < Real.pi) ∧
      ((s : ℝ) = 1 → |middleScale g j z s * rimOffset g j z| = 3 / 2 ∨
        |middleScale g j z s * rimAngle g j z| = Real.pi) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := middleScale_mem (g := g) hj z s
  have hm : max (|middleScale g j z s * rimOffset g j z| / (3 / 2))
      (|middleScale g j z s * rimAngle g j z| / Real.pi) =
        middleScale g j z s * rimShare g j z := by
    rw [rimShare, mul_max_of_nonneg _ _ (by linarith), abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ middleScale g j z s by linarith), mul_div_assoc, mul_div_assoc]
  have hle := max_le_iff.1 (hm.trans_le h₂)
  refine ⟨(div_le_one (by norm_num)).1 hle.1, (div_le_one Real.pi_pos).1 hle.2, fun hs => ?_,
    fun hs => ?_⟩
  · have hlt := max_lt_iff.1 (hm.trans_lt (lt_of_le_of_ne h₂ fun e => hs (h₃.1 e)))
    exact ⟨(div_lt_one (by norm_num)).1 hlt.1, (div_lt_one Real.pi_pos).1 hlt.2⟩
  · have he := hm.trans (h₃.2 hs)
    rcases max_choice (|middleScale g j z s * rimOffset g j z| / (3 / 2))
      (|middleScale g j z s * rimAngle g j z| / Real.pi) with e | e <;> rw [e] at he
    · exact Or.inl ((div_eq_one_iff_eq (by norm_num)).1 he)
    · exact Or.inr ((div_eq_one_iff_eq Real.pi_ne_zero).1 he)

/-- The fibres of a middle part are continuous. -/
theorem continuous_middleFlow {g j : ℕ} (hj : 0 < j) :
    Continuous fun x : Circle × I => middleFlow g j x.1 x.2 := by
  have hv : Continuous fun x : Circle × I => rimPoint g j x.1 :=
    continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  have hu : Continuous fun x : Circle × I => rimOffset g j x.1 := hv.norm.sub continuous_const
  have hφ : Continuous fun x : Circle × I => rimAngle g j x.1 := continuous_iff_continuousAt.2
    fun x => ContinuousAt.comp (g := Complex.arg) (f := fun y : Circle × I => rimPoint g j y.1)
      (Complex.continuousAt_arg (Or.inl (re_rimPoint_pos hj x.1))) hv.continuousAt
  have hN : Continuous fun x : Circle × I => rimShare g j x.1 :=
    (hu.abs.div_const _).max (hφ.abs.div_const _)
  have hs : Continuous fun x : Circle × I => (x.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun x : Circle × I => middleScale g j x.1 x.2 :=
    (continuous_const.sub hs).add (hs.div hN fun x => (rim_spec hj x.1).2.2.2.1.ne')
  exact continuous_planePoint.comp ((Complex.continuous_ofReal.comp
    (continuous_const.add (ht.mul hu))).mul
      ((Complex.continuous_ofReal.comp (ht.mul hφ)).mul continuous_const).cexp)

/-- Two fibres of a middle part meet only at their ends. -/
theorem middleFlow_inj {g j : ℕ} (hj : 0 < j) {z z' : Circle} {s s' : I} (hs : (s : ℝ) ≠ 1)
    (hs' : (s' : ℝ) ≠ 1) (h : middleFlow g j z s = middleFlow g j z' s') : z = z' ∧ s = s' := by
  have hd : (3 : ℝ) ≤ 3 * j := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  obtain ⟨hD, hb, hc, hN, hN'⟩ := rim_spec (g := g) hj z
  obtain ⟨hD', hb', hc', -, -⟩ := rim_spec (g := g) hj z'
  obtain ⟨ht, -, -, -⟩ := middleScale_mem (g := g) hj z s
  obtain ⟨ht', -, -, -⟩ := middleScale_mem (g := g) hj z' s'
  obtain ⟨a1, a2, a3, -⟩ := abs_middle_le (g := g) hj z s
  obtain ⟨a1', a2', a3', -⟩ := abs_middle_le (g := g) hj z' s'
  obtain ⟨hlt, hlt'⟩ := a3 hs
  obtain ⟨klt, klt'⟩ := a3' hs'
  obtain ⟨hr, hθ⟩ := polarPoint_inj (by linarith [(abs_le.1 a1).1])
    (by linarith [(abs_le.1 a1').1]) ⟨(abs_lt.1 hlt').1, (abs_lt.1 hlt').2.le⟩
    ⟨(abs_lt.1 klt').1, (abs_lt.1 klt').2.le⟩ h
  replace hr := add_left_cancel hr
  set t := middleScale g j z s
  set t' := middleScale g j z' s'
  set u := rimOffset g j z
  set u' := rimOffset g j z'
  set φ := rimAngle g j z
  set φ' := rimAngle g j z'
  have hbound : ∀ {a b : ℝ}, holeDist (3 * j) a b = holeSq g → 0 < holeDist (3 * j) a b ∧
      holeDist (3 * j) a b < 25 / 16 := fun {a b} e => by
    rw [e, ← sq_holeRadius]
    obtain ⟨q₁, q₂⟩ := holeRadius_mem g
    constructor <;> nlinarith
  have key : t = t' := by
    rcases lt_trichotomy t t' with hlt | heq | hgt
    · have e₁ : u = t' / t * u' := by field_simp; linarith
      have e₂ : φ = t' / t * φ' := by field_simp; linarith
      have := holeDist_lt hd ((one_lt_div (by linarith)).2 hlt) (hbound hD').1 (hbound hD').2
        (by rw [← e₁]; linarith [(holeRadius_mem g).2])
        (by rw [← e₂]; linarith [Real.pi_pos])
      rw [← e₁, ← e₂, hD, hD'] at this
      exact absurd this (lt_irrefl _)
    · exact heq
    · have e₁ : u' = t / t' * u := by field_simp; linarith
      have e₂ : φ' = t / t' * φ := by field_simp; linarith
      have := holeDist_lt hd ((one_lt_div (by linarith)).2 hgt) (hbound hD).1 (hbound hD).2
        (by rw [← e₁]; linarith [(holeRadius_mem g).2])
        (by rw [← e₂]; linarith [Real.pi_pos])
      rw [← e₁, ← e₂, hD, hD'] at this
      exact absurd this (lt_irrefl _)
  rw [← key] at hr hθ
  have ht0 : t ≠ 0 := by linarith
  have hu : u = u' := mul_left_cancel₀ ht0 hr
  have hφ : φ = φ' := mul_left_cancel₀ ht0 hθ
  have hv : rimPoint g j z = rimPoint g j z' := by
    rw [← Complex.norm_mul_exp_arg_mul_I (rimPoint g j z),
      ← Complex.norm_mul_exp_arg_mul_I (rimPoint g j z')]
    rw [show ‖rimPoint g j z‖ = ‖rimPoint g j z'‖ by
      simpa only [u, u', rimOffset, sub_left_inj] using hu, show Complex.arg (rimPoint g j z) =
        Complex.arg (rimPoint g j z') from hφ]
  have hz : z = z' := by
    refine Circle.ext (mul_left_cancel₀ ?_ (add_left_cancel hv))
    exact_mod_cast ne_of_gt (zero_lt_one.trans (holeRadius_mem g).1)
  subst hz
  refine ⟨rfl, Subtype.ext ?_⟩
  have h1N : 1 < 1 / rimShare g j z := (one_lt_div hN).2 hN'
  have e : ∀ r : I, middleScale g j z r = 1 + (r : ℝ) * (1 / rimShare g j z - 1) := fun r => by
    rw [middleScale]; ring
  simp only [t, t', e] at key
  exact mul_right_cancel₀ (b := 1 / rimShare g j z - 1) (by linarith) (add_left_cancel key)

/-- **The fibres of a middle part**: their radii, the rim at their starts, the positivity of the
profile after it, and the core at their ends only. -/
theorem middleFlow_spec {g j : ℕ} (hj : 0 < j) (hjg : j < g) (z : Circle) (s : I) :
    |‖planeCoord (middleFlow g j z s)‖ - 3 * j| ≤ 3 / 2 ∧
      ((s : ℝ) ≠ 1 → |‖planeCoord (middleFlow g j z s)‖ - 3 * j| < 3 / 2) ∧
      ((s : ℝ) = 0 → sheetProfile g (middleFlow g j z s) = 0) ∧
      ((s : ℝ) ≠ 0 → 0 < sheetProfile g (middleFlow g j z s)) ∧
      0 ≤ sheetProfile g (middleFlow g j z s) ∧
      (((∃ i < g, ‖planeCoord (middleFlow g j z s)‖ = loopRadius i) ∨
        (‖planeCoord (middleFlow g j z s)‖ ∈ Icc innerRadius (outerRadius g) ∧
          Complex.arg (-planeCoord (middleFlow g j z s)) = 0)) ↔ (s : ℝ) = 1) := by
  obtain ⟨hD, -, hφ2, -, -⟩ := rim_spec (g := g) hj z
  obtain ⟨ht, -, -, ht1⟩ := middleScale_mem (g := g) hj z s
  obtain ⟨hu, hφ, hstrict, hend⟩ := abs_middle_le (g := g) hj z s
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjg' : (j : ℝ) + 1 ≤ g := by exact_mod_cast hjg
  set t := middleScale g j z s
  set u := rimOffset g j z
  set φ := rimAngle g j z
  obtain ⟨hu₁, hu₂⟩ := abs_le.1 hu
  have hr0 : 0 < 3 * (j : ℝ) + t * u := by linarith
  have hn : ‖planeCoord (middleFlow g j z s)‖ = 3 * j + t * u :=
    norm_planeCoord_polarPoint hr0.le _
  have hout : 3 * (j : ℝ) + t * u ≤ outerRadius g := by simp only [outerRadius]; linarith
  have hdisc := sq_lt_discSq_of_le (g := g) hr0.le hout (t * φ)
  rw [← sq_add_sq_polarPoint] at hdisc
  have hfar : ∀ i : ℕ, i ≠ j → holeSq g < ((middleFlow g j z s).1 - centre i) ^ 2 +
      (middleFlow g j z s).2 ^ 2 := fun i hi => by
    refine holeSq_lt_of_far hr0.le _ ?_
    rcases lt_or_gt_of_ne hi with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
  have hown : ((middleFlow g j z s).1 - centre j) ^ 2 + (middleFlow g j z s).2 ^ 2 =
      holeDist (3 * j) (t * u) (t * φ) := (holeDist_eq j _ _).symm
  have hgrow : (s : ℝ) ≠ 0 → holeSq g < holeDist (3 * j) (t * u) (t * φ) := fun hs => by
    rw [← hD]
    refine holeDist_lt (by linarith) (ht1 hs) ?_ ?_ hu hφ <;> rw [hD, ← sq_holeRadius] <;>
      obtain ⟨q₁, q₂⟩ := holeRadius_mem g <;> nlinarith
  have hzero : (s : ℝ) = 0 → holeDist (3 * j) (t * u) (t * φ) = holeSq g := fun hs => by
    rw [show t = 1 by simp [t, middleScale, hs], one_mul, one_mul, hD]
  have hnonneg : 0 ≤ sheetProfile g (middleFlow g j z s) := by
    refine (sheetProfile_nonneg_iff g).2 ⟨hdisc.le, fun i _ => ?_⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [hown]
      rcases eq_or_ne (s : ℝ) 0 with hs | hs
      · exact (hzero hs).ge
      · exact (hgrow hs).le
    · exact (hfar i hi).le
  refine ⟨by rwa [hn, add_sub_cancel_left], fun hs => by
    rw [hn, add_sub_cancel_left]; exact (hstrict hs).1, fun hs => ?_, fun hs => ?_, hnonneg, ?_⟩
  · refine le_antisymm (not_lt.1 fun hp => ?_) hnonneg
    have h := ((sheetProfile_pos_iff g).1 hp).2 j hjg
    rw [hown, hzero hs] at h
    exact lt_irrefl _ h
  · refine (sheetProfile_pos_iff g).2 ⟨hdisc, fun i _ => ?_⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [hown]; exact hgrow hs
    · exact hfar i hi
  · rw [hn, middleFlow, planeCoord_polarPoint, arg_neg_polar_eq_zero_iff hr0 hφ]
    constructor
    · intro h
      by_contra hs
      obtain ⟨h₁, h₂⟩ := hstrict hs
      rcases h with ⟨i, -, he⟩ | ⟨-, he⟩
      · obtain ⟨h₁l, h₁r⟩ := abs_lt.1 h₁
        simp only [loopRadius] at he
        rcases lt_or_ge i j with h | h
        · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith
        · have : (j : ℝ) ≤ i := by exact_mod_cast h
          linarith
      · exact h₂.ne he
    · intro hs
      rcases hend hs with he | he
      · rcases abs_choice (t * u) with e | e <;> rw [e] at he
        · exact Or.inl ⟨j, hjg, by rw [loopRadius]; linarith⟩
        · refine Or.inl ⟨j - 1, by omega, ?_⟩
          rw [loopRadius, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          linarith
      · exact Or.inr ⟨⟨by simp only [innerRadius]; linarith, hout⟩, he⟩

/-- **The fibres cover their middle part.** -/
theorem exists_middleFlow_eq {g j : ℕ} (hj : 0 < j) {q : ℝ × ℝ}
    (hr : |‖planeCoord q‖ - 3 * j| ≤ 3 / 2)
    (hq : holeSq g ≤ (q.1 - centre j) ^ 2 + q.2 ^ 2) : ∃ z s, middleFlow g j z s = q := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set u := ‖planeCoord q‖ - 3 * j with hu
  set φ := Complex.arg (planeCoord q) with hφ
  have hq' : polarPoint (3 * j + u) φ = q := by rw [hu, add_sub_cancel, hφ, polarPoint_arg]
  have hρ := (holeRadius_mem g).1
  have hlast : holeSq g ≤ holeDist (3 * j) ((1 : ℝ) * u) ((1 : ℝ) * φ) := by
    rwa [one_mul, one_mul, holeDist_eq, hq']
  have hfirst : holeDist (3 * j) ((0 : ℝ) * u) ((0 : ℝ) * φ) ≤ holeSq g := by
    simp only [holeDist, zero_mul, Real.cos_zero]
    linarith [(holeSq_mem g).1]
  obtain ⟨c, ⟨hc₀, hc₁⟩, hc⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (f := fun c : ℝ => holeDist (3 * j) (c * u) (c * φ))
    (by unfold holeDist; fun_prop) ⟨hfirst, hlast⟩
  simp only at hc
  have hcpos : 0 < c := by
    rcases hc₀.eq_or_lt with rfl | h
    · simp [holeDist] at hc
      linarith [(holeSq_mem g).1]
    · exact h
  obtain ⟨hur, hul⟩ := abs_le.1 hr
  have hr0 : 0 < 3 * (j : ℝ) + c * u := by nlinarith
  have hang : c * φ ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨a, b⟩ := Complex.arg_mem_Ioc (planeCoord q)
    rcases le_or_gt 0 φ with h | h
    · exact ⟨by nlinarith [Real.pi_pos], by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
  set v : ℂ := ((3 * j + c * u : ℝ) : ℂ) * Complex.exp (((c * φ : ℝ) : ℂ) * Complex.I) with hv
  have hdist : ‖v - ((3 * j : ℝ) : ℂ)‖ = holeRadius g := by
    rw [holeRadius, Complex.norm_def]
    congr 1
    rw [← hc, holeDist_eq, Complex.normSq_apply]
    simp only [polarPoint, planePoint, centre, ← hv, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im]
    ring
  have hm : (v - ((3 * j : ℝ) : ℂ)) / (holeRadius g : ℂ) ∈ Submonoid.unitSphere ℂ := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, hdist, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_self (by linarith)]
  let z : Circle := ⟨_, hm⟩
  have hz : rimPoint g j z = v := by
    show _ + (holeRadius g : ℂ) * ((v - ((3 * j : ℝ) : ℂ)) / (holeRadius g : ℂ)) = v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]
    ring
  have hoff : rimOffset g j z = c * u := by
    rw [rimOffset, hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, add_sub_cancel_left]
  have hangle : rimAngle g j z = c * φ := by rw [rimAngle, hz, hv, arg_polar hr0 hang]
  obtain ⟨-, -, -, hN, hN'⟩ := rim_spec (g := g) hj z
  have hNc : rimShare g j z ≤ c := by
    rw [rimShare, hoff, hangle, abs_mul, abs_mul, abs_of_nonneg hc₀]
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left hr hc₀
    · rw [div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) hc₀
  have hd : 0 < 1 / rimShare g j z - 1 := by linarith [(one_lt_div hN).2 hN']
  have hge : 1 ≤ 1 / c := (one_le_div hcpos).2 hc₁
  have hle : 1 / c ≤ 1 / rimShare g j z := one_div_le_one_div_of_le hN hNc
  refine ⟨z, ⟨(1 / c - 1) / (1 / rimShare g j z - 1), div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith)⟩, ?_⟩
  have ht : middleScale g j z ⟨(1 / c - 1) / (1 / rimShare g j z - 1),
      div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩ = 1 / c := by
    simp only [middleScale]
    rw [show ∀ x : ℝ, 1 - x + x / rimShare g j z = 1 + x * (1 / rimShare g j z - 1) from
      fun x => by ring, div_mul_cancel₀ _ hd.ne']
    ring
  rw [middleFlow, ht, hoff, hangle, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hcpos.ne',
    one_mul, one_mul, hq']

end FieldTheoryResults.SurgeryHQFT

end

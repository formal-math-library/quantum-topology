/-
The two sides of the middle leaf in a section of a box.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.BoxStrip
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The sides of the middle leaf

In the section `p` of a box the lower half of the band, the tube about the undercrossing arc and
the leaf `t = 0`, which goes down below the slab under the plane, separate the two sides of the
band below the plane. In polar coordinates about the lower end of the band the cut is the graph
`α = midAngle ρ`, and the sign of the difference tells the side.

## Main definitions

* `SkeinStructure.Guts.BoxLeaf.midCut`: band, tube and middle leaf.
* `SkeinStructure.Guts.BoxLeaf.sideGap`: the signed angle from the cut.

## Main results

* `SkeinStructure.Guts.BoxLeaf.sideGap_ne_zero`
* `SkeinStructure.Guts.BoxLeaf.sideGap_pos`, `SkeinStructure.Guts.BoxLeaf.sideGap_neg`: the sides
  at the plane.
* `SkeinStructure.Guts.BoxLeaf.sideGap_of_abs_eq_one`: the sides at `|q| = 1`.
-/

open Real Set Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

/-- The complex coordinate about the lower end of the band, the unit being the band direction. -/
def sectionCoord (h : ℝ → ℝ) (P : ℝ × ℝ × ℝ) : ℂ :=
  ⟨P.2.1 + P.1, P.2.2 + h P.1⟩ / ⟨P.1, h P.1⟩

/-- The angle about the lower end of the band, in one turn from the band. -/
def sectionAngle (h : ℝ → ℝ) (P : ℝ × ℝ × ℝ) : ℝ := Complex.arg (-sectionCoord h P) + π

/-- The part of the way from the tube to the knee of the middle leaf at the radius `ρ`. -/
def midWeight (r c p ρ : ℝ) : ℝ :=
  max 0 (min 1 ((ρ - innerRadius r (innerParam c p 0)) /
    (outer - innerRadius r (innerParam c p 0))))

/-- The angle of the middle leaf at the radius `ρ`, continued to the tube and down. -/
def midAngle (h : ℝ → ℝ) (r c p ρ : ℝ) : ℝ :=
  (1 - midWeight r c p ρ) * innerAngle (innerParam c p 0) +
    midWeight r c p ρ * (downAngle (h p) p + arcsin (outer * sin (tilt p 0) / max ρ outer))

/-- The signed angle from the middle leaf. -/
def sideGap (h : ℝ → ℝ) (r c : ℝ) (P : ℝ × ℝ × ℝ) : ℝ :=
  sectionAngle h P - midAngle h r c P.1 ‖sectionCoord h P‖

/-- The band, the tube about the undercrossing arc, and the middle leaf. -/
def midCut (h : ℝ → ℝ) (r c : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {P | (∃ u ∈ Icc (-1 : ℝ) 1, P = (P.1, u * P.1, u * h P.1)) ∨
    (|P.1| ≤ 1 / 2 ∧ ‖sectionCoord h P‖ ≤ r) ∨ ∃ l ∈ Icc (0 : ℝ) 2, P = point h r c P.1 0 l}

variable {h : ℝ → ℝ} {r c : ℝ} {P : ℝ × ℝ × ℝ} {p q z : ℝ}

/-- The band direction is not zero. -/
theorem IsHeight.mk_ne_zero (hh : IsHeight h c) (p : ℝ) : (⟨p, h p⟩ : ℂ) ≠ 0 := fun e => by
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e
  rcases hh.ne_zero p with h' | h'
  exacts [h' e1, h' e2]

/-- The complex coordinate times the band direction is the vector from the lower end. -/
theorem sectionCoord_mul (hh : IsHeight h c) (P : ℝ × ℝ × ℝ) :
    sectionCoord h P * ⟨P.1, h P.1⟩ = ⟨P.2.1 + P.1, P.2.2 + h P.1⟩ :=
  div_mul_cancel₀ _ (hh.mk_ne_zero P.1)

/-- A point from its radius and angle. -/
theorem sectionPoint_sectionCoord (hh : IsHeight h c) (P : ℝ × ℝ × ℝ) :
    sectionPoint (h P.1) P.1 ‖sectionCoord h P‖ (sectionAngle h P) = P := by
  obtain ⟨p, q, z⟩ := P
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (sectionCoord_mul hh (p, q, z))
  simp only [Complex.mul_re, Complex.mul_im] at e1 e2
  set w := sectionCoord h (p, q, z)
  have hre : ‖w‖ * cos (Complex.arg (-w) + π) = w.re := by
    rw [cos_add_pi, mul_neg, ← norm_neg w, Complex.norm_mul_cos_arg]
    simp
  have him : ‖w‖ * sin (Complex.arg (-w) + π) = w.im := by
    rw [sin_add_pi, mul_neg, ← norm_neg w, Complex.norm_mul_sin_arg]
    simp
  simp only [sectionPoint, sectionAngle, Prod.mk.injEq, true_and]
  constructor
  · linear_combination p * hre - h p * him + e1
  · linear_combination p * him + h p * hre + e2

/-- The imaginary part of the coordinate has the sign of the side of the line of the band. -/
theorem sectionCoord_im (hh : IsHeight h c) (P : ℝ × ℝ × ℝ) :
    (sectionCoord h P).im * (P.1 ^ 2 + h P.1 ^ 2) = P.1 * P.2.2 - h P.1 * P.2.1 := by
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (sectionCoord_mul hh P)
  simp only [Complex.mul_re, Complex.mul_im] at e1 e2
  linear_combination P.1 * e2 - h P.1 * e1

/-- On the part of the line of the band below the plane past the lower end are band points. -/
theorem mem_midCut_of_im_eq_zero (hh : IsHeight h c) (hη : 0 < h P.1) (hz : P.2.2 ≤ 0)
    (him : (sectionCoord h P).im = 0) (hre : 0 ≤ (sectionCoord h P).re) : P ∈ midCut h r c := by
  obtain ⟨p, q, z⟩ := P
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (sectionCoord_mul hh (p, q, z))
  simp only [Complex.mul_re, Complex.mul_im, him, zero_mul, sub_zero, add_zero] at e1 e2 hη hz
  set a := (sectionCoord h (p, q, z)).re
  refine Or.inl ⟨a - 1, ⟨by linarith, by nlinarith⟩, ?_⟩
  simp only [Prod.mk.injEq, true_and]
  constructor <;> linarith

/-- The angle lies inside the turn off the band. -/
theorem sectionAngle_mem (hw : -sectionCoord h P ∈ Complex.slitPlane) :
    sectionAngle h P ∈ Ioo 0 (2 * π) := by
  have h1 := Complex.neg_pi_lt_arg (-sectionCoord h P)
  have h2 : Complex.arg (-sectionCoord h P) < π :=
    (Complex.arg_le_pi _).lt_of_ne (Complex.slitPlane_arg_ne_pi hw)
  simp only [sectionAngle]
  constructor <;> linarith

/-- The crossing interval is short. -/
theorem IsHeight.le_quarter_self (hh : IsHeight h c) : c ≤ 1 / 4 :=
  (hh.le_self c (abs_of_pos hh.pos).le).trans (hh.le_quarter c)

/-- Beyond the knee the weight is full. -/
theorem midWeight_of_le (hr : r < outer) {ρ : ℝ} (hρ : outer ≤ ρ) : midWeight r c p ρ = 1 := by
  have h0 : 0 < outer - innerRadius r (innerParam c p 0) := by
    linarith [(innerRadius_mem hr (innerParam c p 0)).2]
  rw [midWeight, min_eq_left ((one_le_div h0).2 (by linarith)), max_eq_right zero_le_one]

/-- Near the lower end the weight is zero. -/
theorem midWeight_of_ge (hr : r < outer) {ρ : ℝ} (hρ : ρ ≤ innerRadius r (innerParam c p 0)) :
    midWeight r c p ρ = 0 := by
  have h0 : 0 < outer - innerRadius r (innerParam c p 0) := by
    linarith [(innerRadius_mem hr (innerParam c p 0)).2]
  rw [midWeight, max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le))]

/-- The weight is between `0` and `1`. -/
theorem midWeight_mem (ρ : ℝ) : midWeight r c p ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Off band, tube and middle leaf, below the plane and above the foot of the middle leaf, a point
is off the middle angle. -/
theorem sideGap_ne_zero (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : P.1 ∈ Icc (-1 : ℝ) 1)
    (hη : 0 < h P.1) (hz : P.2.2 ≤ 0) (hz0 : floor 0 < P.2.2) (hP : P ∉ midCut h r c) :
    -sectionCoord h P ∈ Complex.slitPlane ∧ sideGap h r c P ≠ 0 := by
  obtain ⟨p, q, z⟩ := P
  have hw : -sectionCoord h (p, q, z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hn
    simp only [Complex.neg_re, Complex.neg_im, ne_eq, neg_eq_zero, not_or, not_lt, not_not,
      Left.neg_nonpos_iff] at hn
    exact hP (mem_midCut_of_im_eq_zero hh hη hz hn.2 hn.1)
  refine ⟨hw, fun e => ?_⟩
  obtain ⟨ha1, ha2⟩ := sectionAngle_mem hw
  rw [sideGap, sub_eq_zero] at e
  have hsp := sectionPoint_sectionCoord hh (p, q, z)
  simp only at hsp e hp hη hz hz0
  set ρ := ‖sectionCoord h (p, q, z)‖ with hρdef
  set R₀ := innerRadius r (innerParam c p 0) with hR₀
  obtain ⟨hR1, hR2⟩ := innerRadius_mem hr.2 (innerParam c p 0)
  rw [← hR₀] at hR1 hR2
  rcases le_or_gt ρ R₀ with hρ | hρ
  · rw [midAngle, midWeight_of_ge hr.2 hρ, sub_zero, one_mul, zero_mul, add_zero] at e
    rcases le_or_gt (innerParam c p 0) 0 with hτ | hτ
    · rw [innerAngle_of_nonpos hτ] at e
      linarith
    rcases le_or_gt (2 * π) (innerParam c p 0) with hτ' | hτ'
    · rw [innerAngle_of_ge hτ'] at e
      linarith
    rw [hR₀, innerRadius_of_mem ⟨hτ.le, hτ'.le⟩] at hρ
    refine hP (Or.inr (Or.inl ⟨?_, hρ⟩))
    have hc := hh.pos
    simp only [innerParam, add_zero] at hτ hτ'
    have h1 : |4 * π / c * p| ≤ π := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hc] at h1
    show |p| ≤ 1 / 2
    nlinarith [pi_pos, hh.le_quarter_self]
  rcases le_or_gt ρ outer with hρ' | hρ'
  · set l := (ρ - R₀) / (outer - R₀) with hl
    have hl01 : l ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have hwt : midWeight r c p ρ = l := by
      rw [midWeight, ← hR₀, ← hl, min_eq_right hl01.2, max_eq_right hl01.1]
    have hts := tilt_mem hp (show (0 : ℝ) ∈ Icc (-width) width by norm_num [width])
    have hA : arcsin (outer * sin (tilt p 0) / max ρ outer) = tilt p 0 := by
      rw [max_eq_right hρ', mul_div_cancel_left₀ _ (by norm_num [outer]),
        arcsin_sin hts.1.le hts.2.le]
    rw [midAngle, hwt, hA] at e
    refine hP (Or.inr (Or.inr ⟨l, ⟨hl01.1, hl01.2.trans one_le_two⟩, ?_⟩))
    show (p, q, z) = point h r c p 0 l
    rw [point_of_le_one hl01.2, bend, ← hR₀, outerAngle,
      show (1 - l) * R₀ + l * outer = ρ by
        rw [hl]; field_simp [(sub_pos.2 hR2).ne']; ring, ← e, hsp]
  · set s := outer * sin (tilt p 0) / ρ with hs
    have hρ0 : 0 < ρ := lt_trans (by norm_num [outer]) hρ'
    obtain ⟨ht1, ht2⟩ := tilt_mem hp (show (0 : ℝ) ∈ Icc (-width) width by norm_num [width])
    have hcos := cos_pos_of_mem_Ioo (show tilt p 0 ∈ Ioo (-(π / 2)) (π / 2) from ⟨ht1, ht2⟩)
    have hs1 : |s| ≤ 1 := by
      rw [hs, abs_div, abs_of_pos hρ0, div_le_one hρ0, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
        (le_of_eq_of_le (abs_of_pos (by norm_num [outer])) hρ'.le)
    rw [midAngle, midWeight_of_le hr.2 hρ'.le, max_eq_left hρ'.le, ← hs, sub_self, zero_mul,
      one_mul, zero_add] at e
    rw [e, sectionPoint_down (hh.nonneg p) (hh.ne_zero p), sin_arcsin (abs_le.1 hs1).1
      (abs_le.1 hs1).2] at hsp
    simp only [Prod.mk.injEq, true_and] at hsp
    obtain ⟨e1, e2⟩ := hsp
    have hL := halfLength_pos (hh.ne_zero p)
    have hlow : outer * cos (tilt p 0) ≤ ρ * cos (arcsin s) := by
      have h0 : 0 ≤ ρ * cos (arcsin s) := mul_nonneg hρ0.le (cos_arcsin_nonneg _)
      refine (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num [outer]) hcos.le) h0 two_ne_zero).1 ?_
      rw [mul_pow, mul_pow, cos_sq', cos_sq', sin_arcsin (abs_le.1 hs1).1 (abs_le.1 hs1).2,
        show ρ ^ 2 * (1 - s ^ 2) = ρ ^ 2 - outer ^ 2 * sin (tilt p 0) ^ 2 by
          rw [hs]; field_simp]
      nlinarith [pow_le_pow_left₀ (by norm_num [outer] : (0 : ℝ) ≤ outer) hρ'.le 2]
    have hk := knee_eq hh p 0
    have hkz : z ≤ (knee h p 0).2.2 := by
      rw [hk, ← e2]
      nlinarith
    have hk0 := (knee_height_mem hh hp
      (show (0 : ℝ) ∈ Icc (-width) width by norm_num [width])).1
    set l := 1 + ((knee h p 0).2.2 - z) / ((knee h p 0).2.2 - floor 0) with hl
    have hden : 0 < (knee h p 0).2.2 - floor 0 := by linarith
    have hfrac : ((knee h p 0).2.2 - z) / ((knee h p 0).2.2 - floor 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
    refine hP (Or.inr (Or.inr ⟨l, ⟨by linarith [hfrac.1], by linarith [hfrac.2]⟩, ?_⟩))
    show (p, q, z) = point h r c p 0 l
    have hq : q = (knee h p 0).2.1 := by
      rw [hk, ← e1]
      simp only
      rw [hs]
      field_simp
    rcases eq_or_lt_of_le hfrac.1 with h0 | h0
    · rw [show l = 1 by rw [hl, ← h0, add_zero], point_of_le_one le_rfl, bend_one]
      have hz' : z = (knee h p 0).2.2 := by
        rcases div_eq_zero_iff.1 h0.symm with h' | h' <;> linarith
      rw [hq, hz', hk]
    · rw [point_of_one_lt (by linarith : (1 : ℝ) < l), ← hq]
      simp only [Prod.mk.injEq, true_and]
      rw [hl]
      field_simp
      ring

/-- The angle of the middle leaf is at most half a turn for `p ≤ 0` and at least for `0 ≤ p`. -/
theorem midAngle_sign (hh : IsHeight h c) (hp : p ∈ Icc (-1 : ℝ) 1) (ρ : ℝ) :
    (p ≤ 0 → midAngle h r c p ρ ≤ π) ∧ (0 ≤ p → π ≤ midAngle h r c p ρ) := by
  obtain ⟨w0, w1⟩ := midWeight_mem (r := r) (c := c) (p := p) ρ
  have hc : 0 < 4 * π / c := div_pos (by positivity) hh.pos
  have hm : 0 < max ρ outer := lt_max_of_lt_right (by norm_num [outer])
  have ho : (0 : ℝ) < outer := by norm_num [outer]
  constructor <;> intro hp0
  · have h1 : innerAngle (innerParam c p 0) ≤ π := by
      refine (min_le_left _ _).trans (max_le ?_ pi_pos.le)
      simp only [innerParam]
      nlinarith
    have h2 : downAngle (h p) p + arcsin (outer * sin (tilt p 0) / max ρ outer) ≤ π := by
      have a1 : arcsin (p / halfLength (h p) p) ≤ 0 :=
        arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg hp0 (sqrt_nonneg _))
      have a2 : arcsin (outer * sin (tilt p 0) / max ρ outer) ≤ 0 :=
        arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ho.le
          (sin_nonpos_of_nonpos_of_neg_pi_le (by simp only [tilt]; nlinarith [pi_pos])
            (by simp only [tilt]; nlinarith [pi_pos, hp.1]))) hm.le)
      simp only [downAngle]
      linarith
    simp only [midAngle]
    nlinarith
  · have h1 : π ≤ innerAngle (innerParam c p 0) := by
      refine le_min (le_max_of_le_left ?_) (by linarith [pi_pos])
      simp only [innerParam]
      nlinarith
    have h2 : π ≤ downAngle (h p) p + arcsin (outer * sin (tilt p 0) / max ρ outer) := by
      have a1 : 0 ≤ arcsin (p / halfLength (h p) p) :=
        arcsin_nonneg.2 (div_nonneg hp0 (sqrt_nonneg _))
      have a2 : 0 ≤ arcsin (outer * sin (tilt p 0) / max ρ outer) :=
        arcsin_nonneg.2 (div_nonneg (mul_nonneg ho.le
          (sin_nonneg_of_nonneg_of_le_pi (by simp only [tilt]; nlinarith [pi_pos])
            (by simp only [tilt]; nlinarith [pi_pos, hp.2]))) hm.le)
      simp only [downAngle]
      linarith
    simp only [midAngle]
    nlinarith

/-- **The right side at the plane.** -/
theorem sideGap_pos (hh : IsHeight h c) (hr : r < outer) (hp : p ∈ Icc (-1 : ℝ) 1) (hη : 0 < h p)
    (hq : 0 < q) :
    -sectionCoord h (p, q, 0) ∈ Complex.slitPlane ∧ 0 < sideGap h r c (p, q, 0) := by
  have him : (sectionCoord h (p, q, 0)).im < 0 := by
    have e := sectionCoord_im hh (p, q, 0)
    simp only [mul_zero, zero_sub] at e
    nlinarith [mul_pos hη hq, sq_nonneg p, pow_pos hη 2]
  have hw : -sectionCoord h (p, q, 0) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using him.ne))
  refine ⟨hw, ?_⟩
  have ha2 := (sectionAngle_mem hw).2
  have ha : π < sectionAngle h (p, q, 0) := by
    have h1 : 0 ≤ Complex.arg (-sectionCoord h (p, q, 0)) :=
      Complex.arg_nonneg_iff.2 (by simpa using him.le)
    have h2 : Complex.arg (-sectionCoord h (p, q, 0)) ≠ 0 := fun e =>
      him.ne (by simpa using (Complex.arg_eq_zero_iff.1 e).2)
    simp only [sectionAngle]
    linarith [lt_of_le_of_ne h1 (Ne.symm h2)]
  simp only [sideGap, sub_pos]
  rcases le_or_gt p 0 with hp0 | hp0
  · exact lt_of_le_of_lt ((midAngle_sign hh hp _).1 hp0) ha
  set α := sectionAngle h (p, q, 0)
  set ρ := ‖sectionCoord h (p, q, 0)‖
  have hsp : sectionPoint (h p) p ρ α = (p, q, 0) := sectionPoint_sectionCoord hh (p, q, 0)
  have hsin : sin α < 0 := by
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have h1ρ : 1 ≤ ρ := by
    simp only [sectionPoint, Prod.mk.injEq, true_and] at hsp
    by_contra hlt
    nlinarith [hsp.2, cos_le_one α, mul_nonneg hρ0 hp0.le, mul_nonneg hρ0 hη.le]
  have ho : outer ≤ ρ := le_trans (by norm_num [outer]) h1ρ
  rw [midAngle, midWeight_of_le hr ho, max_eq_left ho, sub_self, zero_mul, one_mul, zero_add]
  set v := α - downAngle (h p) p
  rw [show α = downAngle (h p) p + v by simp [v], sectionPoint_down hη.le (hh.ne_zero p)] at hsp
  simp only [Prod.mk.injEq, true_and] at hsp
  have hcos : cos v < 0 := by
    by_contra hc
    nlinarith [mul_nonneg hρ0 (mul_nonneg (halfLength_pos (hh.ne_zero p)).le (not_lt.1 hc))]
  have hv : -(π / 2) ≤ v := by
    have := arcsin_le_pi_div_two (p / halfLength (h p) p)
    simp only [v, downAngle]
    linarith
  have hv2 : π / 2 < v := by
    by_contra hc
    exact hcos.not_ge (cos_nonneg_of_mem_Icc ⟨hv, not_lt.1 hc⟩)
  have := arcsin_le_pi_div_two (outer * sin (tilt p 0) / ρ)
  simp only [v] at hv2
  linarith

/-- **The left side at the plane.** -/
theorem sideGap_neg (hh : IsHeight h c) (hr : r < outer) (hp : p ∈ Icc (-1 : ℝ) 1) (hη : 0 < h p)
    (hq : q < 0) :
    -sectionCoord h (p, q, 0) ∈ Complex.slitPlane ∧ sideGap h r c (p, q, 0) < 0 := by
  have him : 0 < (sectionCoord h (p, q, 0)).im := by
    have e := sectionCoord_im hh (p, q, 0)
    simp only [mul_zero, zero_sub] at e
    nlinarith [mul_pos hη (neg_pos.2 hq), sq_nonneg p, pow_pos hη 2]
  have hw : -sectionCoord h (p, q, 0) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using him.ne'))
  refine ⟨hw, ?_⟩
  have ha1 := (sectionAngle_mem hw).1
  have ha : sectionAngle h (p, q, 0) < π := by
    have := Complex.arg_neg_iff.2 (show (-sectionCoord h (p, q, 0)).im < 0 by simpa using him)
    simp only [sectionAngle]
    linarith
  simp only [sideGap, sub_neg]
  rcases le_or_gt 0 p with hp0 | hp0
  · exact lt_of_lt_of_le ha ((midAngle_sign hh hp _).2 hp0)
  set α := sectionAngle h (p, q, 0)
  set ρ := ‖sectionCoord h (p, q, 0)‖
  have hsp : sectionPoint (h p) p ρ α = (p, q, 0) := sectionPoint_sectionCoord hh (p, q, 0)
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi ha1 ha
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have h1ρ : 1 ≤ ρ := by
    simp only [sectionPoint, Prod.mk.injEq, true_and] at hsp
    by_contra hlt
    nlinarith [hsp.2, cos_le_one α, mul_nonneg hρ0 (neg_nonneg.2 hp0.le), mul_nonneg hρ0 hη.le]
  have ho : outer ≤ ρ := le_trans (by norm_num [outer]) h1ρ
  rw [midAngle, midWeight_of_le hr ho, max_eq_left ho, sub_self, zero_mul, one_mul, zero_add]
  set v := α - downAngle (h p) p
  rw [show α = downAngle (h p) p + v by simp [v], sectionPoint_down hη.le (hh.ne_zero p)] at hsp
  simp only [Prod.mk.injEq, true_and] at hsp
  have hcos : cos v < 0 := by
    by_contra hc
    nlinarith [mul_nonneg hρ0 (mul_nonneg (halfLength_pos (hh.ne_zero p)).le (not_lt.1 hc))]
  have hv : v ≤ π / 2 := by
    have := neg_pi_div_two_le_arcsin (p / halfLength (h p) p)
    simp only [v, downAngle]
    linarith
  have hv2 : v < -(π / 2) := by
    by_contra hc
    exact hcos.not_ge (cos_nonneg_of_mem_Icc ⟨not_lt.1 hc, hv⟩)
  have := neg_pi_div_two_le_arcsin (outer * sin (tilt p 0) / ρ)
  simp only [v] at hv2
  linarith

/-- Off the band the signed angle is continuous. -/
theorem continuousAt_sideGap (hh : IsHeight h c) (hr : r < outer)
    (hw : -sectionCoord h P ∈ Complex.slitPlane) : ContinuousAt (sideGap h r c) P := by
  have hc := hh.continuous
  have hnum : Continuous fun Q : ℝ × ℝ × ℝ =>
      ((Q.2.1 + Q.1 : ℝ) : ℂ) + ((Q.2.2 + h Q.1 : ℝ) : ℂ) * Complex.I := by fun_prop
  have hden : Continuous fun Q : ℝ × ℝ × ℝ =>
      ((Q.1 : ℝ) : ℂ) + ((h Q.1 : ℝ) : ℂ) * Complex.I := by fun_prop
  have hcoord : Continuous (sectionCoord h) := by
    have e : sectionCoord h = fun Q => (((Q.2.1 + Q.1 : ℝ) : ℂ) +
        ((Q.2.2 + h Q.1 : ℝ) : ℂ) * Complex.I) / ((Q.1 : ℂ) + (h Q.1 : ℂ) * Complex.I) := by
      funext Q
      simp only [sectionCoord, Complex.mk_eq_add_mul_I]
    rw [e]
    exact hnum.div hden fun Q => by
      have := hh.mk_ne_zero Q.1
      rwa [Complex.mk_eq_add_mul_I] at this
  have hang : ContinuousAt (sectionAngle h) P :=
    ((Complex.continuousAt_arg hw).comp (f := fun Q => -sectionCoord h Q)
      hcoord.neg.continuousAt).add continuousAt_const
  have hexc : Continuous excess :=
    ((continuous_neg).max (continuous_id.sub continuous_const)).max continuous_const
  have hτ : Continuous fun Q : ℝ × ℝ × ℝ => innerParam c Q.1 0 := by
    unfold innerParam
    fun_prop
  have hR : Continuous fun Q : ℝ × ℝ × ℝ => innerRadius r (innerParam c Q.1 0) :=
    continuous_const.add (continuous_const.mul ((hexc.comp hτ).div
      (continuous_const.add (hexc.comp hτ)) fun Q => by
        have := excess_nonneg (innerParam c Q.1 0)
        positivity))
  have hwt : Continuous fun Q : ℝ × ℝ × ℝ => midWeight r c Q.1 ‖sectionCoord h Q‖ :=
    continuous_const.max (continuous_const.min ((hcoord.norm.sub hR).div
      (continuous_const.sub hR) fun Q =>
        (sub_pos.2 (innerRadius_mem hr (innerParam c Q.1 0)).2).ne'))
  have hia : Continuous fun Q : ℝ × ℝ × ℝ => innerAngle (innerParam c Q.1 0) :=
    (hτ.max continuous_const).min continuous_const
  have hdown : Continuous fun Q : ℝ × ℝ × ℝ => downAngle (h Q.1) Q.1 :=
    continuous_const.add (continuous_arcsin.comp (continuous_fst.div
      (((continuous_fst).pow 2).add ((hc.comp continuous_fst).pow 2)).sqrt fun Q =>
        (halfLength_pos (hh.ne_zero Q.1)).ne'))
  have has : Continuous fun Q : ℝ × ℝ × ℝ =>
      arcsin (outer * sin (tilt Q.1 0) / max ‖sectionCoord h Q‖ outer) := by
    refine continuous_arcsin.comp (Continuous.div ?_ (hcoord.norm.max continuous_const) fun Q =>
      (lt_max_of_lt_right (by norm_num [outer] : (0 : ℝ) < outer)).ne')
    unfold tilt
    fun_prop
  exact hang.sub
    (((continuous_const.sub hwt).mul hia).add (hwt.mul (hdown.add has))).continuousAt

/-- Band, tube and middle leaf stay inside `|q| < 1`. -/
theorem abs_lt_one_of_mem_midCut (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : |P.1| < 1)
    (hP : P ∈ midCut h r c) : |P.2.1| < 1 := by
  obtain ⟨p, q, z⟩ := P
  simp only at hp ⊢
  have hpI : p ∈ Icc (-1 : ℝ) 1 := abs_le.1 hp.le
  have hL := hh.halfLength_le hpI
  have hL0 := halfLength_pos (hh.ne_zero p)
  have hnear : ∀ ρ α : ℝ, ρ ∈ Icc 0 outer → |p| ≤ 1 / 2 →
      |(sectionPoint (h p) p ρ α).2.1| < 1 := fun ρ α hρ hp2 => by
    have hd := sectionPoint_dist_sq (h p) p ρ α
    have h1 : ρ * halfLength (h p) p ≤ 5 / 16 := by
      have := mul_le_mul hρ.2 hL hL0.le (by norm_num [outer])
      simp only [outer] at this
      linarith
    have h2 : ((sectionPoint (h p) p ρ α).2.1 + p) ^ 2 ≤ (5 / 16) ^ 2 := by
      nlinarith [mul_nonneg hρ.1 hL0.le, sq_nonneg ((sectionPoint (h p) p ρ α).2.2 + h p)]
    obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' h2 (by norm_num)
    obtain ⟨p1, p2⟩ := abs_le.1 hp2
    rw [abs_lt]
    constructor <;> linarith
  rcases hP with ⟨u, hu, e⟩ | ⟨hp2, hρ⟩ | ⟨l, hl, e⟩
  · simp only [Prod.mk.injEq, true_and] at e
    rw [e.1, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg p) (abs_le.2 hu)).trans_lt hp
  · have := hnear _ (sectionAngle h (p, q, z)) ⟨norm_nonneg _, hρ.trans hr.2.le⟩ hp2
    rwa [sectionPoint_sectionCoord hh (p, q, z)] at this
  simp only at e
  rcases lt_or_ge 1 l with h1 | h1
  · have hs := abs_stripPos_lt_one hh hpI (show |(0 : ℝ)| ≤ 7 / 2 by norm_num)
    rw [point_of_one_lt h1, knee_eq hh] at e
    simp only [Prod.mk.injEq, true_and] at e
    rwa [e.1]
  obtain ⟨hR1, hR2⟩ := innerRadius_mem hr.2 (innerParam c p 0)
  set ρ := (1 - l) * innerRadius r (innerParam c p 0) + l * outer with hρdef
  have hρ : ρ ∈ Icc 0 outer := by
    simp only [hρdef]
    constructor <;> nlinarith [hl.1, hr.1]
  rw [point_of_le_one h1, bend, ← hρdef] at e
  rcases le_or_gt |p| (1 / 2) with hp2 | hp2
  · rw [show q = (sectionPoint (h p) p ρ ((1 - l) * innerAngle (innerParam c p 0) +
      l * outerAngle (h p) p 0)).2.1 from congrArg (fun Q : ℝ × ℝ × ℝ => Q.2.1) e]
    exact hnear _ _ hρ hp2
  have hc4 := hh.le_quarter_self
  have hφ := neg_pi_div_two_le_arcsin (p / halfLength (h p) p)
  have hφ' := arcsin_le_pi_div_two (p / halfLength (h p) p)
  obtain ⟨v, hv, hsgn⟩ : ∃ v, (1 - l) * innerAngle (innerParam c p 0) + l * outerAngle (h p) p 0 =
      downAngle (h p) p + v ∧ ((0 < p ∧ 0 < sin v) ∨ (p < 0 ∧ sin v < 0)) := by
    refine ⟨_, (add_sub_cancel _ _).symm, ?_⟩
    have hw : (0 : ℝ) ∈ Icc (-width) width := by norm_num [width]
    rcases lt_abs.1 hp2 with h' | h'
    · refine Or.inl ⟨by linarith, ?_⟩
      have hφ0 : 0 < arcsin (p / halfLength (h p) p) :=
        arcsin_pos.2 (div_pos (by linarith) hL0)
      rw [innerAngle_of_ge (le_innerParam hh.pos (by linarith) hw)]
      refine sin_pos_of_pos_of_lt_pi ?_ ?_ <;>
        simp only [outerAngle, downAngle, tilt, speed, mul_zero, add_zero] <;>
        nlinarith [pi_pos, hl.1, mul_le_mul_of_nonneg_left hpI.2 pi_pos.le,
          mul_pos pi_pos (show 0 < p by linarith)]
    · refine Or.inr ⟨by linarith, ?_⟩
      have hφ0 : arcsin (p / halfLength (h p) p) < 0 :=
        arcsin_lt_zero.2 (div_neg_of_neg_of_pos (by linarith) hL0)
      rw [innerAngle_of_nonpos (innerParam_nonpos hh.pos (by linarith) hw)]
      refine sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;>
        simp only [outerAngle, downAngle, tilt, speed, mul_zero, add_zero] <;>
        nlinarith [pi_pos, hl.1, mul_le_mul_of_nonneg_left hpI.1 pi_pos.le,
          mul_pos pi_pos (show 0 < -p by linarith)]
  rw [hv, sectionPoint_down (hh.nonneg p) (hh.ne_zero p)] at e
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨p1, p2⟩ := abs_lt.1 hp
  rw [e.1, abs_lt]
  have h5 : |ρ * (halfLength (h p) p * sin v)| ≤ 5 / 16 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ.1, abs_of_pos hL0]
    refine (mul_le_mul hρ.2 ((mul_le_of_le_one_right hL0.le (abs_sin_le_one v)).trans hL)
      (by positivity) (by norm_num [outer])).trans_eq (by norm_num [outer])
  obtain ⟨b1, b2⟩ := abs_le.1 h5
  rcases hsgn with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · rw [abs_of_pos s1] at hp2
    have := mul_nonneg hρ.1 (mul_pos hL0 s2).le
    constructor <;> linarith
  · rw [abs_of_neg s1] at hp2
    have := mul_nonpos_of_nonneg_of_nonpos hρ.1 (mul_neg_of_pos_of_neg hL0 s2).le
    constructor <;> linarith

/-- **The sides at `|q| = 1`.** Above the foot of the middle leaf they are those at the plane. -/
theorem sideGap_of_abs_eq_one (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : |p| < 1)
    (hη : 0 < h p) (hz : z ≤ 0) (hz0 : floor 0 < z) (hq : |q| = 1) :
    -sectionCoord h (p, q, z) ∈ Complex.slitPlane ∧
      (0 < q → 0 < sideGap h r c (p, q, z)) ∧ (q < 0 → sideGap h r c (p, q, z) < 0) := by
  have hmem : ∀ z' ∈ Icc z 0, -sectionCoord h (p, q, z') ∈ Complex.slitPlane ∧
      sideGap h r c (p, q, z') ≠ 0 := fun z' hz' =>
    sideGap_ne_zero hh hr (abs_le.1 hp.le) hη hz'.2 (hz0.trans_le hz'.1)
      fun h' => (abs_lt_one_of_mem_midCut (P := (p, q, z')) hh hr hp h').ne hq
  have hcont : ContinuousOn (fun z' => sideGap h r c (p, q, z')) (Icc z 0) := fun z' hz' =>
    ((continuousAt_sideGap hh hr.2 (hmem z' hz').1).comp (f := fun z' => (p, q, z'))
      (by fun_prop)).continuousWithinAt
  refine ⟨(hmem z ⟨le_rfl, hz⟩).1, fun hq0 => ?_, fun hq0 => ?_⟩
  · by_contra hn
    obtain ⟨z', hz', e⟩ := intermediate_value_Icc hz hcont
      ⟨not_lt.1 hn, (sideGap_pos hh hr.2 (abs_le.1 hp.le) hη hq0).2.le⟩
    exact (hmem z' hz').2 e
  · by_contra hn
    obtain ⟨z', hz', e⟩ := intermediate_value_Icc' hz hcont
      ⟨(sideGap_neg hh hr.2 (abs_le.1 hp.le) hη hq0).2.le, not_lt.1 hn⟩
    exact (hmem z' hz').2 e

end SkeinStructure.Guts.BoxLeaf

end

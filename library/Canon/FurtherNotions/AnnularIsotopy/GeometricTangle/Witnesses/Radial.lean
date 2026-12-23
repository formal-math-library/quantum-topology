/-
The radial annular tangles in the plane.
-/
import Canon.Lemmas.AnnularIsotopy.TangleOfEquation

/-!
# The radial annular tangles

* `ComparisonTheorems.AnnularIsotopy.Examples.radial`: the tangle of `A_{k,k}` made of `2 k` straight
  strings, each from a marked point of the inner rectangle to the corresponding marked point of the
  outer one.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-- At a zero of the first factor, the derivative of a product is that of the first factor times the
value of the second. -/
theorem fderiv_mul_of_eq_zero {u h : ℂ → ℝ} {p : ℂ} (hu : DifferentiableAt ℝ u p)
    (hh : DifferentiableAt ℝ h p) (h0 : u p = 0) (v : ℂ) :
    fderiv ℝ (fun z => u z * h z) p v = h p * fderiv ℝ u p v := by
  have := (hu.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  rw [show (fun z => u z * h z) = u * h from rfl, this, h0]
  simp

/-! ### Straight strings -/

/-- The equation of the straight string `x = c + m y`, positive on its left. -/
def stringEq (c m : ℝ) (z : ℂ) : ℝ := c + m * z.im - z.re

/-- The equation of a straight string is smooth. -/
theorem contDiff_stringEq (c m : ℝ) : ContDiff ℝ ∞ (stringEq c m) :=
  (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).sub Complex.reCLM.contDiff

/-- The equation of a straight string has the derivative `-1` in the horizontal direction. -/
theorem fderiv_stringEq_one (c m : ℝ) (p : ℂ) : fderiv ℝ (stringEq c m) p 1 = -1 := by
  have h : HasFDerivAt (stringEq c m) (m • Complex.imCLM - Complex.reCLM) p :=
    ((Complex.imCLM.hasFDerivAt.const_mul m).const_add c).sub Complex.reCLM.hasFDerivAt
  rw [h.fderiv]
  simp

/-- The product of the equations of several straight strings changes in the horizontal direction
at the points that lie on one string only. -/
theorem fderiv_neg_prod_stringEq_one_ne_zero (s : Finset ℕ) (c m : ℕ → ℝ) {p : ℂ} {i : ℕ}
    (hi : i ∈ s) (h0 : stringEq (c i) (m i) p = 0)
    (hne : ∀ j ∈ s, j ≠ i → stringEq (c j) (m j) p ≠ 0) :
    fderiv ℝ (fun z => -∏ j ∈ s, stringEq (c j) (m j) z) p 1 ≠ 0 := by
  have h1 : (fun z => -∏ j ∈ s, stringEq (c j) (m j) z) =
      fun z => stringEq (c i) (m i) z * -∏ j ∈ s.erase i, stringEq (c j) (m j) z :=
    funext fun z => by rw [← Finset.mul_prod_erase s _ hi, mul_neg]
  have h2 : ContDiff ℝ ∞ fun z => -∏ j ∈ s.erase i, stringEq (c j) (m j) z :=
    (contDiff_prod fun j _ => contDiff_stringEq (c j) (m j)).neg
  rw [h1, fderiv_mul_of_eq_zero ((contDiff_stringEq _ _).differentiable (by simp) p)
    (h2.differentiable (by simp) p) h0, fderiv_stringEq_one, mul_neg_one, neg_neg]
  exact Finset.prod_ne_zero_iff.2 fun j hj =>
    hne j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)

/-! ### Radial strings -/

/-- The `x`-coordinate at height `y` of the `i`-th radial string of `A_{k,k}`: it is `i` for `y` in
`[0, 1]` and that of the `i`-th outer marked point for `y = k + 3/2` and for `y = -1/2`. -/
noncomputable def radialPos (k : ℕ) (i : ℕ) (y : ℝ) : ℝ :=
  i + ((k + 1) * i - 1 / 2) * (max (y - 1) 0 / (k + 1 / 2) + 2 * max (-y) 0)

/-- The radial strings are continuous. -/
theorem continuous_radialPos (k i : ℕ) : Continuous (radialPos k i) := by
  unfold radialPos
  fun_prop

/-- The radial strings keep their order and their distance is at least one. -/
theorem radialPos_add_one_le (k : ℕ) {i j : ℕ} (h : i < j) (y : ℝ) :
    radialPos k i y + 1 ≤ radialPos k j y := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have h2 : 0 ≤ max (y - 1) 0 / ((k : ℝ) + 1 / 2) + 2 * max (-y) 0 := by positivity
  have h3 : ((k : ℝ) + 1) * i - 1 / 2 ≤ (k + 1) * j - 1 / 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h4 := mul_le_mul_of_nonneg_right h3 h2
  unfold radialPos
  linarith

/-- Two different radial strings have no common point. -/
theorem radialPos_eq_iff {k : ℕ} {i j : ℕ} {y : ℝ} : radialPos k i y = radialPos k j y ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · linarith [radialPos_add_one_le k hij y]
  · exact hij
  · linarith [radialPos_add_one_le k hij y]

/-- Above the inner rectangle a radial string is a straight line. -/
theorem radialPos_of_one_le {k i : ℕ} {y : ℝ} (h : 1 ≤ y) :
    radialPos k i y = i + ((k + 1) * i - 1 / 2) / (k + 1 / 2) * (y - 1) := by
  have hk : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  rw [radialPos, max_eq_left (by linarith), max_eq_right (by linarith)]
  field_simp
  ring

/-- Below the inner rectangle a radial string is a straight line. -/
theorem radialPos_of_nonpos {k i : ℕ} {y : ℝ} (h : y ≤ 0) :
    radialPos k i y = i - (2 * (k + 1) * i - 1) * y := by
  rw [radialPos, max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- Between the heights `0` and `1` the `i`-th radial string is vertical, with the `x`-coordinate
`i`. -/
theorem radialPos_of_mem_Icc {k i : ℕ} {y : ℝ} (h : y ∈ Icc (0 : ℝ) 1) : radialPos k i y = i := by
  rw [radialPos, max_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])]
  simp

/-- The equation of the union of the radial strings, negative on the left of all strings. -/
noncomputable def radialEq (k : ℕ) (z : ℂ) : ℝ :=
  -∏ i ∈ Finset.Icc 1 k, (radialPos k i z.im - z.re)

/-- The zeros of the equation are the points of the radial strings. -/
theorem radialEq_eq_zero_iff {k : ℕ} {z : ℂ} :
    radialEq k z = 0 ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ z.re = radialPos k i z.im := by
  rw [radialEq, neg_eq_zero, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_Icc, sub_eq_zero, and_assoc, eq_comm (a := z.re)]

/-- The equation is negative on the left of the first string. -/
theorem radialEq_neg {k : ℕ} {z : ℂ} (h : z.re < radialPos k 1 z.im) : radialEq k z < 0 := by
  refine neg_neg_of_pos (Finset.prod_pos fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  rcases hi.1.eq_or_lt with rfl | h1
  · linarith
  · linarith [radialPos_add_one_le k h1 z.im]

/-- The zeros of the equation on the boundary of the annulus are the marked points. -/
theorem radialEq_frontier {k : ℕ} {p : ℂ} (hp : p ∈ frontier (annulus k k)) :
    radialEq k p = 0 ↔ p ∈ annulusMarks k k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [radialEq_eq_zero_iff, mem_annulusMarks]
  rw [mem_frontier_annulus] at hp
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ k := by exact_mod_cast h2
    rcases hp with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · have h7 : (i : ℝ) ≤ radialPos k i p.im ∧ radialPos k i p.im ≤ (k + 2) * i - 1 / 2 := by
        rcases le_total p.im 0 with h | h
        · rw [radialPos_of_nonpos h]
          have h8 : 0 ≤ 2 * ((k : ℝ) + 1) * i - 1 := by nlinarith
          have h9 := mul_nonneg h8 (neg_nonneg.2 h)
          have h10 := mul_nonneg h8 (show (0 : ℝ) ≤ p.im + 1 / 2 by linarith [h5.1])
          constructor <;> linarith
        · rcases le_total 1 p.im with h' | h'
          · rw [radialPos_of_one_le h']
            have h8 : 0 ≤ (((k : ℝ) + 1) * i - 1 / 2) := by nlinarith
            have h9 : 0 ≤ (p.im - 1) / (k + 1 / 2) := div_nonneg (by linarith) (by linarith)
            have h10 : (p.im - 1) / (k + 1 / 2) ≤ 1 := by
              rw [div_le_one (by linarith)]
              linarith [h5.2]
            have h11 : (((k : ℝ) + 1) * i - 1 / 2) / (k + 1 / 2) * (p.im - 1) =
                (((k : ℝ) + 1) * i - 1 / 2) * ((p.im - 1) / (k + 1 / 2)) := by ring
            rw [h11]
            constructor <;> nlinarith
          · rw [radialPos_of_mem_Icc ⟨h, h'⟩]
            constructor <;> nlinarith
      rcases h6 with h6 | h6 | h6 | h6
      · linarith [h7.1]
      · nlinarith [h7.2]
      · refine Or.inr ⟨⟨i, h1, h2, ?_⟩, Or.inl h6⟩
        rw [h3, radialPos_of_nonpos (by linarith), h6]
        ring
      · refine Or.inr ⟨⟨i, h1, h2, ?_⟩, Or.inr h6⟩
        have : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
        rw [h3, radialPos_of_one_le (by linarith), h6]
        field_simp
        ring
    · rw [radialPos_of_mem_Icc h5] at h3
      refine Or.inl ⟨⟨i, h1, h2, h3⟩, ?_⟩
      rcases h6 with h6 | h6 | h6 | h6
      · linarith
      · linarith
      · exact Or.inl h6
      · exact Or.inr h6
  · rintro (⟨⟨i, h1, h2, h3⟩, h4⟩ | ⟨⟨i, h1, h2, h3⟩, h4⟩)
    · refine ⟨i, h1, h2, ?_⟩
      rw [radialPos_of_mem_Icc, h3]
      rcases h4 with h4 | h4 <;> simp [h4]
    · refine ⟨i, h1, h2, ?_⟩
      rcases h4 with h4 | h4
      · rw [h3, radialPos_of_nonpos (by linarith), h4]
        ring
      · have : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
        rw [h3, radialPos_of_one_le (by linarith), h4]
        field_simp
        ring

/-- Near a point on a radial string the equation agrees in the annulus with a product of equations
of straight strings, which changes in the horizontal direction. -/
theorem radialEq_regular {k : ℕ} {p : ℂ} (hp : p ∈ annulus k k) (h0 : radialEq k p = 0) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p 1 ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, q ∈ annulus k k → radialEq k q = g q := by
  obtain ⟨i, h1, h2, h3⟩ := radialEq_eq_zero_iff.1 h0
  have hi : i ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨h1, h2⟩
  have h1' : (0 : ℝ) < i := by exact_mod_cast h1
  have h2' : (i : ℝ) < k + 1 := by exact_mod_cast Nat.lt_succ_of_le h2
  -- on a part of the annulus where the strings are straight
  have key : ∀ (c m : ℕ → ℝ) (P : ℝ → Prop),
      (∀ j y, P y → radialPos k j y = c j + m j * y) → P p.im →
      (∀ᶠ q in 𝓝 p, q ∈ annulus k k → P q.im) → ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
        fderiv ℝ g p 1 ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ annulus k k → radialEq k q = g q := by
    intro c m P hP hPp hev
    refine ⟨fun z => -∏ j ∈ Finset.Icc 1 k, stringEq (c j) (m j) z,
      (contDiff_prod fun j _ => contDiff_stringEq (c j) (m j)).neg,
      fderiv_neg_prod_stringEq_one_ne_zero _ c m hi ?_ fun j _ hji => ?_, ?_⟩
    · rw [stringEq, ← hP i _ hPp, h3, sub_self]
    · rw [stringEq, ← hP j _ hPp, h3, sub_ne_zero]
      exact fun h => hji (radialPos_eq_iff.1 h)
    · filter_upwards [hev] with q hq hqA
      rw [radialEq]
      exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [stringEq, hP j _ (hq hqA)])
  have hcont : ∀ᶠ q : ℂ in 𝓝 p, 0 < p.re → p.re < k + 1 → q.re ∈ Ioo (0 : ℝ) (k + 1) := by
    by_cases h : p.re ∈ Ioo (0 : ℝ) (k + 1)
    · filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)]
        with q hq _ _ using hq
    · exact Filter.Eventually.of_forall fun q h4 h5 => absurd ⟨h4, h5⟩ h
  rw [mem_annulus' rfl rfl rfl] at hp
  rcases lt_or_ge 0 p.im with h | h
  · have h4 : 1 ≤ p.im := by
      by_contra h4
      push Not at h4
      rw [radialPos_of_mem_Icc ⟨h.le, h4.le⟩] at h3
      exact hp.2 ⟨⟨by rwa [h3], by rwa [h3]⟩, h, h4⟩
    refine key (fun j => j - ((k + 1) * j - 1 / 2) / (k + 1 / 2))
      (fun j => ((k + 1) * j - 1 / 2) / (k + 1 / 2)) (1 ≤ ·)
      (fun j y hy => by rw [radialPos_of_one_le hy]; ring) h4 ?_
    rcases h4.eq_or_lt with h5 | h5
    · rw [radialPos_of_one_le h4, ← h5, sub_self, mul_zero, add_zero] at h3
      filter_upwards [hcont, Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)]
        with q hq hq' hqA
      rw [mem_annulus' rfl rfl rfl] at hqA
      by_contra h6
      exact hqA.2 ⟨hq (by rwa [h3]) (by rwa [h3]), hq', not_le.1 h6⟩
    · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h5)]
        with q hq _ using le_of_lt hq
  · refine key (fun j => j) (fun j => -(2 * (k + 1) * j - 1)) (· ≤ 0)
      (fun j y hy => by rw [radialPos_of_nonpos hy]; ring) h ?_
    rcases h.eq_or_lt with h5 | h5
    · rw [radialPos_of_nonpos h, h5, mul_zero, sub_zero] at h3
      filter_upwards [hcont, Complex.continuous_im.continuousAt.eventually
        (gt_mem_nhds (show p.im < 1 by rw [h5]; exact one_pos))] with q hq hq' hqA
      rw [mem_annulus' rfl rfl rfl] at hqA
      by_contra h6
      exact hqA.2 ⟨hq (by rwa [h3]) (by rwa [h3]), not_le.1 h6, hq'⟩
    · filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h5)]
        with q hq _ using le_of_lt hq

/-- The radial tangle of `A_{k,k}`: straight strings from the marked points of the inner rectangle
to those of the outer one. -/
noncomputable def radial (k : ℕ+) : GeometricTangle (.marked k) (.marked k) :=
  ofSign (a := .marked k) (b := .marked k) (radialEq k)
    (Continuous.continuousOn (continuous_finsetProd _ fun i _ =>
      ((continuous_radialPos k i).comp Complex.continuous_im).sub Complex.continuous_re).neg)
    (fun _ hp => radialEq_frontier hp)
    (fun p hp h0 => by
      obtain ⟨g, hg, hd, hGg⟩ := radialEq_regular hp h0
      exact ⟨g, hg, fun h => hd (by rw [h]; rfl), fun _ => hd, hGg⟩)
    (decide_eq_false (radialEq_neg (by
      rw [Complex.zero_im, radialPos_of_nonpos le_rfl]
      simp)).not_gt)
    (decide_eq_false (radialEq_neg (by
      rw [radialPos_of_nonpos (by norm_num)]
      have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      norm_num
      linarith)).not_gt)

/-- The points of the radial tangle. -/
theorem mem_radial_curve {k : ℕ+} {z : ℂ} : z ∈ (radial k).curve ↔
    z ∈ annulus k k ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ z.re = radialPos k i z.im :=
  and_congr_right fun _ => radialEq_eq_zero_iff

/-- The radial tangle consists of the straight segments from the marked points of the inner
rectangle to the corresponding ones of the outer rectangle. -/
theorem radial_curve_eq (k : ℕ+) : (radial k).curve =
    {z | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧
      (z ∈ segment ℝ (⟨i, 1⟩ : ℂ) ⟨(k + 2) * i - 1 / 2, k + 3 / 2⟩ ∨
        z ∈ segment ℝ (⟨i, 0⟩ : ℂ) ⟨(k + 2) * i - 1 / 2, -1 / 2⟩)} := by
  have hk : (0 : ℝ) < (k : ℕ) + 1 / 2 := by positivity
  have hA : ∀ {z : ℂ}, z ∈ annulus k k ↔ _ := fun {z} => mem_annulus' rfl rfl rfl
  ext z
  rw [mem_radial_curve, hA]
  simp only [segment_eq_image', mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, i, hi1, hik, hz⟩
    refine ⟨i, hi1, hik, ?_⟩
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hik' : (i : ℝ) ≤ (k : ℕ) := by exact_mod_cast hik
    rcases le_or_gt 1 z.im with h | h
    · refine Or.inl ⟨(z.im - 1) / (k + 1 / 2), ⟨div_nonneg (by linarith) hk.le,
        (div_le_one hk).2 (by linarith [h2.2])⟩, ?_⟩
      rw [radialPos_of_one_le h] at hz
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
        rw [hz]
        field_simp
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
        field_simp
        ring
    · have h0 : z.im ≤ 0 := by
        by_contra h0
        rw [radialPos_of_mem_Icc ⟨(not_le.1 h0).le, h.le⟩] at hz
        exact h3 ⟨⟨by linarith, by linarith⟩, not_le.1 h0, h⟩
      refine Or.inr ⟨-2 * z.im, ⟨by linarith, by linarith [h2.1]⟩, ?_⟩
      rw [radialPos_of_nonpos h0] at hz
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
        rw [hz]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
        ring
  · rintro ⟨i, hi1, hik, h⟩
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hik' : (i : ℝ) ≤ (k : ℕ) := by exact_mod_cast hik
    have h4 : ((k : ℕ) + 2) * (i : ℝ) ≤ ((k : ℕ) + 2) * ((k : ℕ) + 1) := by
      nlinarith
    rcases h with ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩
    · have h1 : ((⟨i, 1⟩ : ℂ) + θ • (⟨(k + 2) * i - 1 / 2, k + 3 / 2⟩ - ⟨i, 1⟩)).re =
          i + θ * ((k + 1) * i - 1 / 2) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
        ring
      have h2 : ((⟨i, 1⟩ : ℂ) + θ • (⟨(k + 2) * i - 1 / 2, k + 3 / 2⟩ - ⟨i, 1⟩)).im =
          1 + θ * (k + 1 / 2) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
        ring
      rw [h1, h2]
      have h5 : 0 ≤ θ * ((k : ℕ) + 1 / 2) := mul_nonneg hθ.1 hk.le
      have h6 : θ * ((k : ℕ) + 1 / 2) ≤ (k : ℕ) + 1 / 2 := mul_le_of_le_one_left hk.le hθ.2
      have h7 : 0 ≤ ((k : ℕ) + 1) * (i : ℝ) - 1 / 2 := by nlinarith
      have h8 := mul_le_of_le_one_left h7 hθ.2
      have h9 := mul_nonneg hθ.1 h7
      refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun h => by
        linarith [h.2.2]⟩, i, hi1, hik, ?_⟩
      rw [radialPos_of_one_le (by linarith)]
      field_simp
      ring
    · have h1 : ((⟨i, 0⟩ : ℂ) + θ • (⟨(k + 2) * i - 1 / 2, -1 / 2⟩ - ⟨i, 0⟩)).re =
          i + θ * ((k + 1) * i - 1 / 2) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
        ring
      have h2 : ((⟨i, 0⟩ : ℂ) + θ • (⟨(k + 2) * i - 1 / 2, -1 / 2⟩ - ⟨i, 0⟩)).im = -(θ / 2) := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
        ring
      rw [h1, h2]
      have h7 : 0 ≤ ((k : ℕ) + 1) * (i : ℝ) - 1 / 2 := by nlinarith
      have h8 := mul_le_of_le_one_left h7 hθ.2
      have h9 := mul_nonneg hθ.1 h7
      refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith [hθ.2], by linarith [hθ.1]⟩, fun h => by
        linarith [h.2.1, hθ.1]⟩, i, hi1, hik, ?_⟩
      rw [radialPos_of_nonpos (by linarith [hθ.1])]
      ring

end ComparisonTheorems.AnnularIsotopy.Examples

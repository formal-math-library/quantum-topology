/-
Motions of the closed disc that fix the circle, and the extension of functions of winding zero.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Complex.Tietze
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Homotopy.Basic

/-!
# Motions of the closed disc

A map of the closed disc to itself that fixes the circle is homotopic to the identity relative to
the circle, the disc being convex, so composing with it does not change the class of a map
relative to the circle.  The motions used here move the points along the vertical chords, or turn
an inner disc; with them finitely many points of the open disc are put on the real axis.

A function on the circle without zeros that does not wind extends without zeros over the plane,
with values no larger than on the circle.

## Main definitions

* `FloerAnalysis.DivisorAvoid.flatten`: the piecewise linear map of a chord `[-c, c]` onto itself
  that collapses its middle part `[-l c, l c]`.

## Main results

* `FloerAnalysis.DivisorAvoid.homotopicRel_comp`: motions do not change the relative class.
* `FloerAnalysis.DivisorAvoid.exists_motion_onto_axis`: finitely many points moved onto the axis.
* `FloerAnalysis.DivisorAvoid.exists_extension_of_hasWinding_zero`: the extension.
-/

noncomputable section

namespace FloerAnalysis.DivisorAvoid

open Set Metric Complex HeegaardFloer.ModelDisk
open scoped unitInterval Real

/-- Composing with a map of the disc to itself that fixes the circle does not change the class
relative to the circle. -/
theorem homotopicRel_comp {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    (φ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
    (hφ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) :
    u.HomotopicRel (u.comp φ) {z | ‖(z : ℂ)‖ = 1} := by
  set K : I × closedBall (0 : ℂ) 1 → ℂ := fun q =>
    (1 - (q.1 : ℝ)) • (q.2 : ℂ) + (q.1 : ℝ) • (φ q.2 : ℂ) with hK
  have hmem : ∀ q, K q ∈ closedBall (0 : ℂ) 1 := fun q =>
    convex_closedBall (0 : ℂ) 1 q.2.2 (φ q.2).2 (sub_nonneg.2 q.1.2.2) q.1.2.1
      (sub_add_cancel _ _)
  have hKc : Continuous K := by fun_prop
  refine ⟨{ toFun := fun q => u ⟨K q, hmem q⟩
            continuous_toFun := u.continuous.comp (hKc.subtype_mk hmem)
            map_zero_left := fun z => congrArg u (Subtype.ext (by simp [hK]))
            map_one_left := fun z => congrArg u (Subtype.ext (by simp [hK]))
            prop' := fun r z hz => congrArg u (Subtype.ext ?_) }⟩
  show K (r, z) = z
  simp only [hK, hφ z hz]
  rw [← add_smul, sub_add_cancel, one_smul]

/-- The half chord over the real part of a point of the disc bounds its imaginary part. -/
theorem abs_im_le_chord (z : closedBall (0 : ℂ) 1) : |(z : ℂ).im| ≤ √(1 - (z : ℂ).re ^ 2) := by
  have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  refine Real.abs_le_sqrt ?_
  have := Complex.sq_norm (z : ℂ)
  rw [normSq_apply] at this
  nlinarith [norm_nonneg (z : ℂ)]

/-- On the circle the imaginary part is the half chord over the real part. -/
theorem abs_im_eq_chord {z : ℂ} (hz : ‖z‖ = 1) : |z.im| = √(1 - z.re ^ 2) := by
  have := Complex.sq_norm z
  rw [normSq_apply, hz] at this
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  nlinarith

/-- In the disc of radius `R ≤ 1` the imaginary part is at most `R` times the half chord. -/
theorem abs_im_le_mul_chord {z : ℂ} {R : ℝ} (hR : R ≤ 1) (hz : ‖z‖ ≤ R) :
    |z.im| ≤ R * √(1 - z.re ^ 2) := by
  have h0 : 0 ≤ R := (norm_nonneg z).trans hz
  have := Complex.sq_norm z
  rw [normSq_apply] at this
  have hzR : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hR1 : R ^ 2 ≤ 1 := pow_le_one₀ h0 hR
  rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg R)]
  refine Real.abs_le_sqrt ?_
  nlinarith [sq_nonneg z.re]

/-- A function bounded by the half chords that is the imaginary part on the circle is the
imaginary part of a motion of the disc that keeps the real parts. -/
theorem exists_vertical {h : closedBall (0 : ℂ) 1 → ℝ} (hc : Continuous h)
    (hb : ∀ z : closedBall (0 : ℂ) 1, |h z| ≤ √(1 - (z : ℂ).re ^ 2))
    (hfix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h z = (z : ℂ).im) :
    ∃ φ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) ∧
      ∀ z, (φ z : ℂ).re = (z : ℂ).re ∧ (φ z : ℂ).im = h z := by
  have hre : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ^ 2 ≤ 1 := fun z => by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h2 := (Complex.abs_re_le_norm (z : ℂ)).trans h1
    nlinarith [abs_le.1 h2]
  have hmem : ∀ z : closedBall (0 : ℂ) 1, (((z : ℂ).re : ℂ) + (h z : ℂ) * Complex.I) ∈
      closedBall (0 : ℂ) 1 := fun z => by
    have h1 : h z ^ 2 ≤ 1 - (z : ℂ).re ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
      rwa [sq_abs, Real.sq_sqrt (by linarith [hre z])] at this
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, normSq_add_mul_I]
    linarith
  refine ⟨⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk (by fun_prop) _⟩,
    fun z hz => Subtype.ext ?_, fun z => by simp⟩
  show (((z : ℂ).re : ℂ) + (h z : ℂ) * Complex.I) = z
  rw [hfix z hz, re_add_im]

/-- The piecewise linear map of the chord `[-c, c]` onto itself that collapses `[-l c, l c]`. -/
def flatten (l c y : ℝ) : ℝ := (y - max (-(l * c)) (min (l * c) y)) / (1 - l)

variable {l c y : ℝ}

/-- The middle part is collapsed. -/
theorem flatten_of_abs_le (h : |y| ≤ l * c) : flatten l c y = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [flatten, min_eq_right h2, max_eq_right h1]

/-- The sign is kept and the size is `(|y| - l c) / (1 - l)` outside the middle part. -/
theorem abs_flatten (hl : l < 1) (hlc : 0 ≤ l * c) (h : l * c ≤ |y|) :
    |flatten l c y| = (|y| - l * c) / (1 - l) := by
  rw [flatten, abs_div, abs_of_pos (sub_pos.2 hl)]
  congr 1
  rcases le_abs.1 h with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (hlc.trans h),
      abs_of_nonneg (sub_nonneg.2 h)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith),
      abs_of_nonpos (show y ≤ 0 by linarith), abs_of_nonpos (by linarith)]
    ring

/-- Only the middle part is collapsed. -/
theorem abs_le_of_flatten_eq_zero (hl : l < 1) (hlc : 0 ≤ l * c) (h : flatten l c y = 0) :
    |y| ≤ l * c := by
  by_contra hy
  push Not at hy
  have := abs_flatten hl hlc hy.le
  rw [h, abs_zero] at this
  exact (div_pos (sub_pos.2 hy) (sub_pos.2 hl)).ne this

/-- No point moves away from the middle. -/
theorem abs_flatten_le (hl0 : 0 ≤ l) (hl : l < 1) (hy : |y| ≤ c) : |flatten l c y| ≤ |y| := by
  have hc : 0 ≤ c := (abs_nonneg y).trans hy
  rcases le_total |y| (l * c) with h | h
  · simp [flatten_of_abs_le h]
  · rw [abs_flatten hl (mul_nonneg hl0 hc) h, div_le_iff₀ (sub_pos.2 hl)]
    nlinarith

/-- The sign is kept. -/
theorem mul_flatten_nonneg (hl : l < 1) (hlc : 0 ≤ l * c) : 0 ≤ y * flatten l c y := by
  rw [flatten, mul_div_assoc']
  refine div_nonneg ?_ (sub_pos.2 hl).le
  rcases le_total 0 y with h | h
  · exact mul_nonneg h (sub_nonneg.2 (max_le (by linarith) (min_le_right _ _)))
  · rw [min_eq_right (h.trans hlc)]
    exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (le_max_right _ _))

/-- The ends are fixed. -/
theorem flatten_of_abs_eq (hl0 : 0 ≤ l) (hl : l < 1) (hy : |y| = c) : flatten l c y = y := by
  have hc : 0 ≤ c := hy ▸ abs_nonneg y
  have h1 : l * c ≤ c := mul_le_of_le_one_left hc hl.le
  have h0 : (1 - l) ≠ 0 := (sub_pos.2 hl).ne'
  have h2 : 0 ≤ l * c := mul_nonneg hl0 hc
  rw [flatten, div_eq_iff h0]
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy
    subst hy
    rw [min_eq_left h1, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h] at hy
    obtain rfl : y = -c := by linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- Continuous data give a continuous collapse. -/
theorem continuous_flatten {Y : Type*} [TopologicalSpace Y] {l c y : Y → ℝ} (hlc : Continuous l)
    (hc : Continuous c) (hy : Continuous y) (hl : ∀ a, l a < 1) :
    Continuous fun a => flatten (l a) (c a) (y a) :=
  (hy.sub ((hlc.mul hc).neg.max ((hlc.mul hc).min hy))).div (continuous_const.sub hlc)
    fun a => (sub_pos.2 (hl a)).ne'

/-- Finitely many points of the open disc are carried to finitely many points of the real axis
by a motion of the disc. -/
theorem exists_motion_onto_axis {Z : Finset ℂ} (hZ : ∀ z ∈ Z, ‖z‖ < 1) :
    ∃ (φ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) (T : Finset ℝ),
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) ∧ (∀ x ∈ T, |x| < 1) ∧
      ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ Z → (z : ℂ).im = 0 ∧ (z : ℂ).re ∈ T := by
  classical
  -- a direction in which no two of the points have the same position
  obtain ⟨t, ht⟩ := (((Z ×ˢ Z).image fun q : ℂ × ℂ =>
    -(q.1.re - q.2.re) / (q.1.im - q.2.im)).finite_toSet.infinite_compl).nonempty
  have hdist : ∀ a ∈ Z, ∀ b ∈ Z, a.re + t * a.im = b.re + t * b.im → a = b := by
    intro a ha b hb h
    by_cases him : a.im = b.im
    · exact Complex.ext (by rw [him] at h; linarith) him
    · refine absurd (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, b), Finset.mk_mem_product ha hb,
        ?_⟩)) ht
      show -(a.re - b.re) / (a.im - b.im) = t
      rw [div_eq_iff (sub_ne_zero.2 him)]
      linarith
  set θ : ℝ := ((1 : ℂ) - t * Complex.I).arg
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  have hv : ((1 : ℂ) - t * Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hre : ∀ a : ℂ, (e * a).re = (a.re + t * a.im) / ‖(1 : ℂ) - t * Complex.I‖ := fun a => by
    rw [he, exp_arg_mul_I hv, div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp
  have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  -- an inner disc with all the points
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ Z, ‖z‖ ≤ r := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    · obtain ⟨m, hm, hmax⟩ := Z.exists_max_image (fun z => ‖z‖) hne
      exact ⟨‖m‖, norm_nonneg m, hZ m hm, hmax⟩
  -- the turn of the inner disc
  set s : closedBall (0 : ℂ) 1 → ℝ := fun z => min 1 ((1 - ‖(z : ℂ)‖) / (1 - r)) with hs
  have hmem : ∀ z : closedBall (0 : ℂ) 1, Complex.exp (((-(θ * s z) : ℝ) : ℂ) * Complex.I) * z ∈
      closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_closedBall_zero_iff.1 z.2
  set φ₁ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk (by fun_prop) _⟩ with hφ₁
  have hfix₁ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ₁ z = z := fun z hz => Subtype.ext <| by
    simp [hφ₁, hs, hz]
  have hinner : ∀ z : closedBall (0 : ℂ) 1, (φ₁ z : ℂ) ∈ Z → (z : ℂ) = e * φ₁ z := fun z hz => by
    have h1 : ‖(φ₁ z : ℂ)‖ = ‖(z : ℂ)‖ := by
      simp only [hφ₁, ContinuousMap.coe_mk, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2 : s z = 1 := min_eq_left ((one_le_div (sub_pos.2 hr1)).2
      (by linarith [h1 ▸ hr _ hz]))
    simp only [hφ₁, ContinuousMap.coe_mk, he, h2, mul_one, ← mul_assoc, ← Complex.exp_add]
    simp
  -- the slide along the vertical chords
  set node : ℂ → ℝ := fun a => (e * a).re with hnode
  set goal : ℂ → ℝ := fun a => (e * a).im / √(1 - (e * a).re ^ 2) with hgoal
  have hinj : InjOn node (Z : Set ℂ) := fun a ha b hb h => by
    simp only [hnode, hre] at h
    exact hdist a ha b hb ((div_left_inj' (norm_ne_zero_iff.2 hv)).1 h)
  set P := Lagrange.interpolate Z node goal with hP
  have hgoal1 : ∀ a ∈ Z, 0 < √(1 - (e * a).re ^ 2) ∧ |goal a| < 1 := by
    intro a ha
    have h1 : ‖e * a‖ < 1 := by rw [norm_mul, hne, one_mul]; exact hZ a ha
    have h2 : (e * a).re * (e * a).re + (e * a).im * (e * a).im < 1 := by
      have := Complex.sq_norm (e * a)
      rw [normSq_apply] at this
      nlinarith [norm_nonneg (e * a)]
    have h3 : 0 < √(1 - (e * a).re ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg (e * a).im])
    refine ⟨h3, ?_⟩
    rw [hgoal, abs_div, abs_of_pos h3, div_lt_one h3, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  set k : closedBall (0 : ℂ) 1 → ℝ := fun z => max (-1) (min 1 (P.eval (z : ℂ).re)) with hk
  have hkb : ∀ z, |k z| ≤ 1 := fun z =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hkc : Continuous k :=
    continuous_const.max (continuous_const.min (P.continuous.comp (by fun_prop)))
  obtain ⟨φ₂, hfix₂, hφ₂⟩ := exists_vertical
    (h := fun z : closedBall (0 : ℂ) 1 =>
      (z : ℂ).im + k z * (√(1 - (z : ℂ).re ^ 2) - |(z : ℂ).im|))
    (by fun_prop)
    (fun z => by
      have h0 := sub_nonneg.2 (abs_im_le_chord z)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h0]
      linarith [mul_le_mul_of_nonneg_right (hkb z) h0])
    fun z hz => by simp [abs_im_eq_chord hz]
  refine ⟨φ₁.comp φ₂, Z.image node, fun z hz => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · rw [ContinuousMap.comp_apply, hfix₂ z hz, hfix₁ z hz]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    rw [norm_mul, hne, one_mul]
    exact hZ a ha
  · rw [ContinuousMap.comp_apply] at hz
    set a := (φ₁ (φ₂ z) : ℂ)
    have hea : (φ₂ z : ℂ) = e * a := hinner _ hz
    have hzre : (z : ℂ).re = node a := by
      rw [hnode, ← (hφ₂ z).1, hea]
    refine ⟨?_, Finset.mem_image.2 ⟨a, hz, hzre.symm⟩⟩
    obtain ⟨hc, hg⟩ := hgoal1 a hz
    have hka : k z = goal a := by
      simp only [hk, hzre]
      simp only [hP, Lagrange.eval_interpolate_at_node _ hinj hz]
      rw [min_eq_right (abs_lt.1 hg).2.le, max_eq_right (abs_lt.1 hg).1.le]
    have h := (hφ₂ z).2
    rw [hea, hka, hzre] at h
    have hmul : goal a * √(1 - node a ^ 2) = (e * a).im := div_mul_cancel₀ _ hc.ne'
    have h2 : (z : ℂ).im = goal a * |(z : ℂ).im| := by linear_combination -h + hmul.symm * 1
    have h3 := congrArg abs h2
    rw [abs_mul, abs_abs] at h3
    by_contra hne0
    exact absurd h3 (ne_of_gt (mul_lt_of_lt_one_left (abs_pos.2 hne0) hg))

/-- **Extension.**  A continuous function on the circle without zeros that does not wind and has
values in an open disc about the origin extends over the plane with the same two properties. -/
theorem exists_extension_of_hasWinding_zero {g : ℂ → ℂ} {ρ : ℝ}
    (hg : ContinuousOn g (sphere 0 1)) (hw : HasWinding g 0)
    (hρ : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ < ρ) :
    ∃ ψ : ℂ → ℂ, Continuous ψ ∧ (∀ z, ψ z ≠ 0) ∧ (∀ z, ‖ψ z‖ < ρ) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ψ z = g z := by
  have hne : ∀ z : ℂ, ‖z‖ = 1 → g z ≠ 0 := fun z hz => hw.ne_zero hz
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, hsum⟩ := hw
  set c := ϑ₁ (π / 2) - ϑ₂ (π / 2) with hc
  have htot : ϑ₂ (3 * π / 2) + c = ϑ₁ (-(π / 2)) := by
    simp only [Int.cast_zero, mul_zero] at hsum
    linarith
  have hexpc : Complex.exp (c * Complex.I) = 1 := by
    rw [hc, ofReal_sub, sub_mul, Complex.exp_sub,
      h₁ _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two),
      h₂ _ (left_mem_Icc.2 pi_div_two_le_three_pi_div_two), div_self]
    exact div_ne_zero (hne _ (norm_exp_ofReal_mul_I _)) (ofReal_ne_zero.2
      (norm_ne_zero_iff.2 (hne _ (norm_exp_ofReal_mul_I _))))
  set S := sphere (0 : ℂ) 1
  have hS : ∀ z : S, ‖(z : ℂ)‖ = 1 := fun z => mem_sphere_zero_iff_norm.1 z.2
  have hexp : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (z.arg * Complex.I) = z := fun z hz => by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  set ang : S → ℝ := fun z => if 0 ≤ (z : ℂ).re then ϑ₁ (z : ℂ).arg
    else ϑ₂ ((-(z : ℂ)).arg + π) + c with hang
  have hang_exp : ∀ z : S, Complex.exp (ang z * Complex.I) = g z / ‖g z‖ := fun z => by
    by_cases h : 0 ≤ (z : ℂ).re
    · simp only [hang, if_pos h]
      rw [h₁ _ (abs_le.1 (abs_arg_le_pi_div_two_iff.2 h)), hexp z (hS z)]
    · have h' : 0 ≤ (-(z : ℂ)).re := by rw [neg_re]; linarith
      have hm := abs_le.1 (abs_arg_le_pi_div_two_iff.2 h')
      simp only [hang, if_neg h]
      rw [ofReal_add, add_mul, Complex.exp_add, hexpc, mul_one,
        h₂ _ ⟨by linarith [hm.1], by linarith [hm.2]⟩, ofReal_add, add_mul, Complex.exp_add,
        hexp _ (by rw [norm_neg]; exact hS z), Complex.exp_pi_mul_I]
      simp
  have hang_c : Continuous ang := by
    have harg : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.re → ContinuousAt Complex.arg w := fun w hw hre =>
      continuousAt_arg (mem_slitPlane_of_norm_eq_one hw fun h => by
        rw [h] at hre; norm_num at hre)
    refine continuous_if_le continuous_const (by fun_prop) ?_ ?_ ?_
    · refine c₁.comp (fun z (hz : 0 ≤ (z : ℂ).re) => ?_)
        fun z hz => abs_le.1 (abs_arg_le_pi_div_two_iff.2 hz)
      exact ((harg _ (hS z) hz).comp continuousAt_subtype_val).continuousWithinAt
    · refine ContinuousOn.add (c₂.comp (fun z (hz : (z : ℂ).re ≤ 0) => ?_) fun z hz => ?_)
        continuousOn_const
      · exact ((ContinuousAt.comp (f := fun w : S => -(w : ℂ))
          (harg _ (by rw [norm_neg]; exact hS z) (by rw [neg_re]; linarith))
            continuous_subtype_val.neg.continuousAt).add continuousAt_const).continuousWithinAt
      · have hm := abs_le.1 (abs_arg_le_pi_div_two_iff.2
          (show 0 ≤ (-(z : ℂ)).re by rw [neg_re]; exact neg_nonneg.2 hz))
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · intro z hz
      have h1 := Complex.sq_norm (z : ℂ)
      rw [hS z, normSq_apply, ← hz] at h1
      have hz' : (z : ℂ) = Complex.I ∨ (z : ℂ) = -Complex.I := by
        rcases mul_self_eq_one_iff.1 (show (z : ℂ).im * (z : ℂ).im = 1 by linarith) with h | h
        · exact Or.inl (Complex.ext (by simp [← hz]) (by simp [h]))
        · exact Or.inr (Complex.ext (by simp [← hz]) (by simp [h]))
      rcases hz' with h | h <;> rw [h]
      · rw [arg_I, arg_neg_I, neg_add_eq_sub, sub_half]
        exact (sub_add_cancel (ϑ₁ (π / 2)) _).symm.trans (by rw [hc]; ring)
      · rw [neg_neg, arg_I, arg_neg_I, show π / 2 + π = 3 * π / 2 by ring]
        exact htot.symm
  have hgS : Continuous fun z : S => g z := hg.comp_continuous continuous_subtype_val fun z => z.2
  have hpos : ∀ z : S, ‖g z‖ ≠ 0 := fun z => norm_ne_zero_iff.2 (hne z (hS z))
  set L : C(S, ℂ) := ⟨fun z => (Real.log ‖g z‖ : ℂ) + ang z * Complex.I,
    (continuous_ofReal.comp (hgS.norm.log hpos)).add
      ((continuous_ofReal.comp hang_c).mul continuous_const)⟩ with hL
  obtain ⟨E, hE⟩ := L.exists_restrict_eq isClosed_sphere
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hg.norm
  set M := Real.log ‖g z₀‖
  refine ⟨fun z => Complex.exp (((min (E z).re M : ℝ) : ℂ) + ((E z).im : ℂ) * Complex.I),
    by fun_prop, fun z => Complex.exp_ne_zero _, fun z => ?_, fun z hz => ?_⟩
  · rw [Complex.norm_exp]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero, add_zero]
    calc Real.exp (min (E z).re M) ≤ Real.exp M := Real.exp_le_exp.2 (min_le_right _ _)
      _ = ‖g z₀‖ := Real.exp_log (norm_pos_iff.2 (hne z₀ (mem_sphere_zero_iff_norm.1 hz₀)))
      _ < ρ := hρ z₀ (mem_sphere_zero_iff_norm.1 hz₀)
  · have hEz : E z = L ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ :=
      DFunLike.congr_fun hE ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    have hlog : Real.log ‖g z‖ ≤ M := Real.log_le_log (norm_pos_iff.2 (hne z hz))
      (hmax (mem_sphere_zero_iff_norm.2 hz))
    simp only [hEz, hL, ContinuousMap.coe_mk, add_re, add_im, ofReal_re, ofReal_im, mul_re,
      mul_im, I_re, I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one,
      min_eq_left hlog]
    rw [Complex.exp_add, hang_exp, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne z hz)),
      mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z hz)))]

end FloerAnalysis.DivisorAvoid

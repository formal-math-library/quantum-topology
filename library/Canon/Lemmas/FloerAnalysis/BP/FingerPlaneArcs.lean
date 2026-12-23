/-
The common points and the sides of two overlapping round discs.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerPlane
import Canon.Lemmas.FloerAnalysis.NICE.ModelArcs

/-!
# Sides and corners of two overlapping discs

The circles of radius one about `± 1 / 2` meet in two points on the imaginary axis.  The part of
the disc of radius `7 / 5` about `-1 / 2` outside both is connected.  The two parts of the unit
circle cut out by a vertical line are arcs.

## Main definitions

* `FloerAnalysis.BP.crossPoint`: the upper common point.
* `FloerAnalysis.BP.outerSet`: the part outside both discs.

## Main results

* `FloerAnalysis.BP.sphere_inter_sphere`: the common points.
* `FloerAnalysis.BP.mem_arc_iff_re`: the arcs.
* `FloerAnalysis.BP.isPreconnected_outerSet`: the part outside is connected.
-/

open Set Metric Filter Topology FloerAnalysis.NICE
open scoped Real

noncomputable section

namespace FloerAnalysis.BP

/-- The upper common point of the two circles. -/
def crossPoint : ℂ :=
  ⟨0, √3 / 2⟩

/-- The part of the disc of radius `7 / 5` about `-1 / 2` outside both closed discs. -/
def outerSet : Set ℂ :=
  (ball (-(1 / 2)) (7 / 5) \ closedBall (-(1 / 2)) 1) \ closedBall (1 / 2) 1

/-- The square of the height of the upper common point. -/
theorem crossPoint_im_sq : crossPoint.im ^ 2 = 3 / 4 := by
  show (√3 / 2) ^ 2 = 3 / 4
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The two circles meet in two points. -/
theorem sphere_inter_sphere :
    sphere (-(1 / 2) : ℂ) 1 ∩ sphere (1 / 2) 1 = {crossPoint, -crossPoint} ∧
      crossPoint ≠ -crossPoint := by
  have e1 : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hsq := crossPoint_im_sq
  refine ⟨?_, fun h => ?_⟩
  · rw [e1, e2]
    ext z
    simp only [mem_inter_iff, mem_balls_real, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hre : z.re = 0 := by linarith
      rw [hre] at h1
      rcases eq_or_eq_neg_of_sq_eq_sq z.im crossPoint.im (by linarith) with h | h
      · exact Or.inl (Complex.ext hre h)
      · exact Or.inr (Complex.ext (by simp [hre, crossPoint]) (by simpa using h))
    · rintro (rfl | rfl)
      · rw [show crossPoint.re = 0 from rfl, hsq]; norm_num
      · rw [Complex.neg_re, Complex.neg_im, neg_sq, show crossPoint.re = 0 from rfl, hsq]; norm_num
  · have h' := congrArg Complex.im h
    rw [Complex.neg_im] at h'
    have h0 : crossPoint.im = 0 := by linarith
    rw [h0] at hsq
    norm_num at hsq

/-- The coordinates of a point of the unit circle. -/
theorem circlePoint_coord (t : ℝ) : (circlePoint t).re = Real.cos t :=
  Complex.exp_ofReal_mul_I_re t

/-- The unit circle cut by the line at `cos α` into two arcs. -/
theorem mem_arc_iff_re {α : ℝ} (h0 : 0 < α) (hπ : α < π) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (ζ ∈ arc (-α) α ↔ Real.cos α ≤ ζ.re) ∧
      (ζ ∈ arc α (2 * π - α) ↔ ζ.re ≤ Real.cos α) := by
  have hζ' : circlePoint ζ.arg = ζ := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ, mem_sphere_zero_iff_norm.1 hζ,
      Complex.ofReal_one, one_mul]
    rfl
  have hre : ζ.re = Real.cos |ζ.arg| := by rw [Real.cos_abs, ← circlePoint_coord, hζ']
  have habs : |ζ.arg| ∈ Icc (0 : ℝ) π := ⟨abs_nonneg _, Complex.abs_arg_le_pi ζ⟩
  have hα : α ∈ Icc (0 : ℝ) π := ⟨h0.le, hπ.le⟩
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    rw [circlePoint_coord, ← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ.le (abs_le.2 ht)
  · refine ⟨ζ.arg, abs_le.1 ?_, hζ'⟩
    rw [hre] at h
    exact (Real.strictAntiOn_cos.le_iff_ge hα habs).1 h
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    rw [circlePoint_coord]
    rcases le_total t π with hle | hle
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le hle ht
    · rw [← Real.cos_two_pi_sub t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) (by linarith)
  · rw [hre] at h
    have hge : α ≤ |ζ.arg| := (Real.strictAntiOn_cos.le_iff_ge habs hα).1 h
    rcases le_total 0 ζ.arg with hs | hs
    · rw [abs_of_nonneg hs] at hge habs
      exact ⟨ζ.arg, ⟨hge, by linarith [habs.2]⟩, hζ'⟩
    · rw [abs_of_nonpos hs] at hge habs
      exact ⟨ζ.arg + 2 * π, ⟨by linarith [habs.2], by linarith⟩,
        by rw [circlePoint_add_two_pi, hζ']⟩

/-- The point `-9 / 5` is outside both discs. -/
theorem neg_nine_fifths_mem_outerSet : (-(9 / 5) : ℂ) ∈ outerSet := by
  rw [show (-(9 / 5) : ℂ) = ((-(9 / 5) : ℝ) : ℂ) by norm_num]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    simp only [mem_ball_iff_norm, mem_closedBall_iff_norm,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_neg,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] <;>
    norm_num

/-- **The part outside both discs is connected**: turning about `-1 / 2` towards the left keeps
it. -/
theorem isPreconnected_outerSet : IsPreconnected outerSet := by
  refine isPreconnected_of_forall (-(9 / 5) : ℂ) fun w hw => ?_
  set u : ℂ := w + 1 / 2 with hu
  obtain ⟨⟨h7, h1⟩, h2⟩ := hw
  rw [mem_ball_iff_norm, sub_neg_eq_add] at h7
  rw [mem_closedBall_iff_norm, sub_neg_eq_add, not_le] at h1
  rw [mem_closedBall_iff_norm, not_le] at h2
  change ‖u‖ < 7 / 5 at h7
  change 1 < ‖u‖ at h1
  obtain ⟨τ, hτ, hθ⟩ : ∃ τ : ℝ, (τ = π ∨ τ = -π) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Real.cos ((1 - s) * u.arg + s * τ) ≤ Real.cos u.arg := by
    have hb := abs_le.1 (Complex.abs_arg_le_pi u)
    rcases le_total 0 u.arg with h | h
    · exact ⟨π, Or.inl rfl, fun s hs => Real.cos_le_cos_of_nonneg_of_le_pi h
        (by nlinarith [hs.1, hs.2, hb.2]) (by nlinarith [hs.1, hs.2, hb.2])⟩
    · refine ⟨-π, Or.inr rfl, fun s hs => ?_⟩
      rw [← Real.cos_neg u.arg, ← Real.cos_neg ((1 - s) * u.arg + s * -π)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.2 h)
        (by nlinarith [hs.1, hs.2, hb.1]) (by nlinarith [hs.1, hs.2, hb.1])
  set g : ℝ → ℂ := fun s => -(1 / 2) + ‖u‖ * Complex.exp (((1 - s) * u.arg + s * τ : ℝ) * Complex.I)
    with hg
  have hg0 : g 0 = w := by
    simp only [hg, sub_zero, one_mul, zero_mul, add_zero, Complex.norm_mul_exp_arg_mul_I, hu]
    ring
  have hg1 : g 1 = ((-(1 / 2) - ‖u‖ : ℝ) : ℂ) := by
    have : Complex.exp ((τ : ℂ) * Complex.I) = -1 := by
      rcases hτ with rfl | rfl
      · exact Complex.exp_pi_mul_I
      · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    simp only [hg, sub_self, zero_mul, one_mul, zero_add, this]
    push_cast
    ring
  have hgm : MapsTo g (Icc 0 1) outerSet := by
    intro s hs
    have hn : ‖g s + 1 / 2‖ = ‖u‖ := by
      simp only [hg]
      rw [show -(1 / 2 : ℂ) + _ + 1 / 2 = _ from neg_add_cancel_comm _ _, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    have hre : (g s + 1 / 2).re ≤ u.re := by
      simp only [hg]
      rw [show -(1 / 2 : ℂ) + _ + 1 / 2 = _ from neg_add_cancel_comm _ _, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, ← Complex.norm_mul_cos_arg u]
      exact mul_le_mul_of_nonneg_left (hθ s hs) (norm_nonneg u)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_norm, sub_neg_eq_add, hn]; exact h7
    · rw [mem_closedBall_iff_norm, sub_neg_eq_add, not_le, hn]; exact h1
    · rw [mem_closedBall_iff_norm, not_le]
      have e : ∀ v : ℂ, ‖v - 1 / 2‖ ^ 2 = ‖v + 1 / 2‖ ^ 2 - 2 * (v + 1 / 2).re + 1 := fun v => by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im]
        norm_num
        ring
      have h3 := e w
      have h4 := e (g s)
      rw [hn] at h4
      change _ = ‖u‖ ^ 2 - 2 * u.re + 1 at h3
      nlinarith [norm_nonneg (g s - 1 / 2)]
  have hseg : segment ℝ (-(9 / 5) : ℂ) (g 1) ⊆ outerSet := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rw [hg1, show (-(9 / 5) : ℂ) = ((-(9 / 5) : ℝ) : ℂ) by norm_num]
    rw [Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    set v := a * -(9 / 5) + b * (-(1 / 2) - ‖u‖) with hv
    have hv1 : v < -(3 / 2) := by
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simp only [hv]; linarith
      · simp only [hv]; nlinarith
    have hv2 : -(19 / 10) < v := by
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simp only [hv]; linarith
      · simp only [hv]; nlinarith
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp only [mem_ball_iff_norm, mem_closedBall_iff_norm, not_le,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_neg,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    · rw [abs_lt]; constructor <;> linarith
    · rw [lt_abs]; exact Or.inr (by linarith)
    · rw [lt_abs]; exact Or.inr (by linarith)
  have hcont : Continuous g := by
    simp only [hg]; fun_prop
  refine ⟨segment ℝ (-(9 / 5) : ℂ) (g 1) ∪ g '' Icc 0 1,
    union_subset hseg hgm.image_subset, Or.inl (left_mem_segment ℝ _ _),
    Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, hg0⟩, ?_⟩
  exact (convex_segment _ _).isPreconnected.union (g 1) (right_mem_segment ℝ _ _)
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ (isPreconnected_Icc.image g hcont.continuousOn)

end FloerAnalysis.BP

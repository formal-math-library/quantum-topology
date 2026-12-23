/-
Chords of the unit circle as curves in the disc.
-/
import Canon.BarNatan.CylinderCobordism
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Chords of the unit circle

The straight chord between two points of the unit circle is a smooth curve in the closed unit disc
which is transverse to the circle, and so is a circle inside the disc.  Two chords are disjoint
when the ends of the second lie on one side of the first.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.side a b z`: on which side of the line through `a` and `b` the point
  `z` lies.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isNeatCurve_segment`: chords.
* `ComparisonTheorems.WehrliEmbedded.isNeatCurve_sphere`: circles.
* `ComparisonTheorems.WehrliEmbedded.isNeatCurve_iUnion`: finitely many disjoint closed curves.
* `ComparisonTheorems.WehrliEmbedded.disjoint_segment`: disjoint chords.
-/

open Set Metric Function BarNatan.CylinderCobordism
open scoped ContDiff ComplexConjugate

namespace ComparisonTheorems.WehrliEmbedded

/-- Twice the signed area of the triangle with the corners `a`, `b` and `z`: it is positive when `z`
lies to the left of the line from `a` to `b`, and zero when `z` lies on this line. -/
def side (a b z : ℂ) : ℝ := (conj (b - a) * (z - a)).im

/-- The signed area in coordinates. -/
theorem side_eq (a b z : ℂ) :
    side a b z = (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re) := by
  simp only [side, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Rotating the corners of a triangle does not change its signed area. -/
theorem side_rotate (a b c : ℂ) : side b c a = side a b c := by
  simp only [side_eq]
  ring

/-- Exchanging two corners of a triangle changes the sign of its area. -/
theorem side_swap (a b c : ℂ) : side a c b = -side a b c := by
  simp only [side_eq]
  ring

/-- The derivative of the signed area in the last corner. -/
theorem fderiv_side_apply (a b z v : ℂ) :
    fderiv ℝ (side a b) z v = (b.re - a.re) * v.im - (b.im - a.im) * v.re := by
  have h : HasFDerivAt (side a b) (Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj (b - a))) z :=
    (Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj (b - a))).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const a)
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.imCLM_apply,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The signed area is a smooth function of the last corner. -/
theorem contDiff_side (a b : ℂ) : ContDiff ℝ ∞ (side a b) :=
  (Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj (b - a))).contDiff.comp
    (contDiff_id.sub contDiff_const)

/-- The chord between two points of the unit circle is the part in the closed disc of the line
through them. -/
theorem mem_segment_iff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) {z : ℂ} :
    z ∈ segment ℝ a b ↔ ‖z‖ ≤ 1 ∧ side a b z = 0 := by
  constructor
  · intro hz
    have h1 := (convex_closedBall (0 : ℂ) 1).segment_subset (mem_closedBall_zero_iff.2 ha.le)
      (mem_closedBall_zero_iff.2 hb.le) hz
    refine ⟨mem_closedBall_zero_iff.1 h1, ?_⟩
    obtain ⟨s, t, -, -, hst, rfl⟩ := hz
    obtain rfl : s = 1 - t := by linarith
    simp only [side_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rintro ⟨hz, h0⟩
    have ha2 : a.re ^ 2 + a.im ^ 2 = 1 := by
      have := Complex.sq_norm a
      rw [Complex.normSq_apply, ha] at this
      linarith
    have hb2 : b.re ^ 2 + b.im ^ 2 = 1 := by
      have := Complex.sq_norm b
      rw [Complex.normSq_apply, hb] at this
      linarith
    have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg z]
    rw [side_eq] at h0
    set d : ℝ := (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 with hd
    have hd0 : 0 < d := by
      rcases eq_or_ne a.re b.re with h | h
      · have h' : a.im ≠ b.im := fun h' => hab (Complex.ext h h')
        have := sq_pos_of_ne_zero (sub_ne_zero.2 h'.symm)
        nlinarith [sq_nonneg (b.re - a.re)]
      · have := sq_pos_of_ne_zero (sub_ne_zero.2 h.symm)
        nlinarith [sq_nonneg (b.im - a.im)]
    set t : ℝ := ((b.re - a.re) * (z.re - a.re) + (b.im - a.im) * (z.im - a.im)) / d with ht
    have htd : t * d = (b.re - a.re) * (z.re - a.re) + (b.im - a.im) * (z.im - a.im) :=
      div_mul_cancel₀ _ hd0.ne'
    have hre : z.re = a.re + t * (b.re - a.re) := by
      refine mul_right_cancel₀ hd0.ne' ?_
      have : (a.re + t * (b.re - a.re)) * d = a.re * d + t * d * (b.re - a.re) := by ring
      rw [this, htd, hd]
      linear_combination -(b.im - a.im) * h0
    have him : z.im = a.im + t * (b.im - a.im) := by
      refine mul_right_cancel₀ hd0.ne' ?_
      have : (a.im + t * (b.im - a.im)) * d = a.im * d + t * d * (b.im - a.im) := by ring
      rw [this, htd, hd]
      linear_combination (b.re - a.re) * h0
    have key : 0 ≤ t * (1 - t) := by
      have h1 : t * (1 - t) * d = 1 - (z.re ^ 2 + z.im ^ 2) := by
        rw [hre, him, hd]
        linear_combination (1 - t) * ha2 + t * hb2
      exact nonneg_of_mul_nonneg_left (h1 ▸ sub_nonneg.2 hz2) hd0
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : t ≤ 1 := by nlinarith
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hre]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, him]
      ring

/-- **Chords.**  The straight chord between two points of the unit circle is a smooth curve in the
disc, transverse to the circle. -/
theorem isNeatCurve_segment {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    IsNeatCurve (segment ℝ a b) := by
  have hn : ∀ {z : ℂ}, ‖z‖ = 1 → z.re * z.re + z.im * z.im = 1 := fun {z} hz => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hd : (b.re - a.re) * (b.re - a.re) + (b.im - a.im) * (b.im - a.im) ≠ 0 := fun h => by
    have h1 : b.re - a.re = 0 := by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)]
    have h2 : b.im - a.im = 0 := by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)]
    exact hab (Complex.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 h2).symm)
  -- off the points of the circle where the tangent is parallel to the chord
  set U : Set ℂ := {q | ‖q‖ < 1} ∪ {q | (b.re - a.re) * q.re + (b.im - a.im) * q.im ≠ 0}
  have hUo : IsOpen U := (isOpen_lt continuous_norm continuous_const).union
    (isOpen_ne_fun (by fun_prop) continuous_const)
  intro p hp
  refine ⟨U, side a b, hUo, ?_, contDiff_side a b, fun q hq => ?_, ?_⟩
  · rcases eq_or_ne p a with rfl | hpa
    · exact Or.inr fun h => hd (by linear_combination -2 * h + hn hb - hn ha)
    rcases eq_or_ne p b with rfl | hpb
    · exact Or.inr fun h => hd (by linear_combination 2 * h + hn ha - hn hb)
    · exact Or.inl (mem_ball_zero_iff.1 (openSegment_subset_ball_of_ne
        (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hb.le) hab
        (mem_openSegment_of_ne_left_right hpa.symm hpb.symm hp)))
  · by_cases h1 : ‖q‖ = 1
    · refine ⟨Complex.I * q, fun _ => ?_, ?_⟩
      · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring
      · have h2 : (b.re - a.re) * q.re + (b.im - a.im) * q.im ≠ 0 := hq.resolve_left (by simp [h1])
        rw [fderiv_side_apply]
        convert h2 using 1
        simp
    · refine ⟨Complex.I * (b - a), fun h => absurd h h1, ?_⟩
      rw [fderiv_side_apply]
      convert hd using 1
      simp
      ring
  · ext q
    rw [mem_inter_iff, mem_segment_iff ha hb hab, mem_ofPred_eq, mem_closedBall_zero_iff]
    tauto

/-- **Circles.**  A circle inside the disc is a smooth curve in the disc. -/
theorem isNeatCurve_sphere {w : ℂ} {r : ℝ} (hr : 0 < r) (h : sphere w r ⊆ ball 0 1) :
    IsNeatCurve (sphere w r) := by
  refine fun p hp => ⟨ball 0 1 ∩ {w}ᶜ, fun z => ‖z - w‖ ^ 2 - r ^ 2,
    isOpen_ball.inter isOpen_compl_singleton, ⟨h hp, ne_of_mem_sphere hp hr.ne'⟩,
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const, fun q hq => ?_, ?_⟩
  · refine ⟨q - w, fun h1 => absurd (mem_ball_zero_iff.1 hq.1) (by simp [h1]), ?_⟩
    have h1 : HasFDerivAt (fun z : ℂ => ‖z - w‖ ^ 2 - r ^ 2)
        (2 • (innerSL ℝ (q - w)).comp (ContinuousLinearMap.id ℝ ℂ)) q :=
      (((hasFDerivAt_id q).sub_const w).norm_sq).sub_const (r ^ 2)
    rw [h1.fderiv, ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
    exact smul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hq.2)))
  · ext q
    have h1 : ‖q - w‖ ^ 2 - r ^ 2 = 0 ↔ q ∈ sphere w r := by
      rw [sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hr.le, mem_sphere_iff_norm]
    rw [mem_ofPred_eq, h1]
    exact ⟨fun hq => ⟨hq.2, ball_subset_closedBall hq.2.1, hq.1⟩, fun hq => ⟨hq.2.2, hq.1⟩⟩

/-- Finitely many disjoint closed curves in the disc form one curve. -/
theorem isNeatCurve_iUnion {ι : Type*} [Finite ι] {T : ι → Set ℂ} (hc : ∀ i, IsClosed (T i))
    (hd : Pairwise (Disjoint on T)) (h : ∀ i, IsNeatCurve (T i)) : IsNeatCurve (⋃ i, T i) := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := h i p hi
  refine ⟨U ∩ (⋃ j : {j // j ≠ i}, T j)ᶜ, g,
    hU.inter (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hc j).isOpen_compl,
    ⟨hpU, fun h1 => ?_⟩, hg, fun q hq => hv q hq.1, ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    exact (hd j.2).le_bot ⟨hj, hi⟩
  · ext q
    have h1 : q ∈ T i ∩ U ↔ q ∈ U ∧ q ∈ closedBall (0 : ℂ) 1 ∧ g q = 0 := Set.ext_iff.1 heq q
    constructor
    · rintro ⟨hq, hqU, hqi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      obtain rfl : j = i := by
        by_contra hji
        exact hqi (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
      exact ⟨⟨hqU, hqi⟩, (h1.1 ⟨hj, hqU⟩).2⟩
    · rintro ⟨hq, hq'⟩
      exact ⟨mem_iUnion.2 ⟨i, (h1.2 ⟨hq.1, hq'⟩).1⟩, hq⟩

/-- Two chords are disjoint when the ends of the second lie on one side of the first. -/
theorem disjoint_segment {a b c d : ℂ} (h : 0 < side a b c * side a b d) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  obtain ⟨s', t', hs', ht', hst', h1⟩ := hz'
  obtain rfl : s = 1 - t := by linarith
  obtain rfl : s' = 1 - t' := by linarith
  have h2 : (1 - t') * side a b c + t' * side a b d = 0 := by
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    simp only [side_eq]
    linear_combination (b.re - a.re) * him - (b.im - a.im) * hre
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases ht'.eq_or_lt with rfl | h5 <;> nlinarith

end ComparisonTheorems.WehrliEmbedded

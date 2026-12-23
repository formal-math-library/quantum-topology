/-
Discs in a tube between an arc at variable radius and an arc of a parallel of the boundary torus.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discs between two arcs over an interval

A function `G` which vanishes at the ends of an interval and nowhere inside bounds with the axis a
lens.  The closed unit disc is sent onto it with the upper half of the circle on the axis and the
lower half on the graph; in a tube this gives discs between two arcs with common end points.

## Main definitions and results

* `FloerAnalysis.Link.lens G z`: the height of the image of `z`;
* `FloerAnalysis.Link.exists_arcDisc`: the discs in a tube.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold Topology Real

namespace FloerAnalysis.Link

variable {G : ℝ → ℝ}

/-- The height of the image of a point of the disc in the lens under the graph of `G`. -/
def lens (G : ℝ → ℝ) (z : ℂ) : ℝ :=
  G z.re * ((√(1 - z.re ^ 2) - z.im) / (2 * √(1 - z.re ^ 2)))

/-- The imaginary part of a point of the disc is at most half the chord through it. -/
theorem abs_im_le_sqrt {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.im| ≤ √(1 - z.re ^ 2) := by
  refine Real.abs_le_sqrt ?_
  have h : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg z]

/-- The share of the height lies between zero and one. -/
theorem div_mem_Icc {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (√(1 - z.re ^ 2) - z.im) / (2 * √(1 - z.re ^ 2)) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_im_le_sqrt hz)
  refine ⟨div_nonneg (by linarith) (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩

/-- Inside the interval the half chord is positive. -/
theorem sqrt_one_sub_sq_pos {p : ℝ} (hp : |p| < 1) : 0 < √(1 - p ^ 2) :=
  Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one p).2 hp))

/-- The height is continuous on the disc. -/
theorem continuous_lens (hG : Continuous G) (h0 : ∀ p, |p| = 1 → G p = 0) :
    Continuous fun z : closedBall (0 : ℂ) 1 => lens G z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hz := mem_closedBall_zero_iff.1 z.2
  rcases ((Complex.abs_re_le_norm _).trans hz).lt_or_eq with h | h
  · refine ((hG.comp (Complex.continuous_re.comp continuous_subtype_val)).continuousAt.mul
      (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
    have := sqrt_one_sub_sq_pos h
    positivity
  · show Tendsto _ _ (𝓝 (lens G (z : ℂ)))
    rw [show lens G z = 0 by simp [lens, h0 _ h]]
    refine squeeze_zero_norm (a := fun z : closedBall (0 : ℂ) 1 => |G (z : ℂ).re|) (fun z' => ?_) ?_
    · obtain ⟨h1, h2⟩ := div_mem_Icc (mem_closedBall_zero_iff.1 z'.2)
      rw [lens, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      exact mul_le_of_le_one_right (abs_nonneg _) h2
    · have h' := (hG.comp (Complex.continuous_re.comp continuous_subtype_val)).abs.tendsto z
      simpa [h0 _ h] using h'

variable (h0 : ∀ p, |p| = 1 → G p = 0) (h1 : ∀ p, |p| < 1 → G p ≠ 0)
include h0 h1

/-- The height is zero exactly on the upper half of the circle. -/
theorem lens_eq_zero_iff {z : ℂ} (hz : ‖z‖ ≤ 1) : lens G z = 0 ↔ ‖z‖ = 1 ∧ 0 ≤ z.im := by
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rcases ((Complex.abs_re_le_norm _).trans hz).lt_or_eq with h | h
  · have hh := sqrt_one_sub_sq_pos h
    have hs : √(1 - z.re ^ 2) ^ 2 = 1 - z.re ^ 2 :=
      Real.sq_sqrt (by nlinarith [abs_nonneg z.re, sq_abs z.re])
    rw [lens, mul_eq_zero, or_iff_right (h1 _ h), div_eq_zero_iff, or_iff_left (by positivity),
      sub_eq_zero]
    constructor
    · intro e
      refine ⟨?_, e ▸ hh.le⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← hn, ← e, hs]
      ring
    · rintro ⟨e, hq⟩
      rw [← sq_eq_sq₀ hh.le hq, hs]
      rw [e] at hn
      linarith
  · have hi : z.im = 0 := by
      have := abs_im_le_sqrt hz
      rw [← sq_abs z.re, h] at this
      simpa using this
    rw [hi, lens, h0 _ h, zero_mul]
    refine iff_of_true rfl ⟨?_, le_rfl⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← hn, hi, ← sq_abs z.re, h]
    norm_num

/-- The height is on the graph exactly on the lower half of the circle. -/
theorem lens_eq_apply_iff {z : ℂ} (hz : ‖z‖ ≤ 1) :
    lens G z = G z.re ↔ ‖z‖ = 1 ∧ z.im ≤ 0 := by
  have key : lens G z + lens G (starRingEnd ℂ z) = G z.re := by
    rcases ((Complex.abs_re_le_norm _).trans hz).lt_or_eq with h | h
    · have hh := sqrt_one_sub_sq_pos h
      simp only [lens, Complex.conj_re, Complex.conj_im]
      field_simp
      ring
    · simp [lens, h0 _ h]
  have h := lens_eq_zero_iff h0 h1 (z := starRingEnd ℂ z) (by rwa [RCLike.norm_conj])
  rw [RCLike.norm_conj, Complex.conj_im, neg_nonneg] at h
  rw [← h]
  constructor <;> intro e <;> linarith

omit h0 in
/-- A point of the disc is determined by its real part and its height. -/
theorem eq_of_lens_eq {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) (hre : z.re = z'.re)
    (h : lens G z = lens G z') : z = z' := by
  refine Complex.ext hre ?_
  rcases ((Complex.abs_re_le_norm _).trans hz).lt_or_eq with h' | h'
  · have hh := sqrt_one_sub_sq_pos h'
    rw [lens, lens, ← hre] at h
    have := mul_left_cancel₀ (h1 _ h') h
    rw [div_left_inj' (by positivity)] at this
    linarith
  · have e : ∀ {y : ℂ}, ‖y‖ ≤ 1 → |y.re| = 1 → y.im = 0 := fun {y} hy hy1 => by
      have := abs_im_le_sqrt hy
      rw [← sq_abs y.re, hy1] at this
      simpa using this
    rw [e hz h', e hz' (hre ▸ h')]

omit h0 h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- **The discs in a tube**: over an interval shorter than a turn the lens under the graph of `G`,
along the parallel at the angle of `v`, is an embedded disc. -/
theorem exists_arcDisc (T : Knot.Tube L) (i : Fin n) (v : Circle) (c : ℝ) {r : ℝ} (hr : 0 < r)
    (hrπ : r < π) (hG : Continuous G) (h0 : ∀ p, |p| = 1 → G p = 0)
    (h1 : ∀ p, |p| < 1 → G p ≠ 0) :
    ∃ D : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧
      ∀ z : closedBall (0 : ℂ) 1,
        D z = T i (c + r * (z : ℂ).re, ((1 + lens G z : ℝ) : ℂ) * (v : ℂ)) := by
  refine ⟨_, (Continuous.isClosedEmbedding (f := fun z : closedBall (0 : ℂ) 1 =>
    T i (c + r * (z : ℂ).re, ((1 + lens G z : ℝ) : ℂ) * (v : ℂ))) ?_ fun z z' e => ?_).isEmbedding,
    fun z => rfl⟩
  · exact (T.continuous i).comp ((Continuous.prodMk (by fun_prop))
      ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_lens hG h0))).mul
        continuous_const))
  · obtain ⟨-, hv, k, hk⟩ := T.injective e
    have hz := mem_closedBall_zero_iff.1 z.2
    have hz' := mem_closedBall_zero_iff.1 z'.2
    obtain ⟨a1, a2⟩ := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans hz)
    obtain ⟨b1, b2⟩ := abs_le.1 ((Complex.abs_re_le_norm (z' : ℂ)).trans hz')
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    have hk1' : k < 1 := by exact_mod_cast hk1
    have hk2' : (-1 : ℤ) < k := by exact_mod_cast hk2
    obtain rfl : k = 0 := by omega
    have hre : (z : ℂ).re = (z' : ℂ).re := by
      refine mul_left_cancel₀ hr.ne' ?_
      simp at hk
      linarith
    exact Subtype.ext (eq_of_lens_eq h1 hz hz' hre (add_left_cancel
      (Complex.ofReal_inj.1 (mul_right_cancel₀ v.coe_ne_zero hv))))

end FloerAnalysis.Link

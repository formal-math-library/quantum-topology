/-
The strip coordinate at an end, moved by a translation of the half plane that fixes the end.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds
import Canon.Lemmas.HeegaardFloer.StripMap

/-!
# Moved coordinates at a vertex

The automorphisms of the disc that fix the end `-i` are, in the half plane, the maps
`h ↦ k h + δ`, and the strip coordinate composed with one depends only on `δ / k`.  So a vertex
has a one-parameter family of coordinates `vertexCoordinate δ w`, defined near the vertex; they
are smooth in `δ` and `w` together.  The plumbings at the two ends of the modulus of a rectangle
use two of them at one vertex.

## Main results

* `FloerAnalysis.vertexCoordinate`, `FloerAnalysis.vertexCoordinate_zero`.
* `FloerAnalysis.vertexCoordinate_mem_Icc`, `FloerAnalysis.contDiffOn_vertexCoordinate`.
* `FloerAnalysis.halfPlanePoint_add_ne_zero_of_norm_lt`: the coordinate is defined near the end.
* `FloerAnalysis.mem_incomingEnd_of_norm_lt`, `FloerAnalysis.mem_outgoingEnd_of_norm_lt`: the
  ends contain discs about their points at infinity.
-/

open Complex Set HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The strip coordinate of the translate by `δ`, in the half plane, of the point `w`. -/
def vertexCoordinate (δ : ℝ) (w : ℂ) : ℝ :=
  arg (halfPlanePoint w + δ) / π

/-- Without a translation it is the strip coordinate. -/
theorem vertexCoordinate_zero (w : ℂ) : vertexCoordinate 0 w = stripCoordinate w := by
  simp [vertexCoordinate, stripCoordinate, halfPlanePoint]

/-- A positive multiple has the coordinate of the point itself. -/
theorem vertexCoordinate_eq_of_halfPlanePoint {δ k : ℝ} (hk : 0 < k) {w w' : ℂ}
    (h : halfPlanePoint w' = (k : ℂ) * halfPlanePoint w + (k * δ : ℝ)) :
    stripCoordinate w' = vertexCoordinate δ w := by
  rw [← vertexCoordinate_zero, vertexCoordinate, vertexCoordinate, h, ofReal_zero, add_zero,
    ofReal_mul, ← mul_add, arg_real_mul _ hk]

/-- The point of the half plane of a point of the disc has non-negative imaginary part. -/
theorem im_halfPlanePoint_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (halfPlanePoint w).im := by
  rw [im_halfPlanePoint]
  refine div_nonneg ?_ (normSq_nonneg _)
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

/-- Where the translate is not zero the coordinate lies in `[0, 1]`. -/
theorem vertexCoordinate_mem_Icc (δ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    vertexCoordinate δ w ∈ Icc (0 : ℝ) 1 := by
  have h : 0 ≤ arg (halfPlanePoint w + δ) :=
    arg_nonneg_iff.2 (by simpa using im_halfPlanePoint_nonneg hw)
  exact ⟨div_nonneg h Real.pi_pos.le, (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩

/-- Near the end the translate is not zero. -/
theorem halfPlanePoint_add_ne_zero_of_norm_lt {δ : ℝ} {w : ℂ} (hw : w ≠ -I)
    (h : ‖w + I‖ * (|δ| + 1) < 1) : halfPlanePoint w + δ ≠ 0 := fun h0 => by
  have hd := one_sub_I_mul_ne_zero hw
  have h1 : ‖halfPlanePoint w‖ = |δ| := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_real, Real.norm_eq_abs]
  have e1 : (1 : ℂ) - I * w = -I * (w + I) := by linear_combination I_mul_I
  have e2 : (2 : ℂ) = (1 + I * w) - I * (w + I) := by linear_combination I_mul_I
  have h2 : 2 - ‖w + I‖ ≤ ‖1 + I * w‖ := by
    have := congrArg norm e2
    rw [Complex.norm_ofNat] at this
    have h' := norm_sub_le (1 + I * w) (I * (w + I))
    rw [norm_mul, norm_I, one_mul] at h'
    linarith
  rw [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul, div_eq_iff (norm_ne_zero_iff.2 hd), e1,
    norm_mul, norm_neg, norm_I, one_mul] at h1
  nlinarith [abs_nonneg δ, norm_nonneg (w + I)]

/-- The moved coordinate is smooth in the translation and the point, where it is defined. -/
theorem contDiffOn_vertexCoordinate :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => vertexCoordinate q.1 q.2)
      {q | ‖q.2‖ ≤ 1 ∧ q.2 ≠ -I ∧ halfPlanePoint q.2 + q.1 ≠ 0} := by
  have key : ∀ q ∈ {q : ℝ × ℂ | ‖q.2‖ ≤ 1 ∧ q.2 ≠ -I ∧ halfPlanePoint q.2 + q.1 ≠ 0},
      0 ≤ (-I * (halfPlanePoint q.2 + q.1)).re ∧ -I * (halfPlanePoint q.2 + q.1) ≠ 0 := fun q hq =>
    ⟨by simpa using im_halfPlanePoint_nonneg hq.1,
      mul_ne_zero (neg_ne_zero.2 I_ne_zero) hq.2.2⟩
  have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ =>
      1 / 2 + (Complex.log (-I * (halfPlanePoint q.2 + q.1))).im / π)
      {q | ‖q.2‖ ≤ 1 ∧ q.2 ≠ -I ∧ halfPlanePoint q.2 + q.1 ≠ 0} := by
    intro q hq
    obtain ⟨hre, hne⟩ := key q hq
    have hhp : ContDiffAt ℝ ∞ halfPlanePoint q.2 := by
      have := one_sub_I_mul_ne_zero hq.2.1
      exact ((contDiffAt_const.mul ((contDiffAt_const (c := (1 : ℂ))).add
        ((contDiffAt_const (c := I)).mul contDiffAt_id))).div
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) this).restrict_scalars ℝ
    have hp : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => -I * (halfPlanePoint q.2 + q.1)) q :=
      contDiffAt_const.mul ((hhp.comp q contDiffAt_snd).add
        (ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_fst))
    have hmem : -I * (halfPlanePoint q.2 + q.1) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      rcases hre.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => hne (Complex.ext h.symm h')
    exact (contDiffAt_const.add ((imCLM.contDiff.contDiffAt.comp q
      (((contDiffAt_log (n := ∞) hmem).restrict_scalars ℝ).comp q hp)).div_const π))
        |>.contDiffWithinAt
  refine h.congr fun q hq => ?_
  obtain ⟨hre, hne⟩ := key q hq
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
  have e : halfPlanePoint q.2 + q.1 = I * (-I * (halfPlanePoint q.2 + q.1)) := by
    linear_combination (halfPlanePoint q.2 + q.1) * I_mul_I
  show vertexCoordinate q.1 q.2 = _
  rw [vertexCoordinate, e, arg_mul I_ne_zero hne (by
    rw [arg_I, mem_Ioc]; constructor <;> linarith [Real.pi_pos]), arg_I, log_im, ← e]
  field_simp

/-- An end contains the disc of radius `min 1 e^{-πK}` about its point at infinity. -/
theorem mem_incomingEnd_of_norm_lt {K : ℝ} {w : ℂ} (h1 : ‖w + I‖ < 1)
    (h : ‖w + I‖ < Real.exp (-(π * K))) : w ∈ incomingEnd K := by
  have e1 : (1 : ℂ) - I * w = -I * (w + I) := by linear_combination I_mul_I
  have e2 : (2 : ℂ) = (1 + I * w) - I * (w + I) := by linear_combination I_mul_I
  have h2 : 1 < ‖1 + I * w‖ := by
    have := congrArg norm e2
    rw [Complex.norm_ofNat] at this
    have h' := norm_sub_le (1 + I * w) (I * (w + I))
    rw [norm_mul, norm_I, one_mul] at h'
    linarith
  show Real.exp (π * K) * ‖1 - I * w‖ < ‖1 + I * w‖
  rw [e1, norm_mul, norm_neg, norm_I, one_mul]
  refine lt_trans ?_ h2
  calc Real.exp (π * K) * ‖w + I‖ < Real.exp (π * K) * Real.exp (-(π * K)) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The outgoing end likewise. -/
theorem mem_outgoingEnd_of_norm_lt {K : ℝ} {w : ℂ} (h1 : ‖w - I‖ < 1)
    (h : ‖w - I‖ < Real.exp (-(π * K))) : w ∈ outgoingEnd K := by
  have e : ‖-w + I‖ = ‖w - I‖ := by rw [← norm_neg]; congr 1; ring
  have := mem_incomingEnd_of_norm_lt (K := K) (w := -w) (by rwa [e]) (by rwa [e])
  simpa [incomingEnd, outgoingEnd, sub_eq_add_neg] using this

end FloerAnalysis

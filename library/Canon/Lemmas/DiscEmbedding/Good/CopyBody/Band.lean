/-
The change of the fibres across the collar of a child or a cap.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopySets
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Fibres across a collar

A child or cap leaves a socket, in whose coordinates the offset along the torus is squeezed into a
quarter.  Across a band of the collar its fibres pass from those of the socket to its own, half
turned where the socket is read from the other side.

## Main definitions

* `DiscEmbedding.offInv`: the squeeze of the sockets undone.
* `DiscEmbedding.bandFibre`: the fibre coordinate at a level of the band.
* `DiscEmbedding.collarLevel`: the level at a point of the disc.

## Main results

* `DiscEmbedding.bandFibre_inj`, `DiscEmbedding.norm_bandFibre_le`,
  `DiscEmbedding.continuousOn_bandFibre`.
-/

open Set Metric Complex

noncomputable section

namespace DiscEmbedding

/-- The squeeze of a socket undone. -/
def offInv (a : ℝ) : ℝ := (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)).symm a

/-- The fibre at level `l`: at `1` the coordinate itself, at `0` that of the socket, half turned
if `turn`. -/
def bandFibre (turn : Bool) (l : ℝ) (w : ℂ) : ℂ :=
  exp ((if turn then Real.pi * (1 - l) else 0 : ℝ) * I) *
    ⟨(1 - l) * offInv w.re + l * w.re, w.im⟩

/-- The level at a point of a disc: `0` within `b` of the circle, `1` from depth `2 * b` on. -/
def collarLevel (b : ℝ) (x : ℂ) : ℝ := Real.smoothTransition ((1 - ‖x‖ - b) / b)

theorem offInv_zero : offInv 0 = 0 := OpenPartialHomeomorph.univBall_symm_apply_center _ _

theorem univBall_offInv {a : ℝ} (ha : |a| < 1 / 4) :
    OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) (offInv a) = a :=
  (OpenPartialHomeomorph.univBall _ _).right_inv (by
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num)]
    simpa using ha)

theorem offInv_eq (a : ℝ) : offInv a = 4 * a / Real.sqrt (1 - (4 * a) ^ 2) := by
  rw [offInv, OpenPartialHomeomorph.univBall, dif_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  simp [OpenPartialHomeomorph.univUnitBall_symm_apply, mul_pow, sq_abs]
  rw [div_eq_inv_mul]

theorem offInv_neg (a : ℝ) : offInv (-a) = -offInv a := by
  rw [offInv_eq, offInv_eq, mul_neg, neg_sq, neg_div]

theorem strictMonoOn_offInv : StrictMonoOn offInv (Ioo (-(1 / 4)) (1 / 4)) := by
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 / 4 → offInv a < offInv b := by
    intro a b ha hab hb
    have hs : 0 < Real.sqrt (1 - (4 * b) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    rw [offInv_eq, offInv_eq]
    exact div_lt_div₀ (by linarith) (Real.sqrt_le_sqrt (by nlinarith)) (by linarith) hs
  intro a ha b hb hab
  rcases le_or_gt 0 a with h | h
  · exact key a b h hab hb.2
  rcases le_or_gt b 0 with h' | h'
  · have := key (-b) (-a) (by linarith) (by linarith) (by linarith [ha.1])
    rw [offInv_neg, offInv_neg] at this
    linarith
  · have h1 := key 0 b le_rfl h' hb.2
    have h2 := key 0 (-a) le_rfl (by linarith) (by linarith [ha.1])
    rw [offInv_neg] at h2
    rw [offInv_zero] at h1 h2
    linarith

theorem abs_offInv_le {a : ℝ} (ha : |a| ≤ 1 / 8) : |offInv a| ≤ 8 * |a| := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have hs : 1 / 2 ≤ Real.sqrt (1 - (4 * a) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  rw [offInv_eq, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (by linarith), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [abs_nonneg a]

theorem continuousOn_offInv : ContinuousOn offInv (Ioo (-(1 / 4)) (1 / 4)) := by
  refine (OpenPartialHomeomorph.continuousOn_univBall_symm (0 : ℝ) (1 / 4)).mono fun a ha => ?_
  simpa [abs_lt] using ha

variable {turn : Bool} {l : ℝ} {v w : ℂ}

theorem bandFibre_one (turn : Bool) (w : ℂ) : bandFibre turn 1 w = w := by
  cases turn <;> simp [bandFibre]

theorem bandFibre_zero (turn : Bool) (w : ℂ) :
    bandFibre turn 0 w = (if turn then -1 else 1) * ⟨offInv w.re, w.im⟩ := by
  cases turn <;> simp [bandFibre, exp_pi_mul_I]

theorem bandFibre_self_zero (turn : Bool) (l : ℝ) : bandFibre turn l 0 = 0 := by
  simp [bandFibre, offInv_zero, show (⟨0, 0⟩ : ℂ) = 0 from rfl]

/-- At each level the coordinate is injective. -/
theorem bandFibre_inj (hl : l ∈ Icc (0 : ℝ) 1) (hv : |v.re| < 1 / 4) (hw : |w.re| < 1 / 4)
    (h : bandFibre turn l v = bandFibre turn l w) : v = w := by
  have h' := mul_left_cancel₀ (exp_ne_zero _) h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only at hre him
  have hmono : StrictMonoOn (fun a => (1 - l) * offInv a + l * a) (Ioo (-(1 / 4)) (1 / 4)) := by
    intro a ha b hb hab
    have := strictMonoOn_offInv ha hb hab
    rcases eq_or_lt_of_le hl.2 with h1 | h1
    · simpa [h1] using hab
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left this (by linarith))
        (mul_le_mul_of_nonneg_left hab.le hl.1)
  exact Complex.ext (hmono.injOn (abs_lt.1 hv) (abs_lt.1 hw) hre) him

/-- The coordinate stays small. -/
theorem norm_bandFibre_le (hl : l ∈ Icc (0 : ℝ) 1) (hw : squareNorm w ≤ 1 / 8) :
    ‖bandFibre turn l w‖ ≤ 10 * squareNorm w := by
  have h1 : |w.re| ≤ squareNorm w := le_max_left _ _
  have h2 : |w.im| ≤ squareNorm w := le_max_right _ _
  have h3 := abs_offInv_le (h1.trans hw)
  rw [bandFibre, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have : |(1 - l) * offInv w.re + l * w.re| ≤ 8 * squareNorm w + squareNorm w := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith [hl.2] : (0 : ℝ) ≤ 1 - l)]
      nlinarith [abs_nonneg (offInv w.re), hl.1]
    · rw [abs_mul, abs_of_nonneg hl.1]
      nlinarith [abs_nonneg w.re, hl.2]
  simp only
  linarith

theorem continuousOn_bandFibre (turn : Bool) :
    ContinuousOn (fun u : ℝ × ℂ => bandFibre turn u.1 u.2) {u | |u.2.re| < 1 / 4} := by
  unfold bandFibre
  simp only [Complex.mk_eq_add_mul_I]
  refine ContinuousOn.mul (by cases turn <;> simp <;> fun_prop) (.add ?_ (by fun_prop))
  refine continuous_ofReal.comp_continuousOn (.add (.mul (by fun_prop) ?_) (by fun_prop))
  exact continuousOn_offInv.comp (by fun_prop) fun u hu => abs_lt.1 hu

theorem continuous_collarLevel (b : ℝ) : Continuous (collarLevel b) :=
  Real.smoothTransition.continuous.comp (by fun_prop)

theorem collarLevel_mem (b : ℝ) (x : ℂ) : collarLevel b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem collarLevel_eq_zero {b : ℝ} (hb : 0 < b) {x : ℂ} (hx : 1 - b ≤ ‖x‖) :
    collarLevel b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)

theorem collarLevel_eq_one {b : ℝ} (hb : 0 < b) {x : ℂ} (hx : ‖x‖ ≤ 1 - 2 * b) :
    collarLevel b x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hb]; linarith)

end DiscEmbedding

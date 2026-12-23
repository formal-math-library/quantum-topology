/-
Turned standard boxes.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Turns

/-!
# Turned standard boxes

A turn of a standard box carries the rays from its centre through its marked points to rays. So the
strings of a drawing leave the turned box at its marked points, across its edge.

## Main definitions

* `Checks.BoxTangle.edgeHeight`: the distance from an edge of the standard box.

## Main results

* `Checks.BoxTangle.IsTurn.apply_spoke`: the rays through the marked points.
* `Checks.BoxTangle.IsTurn.symm_mul_mem_iff`: the part of a ray in the turned box.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {m : ℕ}

/-! ### Edges -/

/-- How far a point is outside the standard `m`-box, beyond the edge with the marked point `j`. -/
def edgeHeight (m : ℕ) (j : Fin (2 * m)) (z : ℂ) : ℝ :=
  if (j : ℕ) < m then z.im - 1 else -z.im

/-- The ray from the centre of the standard box through a marked point crosses the edge. -/
theorem edgeHeight_spoke (j : Fin (2 * m)) (t : ℝ) :
    edgeHeight m j (centre m + t * (standardBoxMark m j - centre m)) = (t - 1) / 2 := by
  rw [standardBoxMark_sub_centre, edgeHeight]
  split_ifs
  · simp [centre]; ring
  · simp [centre]; ring

/-- A marked point lies on the edge. -/
theorem edgeHeight_mark (j : Fin (2 * m)) : edgeHeight m j (standardBoxMark m j) = 0 := by
  simpa using edgeHeight_spoke j 1

/-- The marked points of the standard box are away from the vertical edges. -/
theorem standardBoxMark_re_mem (j : Fin (2 * m)) :
    (standardBoxMark m j).re ∈ Ioo 0 ((m : ℝ) + 1) := by
  have h1 := j.2
  rw [standardBoxMark]
  split_ifs with h
  · have : ((j : ℕ) : ℝ) < m := by exact_mod_cast h
    exact ⟨by positivity, by linarith⟩
  · have h2 : (((2 * m - j : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * m - (j : ℕ) ≤ m)
    have h3 : (0 : ℝ) < ((2 * m - j : ℕ) : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m - (j : ℕ))
    exact ⟨h3, by linarith⟩

/-- Near a marked point the standard box lies on one side of the edge. -/
theorem eventually_mem_interior_standardBox (j : Fin (2 * m)) :
    ∀ᶠ z in 𝓝 (standardBoxMark m j), z ∈ interior (standardBox m) ↔ edgeHeight m j z < 0 := by
  have h1 : ∀ᶠ z in 𝓝 (standardBoxMark m j), z.re ∈ Ioo 0 ((m : ℝ) + 1) :=
    Complex.continuous_re.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (standardBoxMark_re_mem j))
  have h2 : ∀ᶠ z in 𝓝 (standardBoxMark m j), if (j : ℕ) < m then 0 < z.im else z.im < 1 := by
    split_ifs with h
    · refine Complex.continuous_im.continuousAt.eventually (lt_mem_nhds ?_)
      simp [standardBoxMark, h]
    · refine Complex.continuous_im.continuousAt.eventually (gt_mem_nhds ?_)
      simp [standardBoxMark, h]
  filter_upwards [h1, h2] with z h3 h4
  rw [mem_interior_standardBox, and_iff_right h3, edgeHeight]
  split_ifs at h4 ⊢
  · exact ⟨fun h => by linarith [h.2], fun h => ⟨h4, by linarith⟩⟩
  · exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, h4⟩⟩

/-- The distance from an edge is a smooth function. -/
theorem contDiff_edgeHeight (j : Fin (2 * m)) : ContDiff ℝ ∞ (edgeHeight m j) := by
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold edgeHeight
  split_ifs
  exacts [him.sub contDiff_const, him.neg]

/-- The ray from the centre through a marked point crosses the edge transversally. -/
theorem fderiv_edgeHeight (j : Fin (2 * m)) (z : ℂ) :
    fderiv ℝ (edgeHeight m j) z (standardBoxMark m j - centre m) = 1 / 2 := by
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  rw [standardBoxMark_sub_centre]
  unfold edgeHeight
  split_ifs
  · rw [(him.sub_const 1).fderiv]
    simp
  · rw [him.fun_neg.fderiv]
    simp

/-- The points near the centre lie in the standard box. -/
theorem ball_centre_subset (m : ℕ) : ball (centre m) (1 / 2) ⊆ interior (standardBox m) := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hz)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hz)
  simp only [centre, Complex.sub_re, Complex.sub_im] at h1 h2
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [mem_interior_standardBox]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The part of the ray through a marked point in the standard box. -/
theorem spoke_mem_iff (j : Fin (2 * m)) {t : ℝ} (ht : 0 < t) :
    (centre m + t * (standardBoxMark m j - centre m) ∈ standardBox m ↔ t ≤ 1) ∧
      (centre m + t * (standardBoxMark m j - centre m) ∈ interior (standardBox m) ↔ t < 1) := by
  obtain ⟨h1, h2⟩ := standardBoxMark_re_mem j
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hre : (centre m + t * (standardBoxMark m j - centre m)).re =
      (1 - t) * (((m : ℝ) + 1) / 2) + t * (standardBoxMark m j).re := by
    simp [centre]; ring
  have hre' : t ≤ 1 → (centre m + t * (standardBoxMark m j - centre m)).re ∈ Ioo 0 ((m : ℝ) + 1) :=
    fun h => by rw [hre]; constructor <;> nlinarith
  have him : (centre m + t * (standardBoxMark m j - centre m)).im = (1 + t) / 2 ∨
      (centre m + t * (standardBoxMark m j - centre m)).im = (1 - t) / 2 := by
    rw [standardBoxMark_sub_centre]
    split_ifs
    · left; simp [centre]; ring
    · right; simp [centre]; ring
  rw [mem_interior_standardBox]
  constructor
  · refine ⟨fun h => ?_, fun h => ⟨Ioo_subset_Icc_self (hre' h), ?_⟩⟩
    · obtain ⟨h3, h4⟩ := h.2
      rcases him with him | him <;> rw [him] at h3 h4 <;> linarith
    · rcases him with him | him <;> rw [him] <;> constructor <;> linarith
  · refine ⟨fun h => ?_, fun h => ⟨hre' h.le, ?_⟩⟩
    · obtain ⟨h3, h4⟩ := h.2
      rcases him with him | him <;> rw [him] at h3 h4 <;> linarith
    · rcases him with him | him <;> rw [him] <;> constructor <;> linarith

/-- The marked points belong to the standard box. -/
theorem standardBoxMark_mem (j : Fin (2 * m)) : standardBoxMark m j ∈ standardBox m := by
  simpa using (spoke_mem_iff j one_pos).1.2 le_rfl

/-! ### Turns -/

namespace IsTurn

variable {s : ℝ} {J : ℂ ≃ₜ ℂ} (hJ : IsTurn m s J)
include hJ

/-- The marked points of a turned box. -/
theorem exists_apply_mark (j : Fin (2 * m)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, J (standardBoxMark m j) = r * markDir (2 * m) j := by
  refine ⟨_, ⟨?_, ?_⟩, hJ.mark j⟩
  · rw [hJ.norm_eq]
    exact mul_pos hJ.pos (one_half_pos.trans_le (half_le_norm_mark j))
  · exact mem_ball_zero_iff.1 (hJ.subset (mem_image_of_mem _ (standardBoxMark_mem j)))

/-- Outside a small disc a turn carries the ray through a marked point to a ray. -/
theorem apply_spoke (j : Fin (2 * m)) {t : ℝ} (ht : 1 / 2 ≤ t) :
    J (centre m + t * (standardBoxMark m j - centre m)) = t * J (standardBoxMark m j) := by
  have h0 := half_le_norm_mark j
  rcases le_total 1 t with h | h
  · exact hJ.ray _ (by linarith) t h
  · have ht0 : 0 < t := by linarith
    have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have h1 := hJ.ray (centre m + t * (standardBoxMark m j - centre m)) (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      nlinarith) t⁻¹ ((one_le_inv₀ ht0).2 h)
    rw [add_sub_cancel_left, Complex.ofReal_inv, inv_mul_cancel_left₀ ht0', add_sub_cancel] at h1
    rw [h1, mul_inv_cancel_left₀ ht0']

/-- **The strings in a turned box.** The ray through a marked point leaves the turned box there. -/
theorem symm_mul_mem_iff (j : Fin (2 * m)) {t : ℝ} (ht : 0 < t) :
    (J.symm (t * J (standardBoxMark m j)) ∈ standardBox m ↔ t ≤ 1) ∧
      (J.symm (t * J (standardBoxMark m j)) ∈ interior (standardBox m) ↔ t < 1) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rcases le_or_gt (1 / 2) t with h | h
  · rw [← hJ.apply_spoke j h, J.symm_apply_apply]
    exact spoke_mem_iff j ht
  set z := J.symm (t * J (standardBoxMark m j)) with hz
  have hJz : J z = t * J (standardBoxMark m j) := J.apply_symm_apply _
  suffices hzi : z ∈ interior (standardBox m) from
    ⟨iff_of_true (interior_subset hzi) (by linarith), iff_of_true hzi (by linarith)⟩
  rcases lt_or_ge ‖z - centre m‖ (1 / 4) with h1 | h1
  · exact ball_centre_subset m (mem_ball_iff_norm.2 (by linarith))
  · have h2 := hJ.ray z h1 t⁻¹ ((one_le_inv₀ ht).2 (by linarith))
    rw [hJz, Complex.ofReal_inv, inv_mul_cancel_left₀ ht0] at h2
    have h3 := J.injective h2
    have h4 : z = centre m + t * (standardBoxMark m j - centre m) := by
      rw [← h3, add_sub_cancel_left, mul_inv_cancel_left₀ ht0, add_sub_cancel]
    rw [h4]
    exact (spoke_mem_iff j ht).2.2 (by linarith)

end IsTurn

end Checks.BoxTangle

/-
The monogon in the plane as the picture of a reduction disc.
-/
import Canon.Lemmas.CurveDiagram.CirclePicture
import Canon.Lemmas.CurveDiagram.MonogonArc

/-!
# The monogon and its reduction disc

The monogon `CurveDiagram.monogonArc` is the circle with centre `1` and radius `1` run once from
the marked point `2` of the plane back to it.

* `CurveDiagram.isPictureIn_monogonArc`, `CurveDiagram.replaces_monogonArc_empty` : the disc
  with centre `0` and radius `2`, which has the marked point on its rim, shows the monogon, and
  removing it leaves the empty diagram.
* `CurveDiagram.complexity_monogonArc` : the monogon has complexity `(0, 1)`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-- A point of the circle with centre `1` and radius `1` other than `2` lies in the open disc
with centre `0` and radius `2`. -/
theorem norm_lt_two_of_norm_sub_one {x : ℂ} (hx : ‖x - 1‖ = 1) (h2 : x ≠ 2) : ‖x‖ < 2 := by
  have h1 : (x.re - 1) ^ 2 + x.im ^ 2 = 1 := by
    have := Complex.sq_norm (x - 1)
    rw [hx, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  have hre : x.re < 2 := by
    rcases lt_or_ge x.re 2 with h | h
    · exact h
    · exfalso
      have him : x.im = 0 := by nlinarith
      have hre' : x.re = 2 := by nlinarith
      exact h2 (Complex.ext (by simp [hre']) (by simp [him]))
  have h3 : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h3

/-- The disc with centre `0` and radius `2` shows the monogon, at the marked point on its
rim. -/
theorem isPictureIn_monogonArc : monogonArc.IsPictureIn (discChart 0 1) {1} monogonPicture := by
  refine ⟨isEmbedding_discChart 0 one_ne_zero, marks_discChart_zero, ?_⟩
  have key : ∀ z : Metric.closedBall (0 : ℂ) 1,
      ‖discChart 0 1 z - 1‖ = 2 * ‖(z : ℂ) - 2⁻¹‖ := fun z ↦ by
    rw [discChart, show (0 : ℂ) + 2 * 1 * (z : ℂ) - 1 = 2 * ((z : ℂ) - 2⁻¹) by ring, norm_mul,
      Complex.norm_two]
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_support_monogonArc, monogonPicture]
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [key] at hx
    linarith
  · rintro ⟨z, ⟨hz, hc⟩, rfl⟩
    refine ⟨?_, z, hz, rfl⟩
    rw [key, hc]
    norm_num

/-- Removing the monogon, in the disc with centre `0` and radius `2`, leaves the empty
diagram. -/
theorem replaces_monogonArc_empty :
    monogonArc.Replaces (discChart 0 1) {1} monogonPicture ∅ (empty 𝓘(ℝ, ℂ) ℂ {2}) := by
  refine ⟨isPictureIn_monogonArc, ⟨isEmbedding_discChart 0 one_ne_zero, marks_discChart_zero,
    ?_⟩, ?_⟩
  · rw [support_empty_eq, empty_inter]
    simp
  · rw [support_empty_eq, empty_sdiff, sdiff_eq_empty]
    intro x hx
    rw [mem_support_monogonArc] at hx
    by_cases h2 : x = 2
    · exact Or.inr (by simp [h2])
    · have h3 := norm_lt_two_of_norm_sub_one hx h2
      have h4 : ‖x / 2‖ < 1 := by
        rw [norm_div, Complex.norm_two]
        linarith
      refine Or.inl ⟨⟨x / 2, mem_closedBall_zero_iff.2 h4.le⟩, h4, ?_⟩
      change (0 : ℂ) + 2 * 1 * (x / 2) = x
      ring

/-- The arc of the monogon is a reducible component. -/
theorem isReducibleComponent_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) :
    monogonArc.IsReducibleComponent c := by
  refine isReducibleComponent_of_support_eq (D := monogonArc) rfl cross_monogonArc
    isPictureIn_monogonArc.1 (isPictureIn_monogonArc.subsingleton_marks subsingleton_singleton)
    (c₀ := 2⁻¹) (by simp) ?_ c
  ext x
  rw [mem_support_monogonArc]
  constructor
  · intro hx
    have hx2 : ‖x / 2 - 2⁻¹‖ = 2⁻¹ := by
      rw [show x / 2 - 2⁻¹ = (x - 1) / 2 by ring, norm_div, hx, Complex.norm_two, one_div]
    refine ⟨⟨x / 2, mem_closedBall_zero_iff.2 ?_⟩, hx2, ?_⟩
    · calc ‖x / 2‖ = ‖(x / 2 - 2⁻¹) + 2⁻¹‖ := by rw [sub_add_cancel]
        _ ≤ ‖x / 2 - 2⁻¹‖ + ‖(2⁻¹ : ℂ)‖ := norm_add_le _ _
        _ = 1 := by rw [hx2, norm_inv, Complex.norm_two]; norm_num
    · change (0 : ℂ) + 2 * 1 * (x / 2) = x
      ring
  · rintro ⟨z, hz, rfl⟩
    rw [discChart, show (0 : ℂ) + 2 * 1 * (z : ℂ) - 1 = 2 * ((z : ℂ) - 2⁻¹) by ring, norm_mul,
      Complex.norm_two, show ‖(z : ℂ) - 2⁻¹‖ = 2⁻¹ from hz]
    norm_num

/-- The monogon has complexity `(0, 1)`: it has no crossing, and the move (M) removes it. -/
theorem complexity_monogonArc : monogonArc.complexity = toLex (0, 1) := by
  rw [complexity, cross_monogonArc, ncard_empty, reducibleCount,
    Nat.card_congr (Equiv.subtypeUnivEquiv isReducibleComponent_monogonArc),
    Nat.card_eq_fintype_card]
  rfl

end CurveDiagram

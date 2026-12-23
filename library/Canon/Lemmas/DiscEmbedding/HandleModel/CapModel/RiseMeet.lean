/-
The rise to the socket against the sheared earlier steps.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Shear
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Socket

/-!
# The rise in the tube of a corner

The rise to the socket is read on the circle of the corner.  A point which the shear takes into
the thin tube is near the loop; if it is behind the plane and in the strip of the earlier steps,
its image is below the level of the socket and off the rise.

## Main definitions

* `DiscEmbedding.PlumbedDiscs.CornerPlan.risePoint`: the rise.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsShearing`: a map shearing the tube of a corner.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsShearing.exists_eq_loop`: what goes into the tube.
* `DiscEmbedding.CapModel.RiseSizes.below`: the earlier steps stay below the level.
-/

open Set Metric Function Complex
open OpenPartialHomeomorph (univBall)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace CapModel

/-- The level of a point of a circle by its turned fibre. -/
theorem mul_re_le_of_circleFibre {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c) {ρ : ℂ} (hρ : ‖ρ‖ ≤ 1)
    (h : (circleFibre w ρ).re - (circleFibre w ρ).im ≤ c) : w * ρ.re ≤ c := by
  rw [circleFibre_re hw, circleFibre_im hw] at h
  rcases le_or_gt ρ.re 0 with h0 | h0
  · exact (mul_nonpos_of_nonneg_of_nonpos hw.le h0).trans hc
  set S := √(1 + ‖ρ‖ ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS2 : S ≤ √2 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ρ])
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have he : w * √2 / 2 * (S⁻¹ * (ρ.re + ρ.im)) - w * √2 / 2 * (S⁻¹ * (ρ.im - ρ.re)) =
      w * ρ.re * (√2 / S) := by ring
  rw [he] at h
  exact (le_mul_of_one_le_right (by positivity) ((one_le_div hS0).2 hS2)).trans h

namespace RiseSizes

variable {w η X₀ k m : ℝ} (h : RiseSizes w η X₀ k m)
include h

/-- **The earlier steps stay below the level.** -/
theorem below {ρ : ℂ} (hρ : ‖ρ‖ ≤ 1) (hX : (circleFibre w ρ).re ≤ X₀)
    (hY : |(circleFibre w ρ).im| ≤ m) : ρ.re ≤ η := by
  have h1 := (abs_le.1 hY).1
  have h2 := mul_re_le_of_circleFibre h.width_pos (c := 2 * m) (by linarith [h.strip_pos]) hρ
    (by linarith [h.plane_lt])
  nlinarith [h.width_pos, h.narrow, h.strip_pos]

/-- **The earlier steps are off the rise.** -/
theorem circleFibre_socketRise_ne {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) {u : ℝ × ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) {ρ : ℂ} (hX : (circleFibre w ρ).re ≤ X₀)
    (hY : |(circleFibre w ρ).im| ≤ m) : ρ ≠ (socketRise w η X₀ k l u).2 := fun he => by
  subst he
  rcases socketRise_ahead h hl hu with h1 | h1
  · linarith
  · linarith [(abs_le.1 hY).1]

/-- The rise is thin. -/
theorem norm_socketRise_le {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {u : ℝ × ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    |(socketRise w η X₀ k l u).1| ≤ 2 * η ∧ ‖(socketRise w η X₀ k l u).2‖ ≤ 2 * η := by
  obtain ⟨h1, -, h3, h4⟩ := socketRise_bound h hl hu
  exact ⟨by linarith [h.level_pos],
    (norm_le_abs_re_add_abs_im _).trans (by linarith)⟩

end RiseSizes

end CapModel

namespace PlumbedDiscs.CornerPlan

open CapModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}
  {w η X₀ k m : ℝ}

/-- The rise of the place `u` at the parameter `s`, at the time `l`. -/
def risePoint (w η X₀ k : ℝ) (pq : (ι × ℂ) × (ι × ℂ)) (s l : ℝ) (u : ℝ × ℝ) : M :=
  P.circle w pq (⟨s, (socketRise w η X₀ k l u).1⟩, (socketRise w η X₀ k l u).2)

/-- The rise starts on the square in the frame of the loop. -/
theorem risePoint_zero (h : RiseSizes w η X₀ k m) (s : ℝ) {u : ℝ × ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    P.risePoint w η X₀ k pq s 0 u = P.loop pq ((s : ℂ) + ((k * u.1 : ℝ) : ℂ) * I,
      cornerPhase * ⟨X₀, k * u.2 - X₀⟩) := by
  obtain ⟨e1, e2⟩ := socketRise_zero h hu
  rw [risePoint, P.circle_eq_loop h.width_pos, e1, e2]

/-- A map which shears the turned fibre in the thin tube of a corner, as `P.exists_shear` gives. -/
def IsShearing (H : M → M) (R : ℝ) (pq : (ι × ℂ) × (ι × ℂ)) : Prop :=
  ∀ (s h : ℝ) (v : ℂ), |h| ≤ R → |v.re| ≤ R → |v.im| ≤ 2 * R →
    H (P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * v)) =
      P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * ⟨v.re, v.im - max v.re 0⟩)

/-- **What the shear takes into the thin tube is near the loop.** -/
theorem IsShearing.exists_eq_loop {H : M → M} {R : ℝ} (hH : P.IsShearing H R pq)
    (hi : Injective H) (hw : 0 < w) {y : M} {p : ℂ × ℂ} (h1 : w * |p.1.im| ≤ R)
    (h2 : w * ‖p.2‖ ≤ R / 2) (he : H y = P.circle w pq p) :
    ∃ X Y : ℝ, |X| ≤ R ∧ |Y| ≤ R ∧ circleFibre w p.2 = ⟨X, Y - max X 0⟩ ∧
      y = P.loop pq ((p.1.re : ℂ) + (bandOffset w p.1.im : ℂ) * I,
        cornerPhase * ((X : ℂ) + (Y : ℂ) * I)) := by
  set v := circleFibre w p.2 with hv
  have hvn : ‖v‖ ≤ R / 2 := by
    rw [hv, circleFibre, norm_mul, norm_conj, norm_cornerPhase, one_mul]
    exact (norm_univBall_le hw _).trans h2
  have hX : |v.re| ≤ R / 2 := (abs_re_le_norm _).trans hvn
  have hY : |v.im + max v.re 0| ≤ R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (le_max_right v.re 0)]
    linarith [(abs_im_le_norm v).trans hvn,
      max_le ((le_abs_self v.re).trans hX) (show (0 : ℝ) ≤ R / 2 by linarith [norm_nonneg v])]
  have hR : 0 ≤ R := (abs_nonneg _).trans hY
  refine ⟨v.re, v.im + max v.re 0, by linarith, hY,
    Complex.ext rfl (by simp), hi ?_⟩
  rw [he, show ((v.re : ℂ) + ((v.im + max v.re 0 : ℝ) : ℂ) * I) = ⟨v.re, v.im + max v.re 0⟩ from
      Complex.ext (by simp) (by simp),
    hH _ _ ⟨v.re, v.im + max v.re 0⟩ ((abs_bandOffset_le hw _).trans h1)
      (show |v.re| ≤ R by linarith) (show |v.im + max v.re 0| ≤ 2 * R by linarith),
    show p = (⟨p.1.re, p.1.im⟩, p.2) from rfl, P.circle_eq_loop hw]
  simp only [hv, add_sub_cancel_right]

end PlumbedDiscs.CornerPlan

end DiscEmbedding

/-
The turn of the bands moves the meridians out of the Lagrangian.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Windings
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleBand

/-!
# The turn of a band on a meridian

A meridian crosses the band of its handle once, where the turn carries it once round the band, so
the winding along the handle of its image is one.

## Main results

* `FiniteTypeFoundations.winding_bandTurn_meridianClass`.
-/

open Set Topology
open scoped Real

noncomputable section

namespace FiniteTypeFoundations

open HandleTwist Windings

variable {g : ℕ}

/-- The angle in the band of the image of the point of angle `θ` of a meridian. -/
def bandAngle (θ : ℝ) : ℝ :=
  π / 2 + π * (1 + 2 * max (-(1 / 2)) (min (1 / 2) (Real.sin (max (π / 2) (min (3 * π / 2) θ)))))

/-- The angle along the handle over an angle in the band, continuously. -/
def liftAngle (ψ : ℝ) : ℝ :=
  π * (1 + Real.cos (max ψ (2 * π))) + π * (1 + Real.cos (min ψ π))

theorem liftAngle_ends : liftAngle (π / 2 + 2 * π) = π ∧ liftAngle (π / 2) = 3 * π := by
  have hπ := Real.pi_pos
  constructor
  · rw [liftAngle, max_eq_left (by linarith), min_eq_right (by linarith), Real.cos_add_two_pi,
      Real.cos_pi_div_two, Real.cos_pi]
    ring
  · rw [liftAngle, max_eq_right (by linarith), min_eq_left (by linarith), Real.cos_pi_div_two,
      Real.cos_two_pi]
    ring

theorem alongMap_of_apply_two_eq_zero (i : Fin g) {x : standardSurface g}
    (hz : (x : Space) 2 = 0) : alongMap i x = 1 := by
  show (if coreDistSq g i x = (1 / 12) ^ 2 then Circle.exp (angle i x) else 1) = 1
  split_ifs with h
  · have hr : radius i (x : Space) = |handleCoord g i x| := by
      rw [radius, hz, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    have hpos : 0 < radius i (x : Space) := radius_pos h
    rw [hr] at hpos
    rw [angle, hr]
    rcases le_total 0 (handleCoord g i x) with h0 | h0
    · rw [abs_of_nonneg h0] at hpos ⊢
      rw [div_self hpos.ne', show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]
    · rw [abs_of_nonpos h0] at hpos ⊢
      rw [div_neg, div_self (by linarith), add_neg_cancel, mul_zero, Circle.exp_zero]
  · rfl

/-- **The turned meridian winds once along its handle.** -/
theorem winding_bandTurn_meridianClass (i : Fin g) {B : standardSurface g ≃ₜ standardSurface g}
    (hoff : ∀ x ∈ offBand g, B x = x)
    (hband : ∀ (i : Fin g) (ζ : Circle) (v : BandDepth), B (handleBand g (i, ζ, v)) =
      handleBand g (i, ζ * Circle.exp (2 * π * (12 * v + 1 / 2)), v)) :
    winding ((alongMap i).comp (B : C(standardSurface g, standardSurface g)))
      (meridianClass i) = 1 := by
  have hπ := Real.pi_pos
  refine winding_loopHomology _ (fun θ => liftAngle (bandAngle θ))
    (by unfold liftAngle bandAngle; fun_prop) (fun θ hθ => ?_) 1 ?_
  · show Circle.exp (liftAngle (bandAngle θ)) =
      alongMap i (B ⟨meridianPoint i θ, meridianPoint_mem i θ⟩)
    by_cases hc : Real.cos θ < 0 ∧ |Real.sin θ| ≤ 1 / 2
    · obtain ⟨hcos, hsin⟩ := hc
      have h1 : π / 2 ≤ θ := by
        by_contra h
        linarith [Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith [hθ.1], by linarith⟩]
      have h2 : θ ≤ 3 * π / 2 := by
        by_contra h
        have := Real.cos_nonneg_of_mem_Icc (x := θ - 2 * π) ⟨by linarith, by linarith [hθ.2]⟩
        rw [Real.cos_sub_two_pi] at this
        linarith
      obtain ⟨hs1, hs2⟩ := abs_le.1 hsin
      let v : BandDepth := ⟨Real.sin θ / 12, by constructor <;> linarith⟩
      have hR : bandRadius (v : ℝ) = 1 / 4 + Real.cos θ / 12 := by
        show 1 / 4 - √(1 / 144 - (Real.sin θ / 12) ^ 2) = _
        rw [show 1 / 144 - (Real.sin θ / 12) ^ 2 = (-Real.cos θ / 12) ^ 2 by
          linear_combination (-1 / 144 : ℝ) * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq (by linarith)]
        ring
      have hpt : (⟨meridianPoint i θ, meridianPoint_mem i θ⟩ : standardSurface g) =
          handleBand g (i, Circle.exp (π / 2), v) := by
        refine Subtype.ext ?_
        show handlePoint i 0 _ _ = handlePoint i _ _ _
        rw [hR, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, max_eq_right zero_le_one, mul_one]
      set ψ := bandAngle θ with hψd
      have hψ : ψ = π / 2 + 2 * π * (12 * (v : ℝ) + 1 / 2) := by
        rw [hψd, bandAngle, min_eq_right h2, max_eq_right h1, min_eq_right hs2, max_eq_right hs1]
        show _ = π / 2 + 2 * π * (12 * (Real.sin θ / 12) + 1 / 2)
        ring
      have hψb : π / 2 ≤ ψ ∧ ψ ≤ π / 2 + 2 * π := by
        rw [hψ]
        show _ ∧ _ ≤ _
        constructor <;> nlinarith [show (v : ℝ) = Real.sin θ / 12 from rfl]
      rw [hpt, hband, ← Circle.exp_add, ← hψ]
      set x : standardSurface g := handleBand g (i, Circle.exp ψ, v)
      have hz : (x : Space) 2 = bandRadius (v : ℝ) * max 0 (Real.sin ψ) := by
        show bandRadius (v : ℝ) * max 0 ((Circle.exp ψ : ℂ)).im = _
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      have hX : handleCoord g i (x : Space) = bandRadius (v : ℝ) * Real.cos ψ := by
        show handleCoord g i (bandPoint i (Circle.exp ψ) v) = _
        rw [handleCoord_bandPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      obtain ⟨hR0, -, hsq⟩ := bandRadius_bounds v
      rcases le_total (Real.sin ψ) 0 with hs | hs
      · rw [alongMap_of_apply_two_eq_zero i (by rw [hz, max_eq_left hs, mul_zero]),
          show liftAngle ψ = 2 * π from ?_, Circle.exp_two_pi]
        have hm : π ≤ ψ ∧ ψ ≤ 2 * π := by
          constructor
          · by_contra h
            linarith [Real.sin_pos_of_pos_of_lt_pi (x := ψ) (by linarith) (by linarith)]
          · by_contra h
            have := Real.sin_pos_of_pos_of_lt_pi (x := ψ - 2 * π) (by linarith) (by linarith)
            rw [Real.sin_sub_two_pi] at this
            linarith
        rw [liftAngle, max_eq_right hm.2, min_eq_right hm.1, Real.cos_two_pi, Real.cos_pi]
        ring
      · have hr : radius i (x : Space) = bandRadius (v : ℝ) := by
          rw [radius, hX, hz, max_eq_right hs, mul_pow, mul_pow, ← mul_add,
            Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (by linarith)]
        have hd : coreDistSq g i (x : Space) = (1 / 12) ^ 2 := by
          rw [coreDistSq_eq, hr]; exact hsq
        refine Eq.trans ?_ (if_pos hd).symm
        rw [angle, hr, hX, mul_div_cancel_left₀ _ (by linarith : bandRadius (v : ℝ) ≠ 0)]
        have hsplit : ψ ≤ π ∨ 2 * π ≤ ψ := by
          by_contra h
          push Not at h
          have := Real.sin_pos_of_pos_of_lt_pi (x := ψ - π) (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
        rcases hsplit with h | h
        · rw [liftAngle, max_eq_right (by linarith), min_eq_left h, Real.cos_two_pi,
            show π * (1 + 1) + π * (1 + Real.cos ψ) = π * (1 + Real.cos ψ) + 2 * π by ring,
            Circle.exp_add, Circle.exp_two_pi, mul_one]
        · rw [liftAngle, max_eq_left h, min_eq_right (by linarith), Real.cos_pi, add_neg_cancel,
            mul_zero, add_zero]
    · rw [not_and_or, not_lt, not_le] at hc
      have hfix : (⟨meridianPoint i θ, meridianPoint_mem i θ⟩ : standardSurface g) ∈ offBand g := by
        intro j
        rcases hc with hc | hc
        · refine Or.inr ?_
          rcases eq_or_ne j i with rfl | hji
          · show 1 / 4 ≤ √(handleCoord g j (meridianPoint j θ) ^ 2 + meridianPoint j θ 2 ^ 2)
            rw [show handleCoord g j (meridianPoint j θ) = 0 by
              simp [meridianPoint, handleCoord_handlePoint],
              show meridianPoint j θ 2 = 1 / 4 + Real.cos θ / 12 from rfl, zero_pow two_ne_zero,
              zero_add, Real.sqrt_sq (by linarith)]
            linarith
          · refine le_trans ?_ (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
            show 1 / 4 ≤ |handleCoord g j (handlePoint i 0 _ _)|
            rw [handleCoord_handlePoint, zero_add]
            linarith [one_le_abs_index_sub hji.symm]
        · refine Or.inl ?_
          show 1 / 24 ≤ |Real.sin θ / 12|
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          linarith
      rw [hoff _ hfix]
      have hd : coreDistSq g i (meridianPoint i θ) = (1 / 12) ^ 2 := by
        rw [coreDistSq_eq, radius_meridianPoint]
        show (1 / 4 + Real.cos θ / 12 - 1 / 4) ^ 2 + (Real.sin θ / 12) ^ 2 = _
        linear_combination (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq θ
      refine Eq.trans ?_ (if_pos hd).symm
      rw [angle, abs_handleCoord_meridianPoint, zero_div, add_zero, mul_one]
      have hm : max (-(1 / 2)) (min (1 / 2) (Real.sin (max (π / 2) (min (3 * π / 2) θ)))) =
          1 / 2 ∨ max (-(1 / 2)) (min (1 / 2) (Real.sin (max (π / 2) (min (3 * π / 2) θ)))) =
          -(1 / 2) := by
        have h32 : Real.sin (3 * π / 2) = -1 := by
          rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
        rcases le_total θ (π / 2) with h | h
        · left
          rw [min_eq_right (show θ ≤ 3 * π / 2 by linarith), max_eq_left h, Real.sin_pi_div_two]
          norm_num
        rcases le_total (3 * π / 2) θ with h' | h'
        · right
          rw [min_eq_left h', max_eq_right (show π / 2 ≤ 3 * π / 2 by linarith), h32]
          norm_num
        rw [min_eq_right h', max_eq_right h]
        rcases hc with hc | hc
        · have h0 : Real.cos θ = 0 := le_antisymm
            (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)) hc
          have := Real.sin_sq_add_cos_sq θ
          rw [h0] at this
          rcases sq_eq_one_iff.1 (by linarith : Real.sin θ ^ 2 = 1) with e | e <;> rw [e] <;>
            norm_num
        · rcases lt_abs.1 hc with e | e
          · left; rw [min_eq_left e.le, max_eq_right (by norm_num)]
          · right; rw [max_eq_left (min_le_of_right_le (by linarith))]
      rw [bandAngle]
      rcases hm with e | e <;> rw [e]
      · rw [show π / 2 + π * (1 + 2 * (1 / 2)) = π / 2 + 2 * π by ring, liftAngle_ends.1]
      · rw [show π / 2 + π * (1 + 2 * -(1 / 2)) = π / 2 by ring, liftAngle_ends.2,
          show 3 * π = π + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · have h0 : bandAngle 0 = π / 2 + 2 * π := by
      rw [bandAngle, min_eq_right (show (0 : ℝ) ≤ 3 * π / 2 by positivity),
        max_eq_left (show (0 : ℝ) ≤ π / 2 by positivity),
        Real.sin_pi_div_two]
      norm_num
      ring
    have h1 : bandAngle (2 * π) = π / 2 := by
      rw [bandAngle, min_eq_left (show 3 * π / 2 ≤ 2 * π by linarith),
        max_eq_right (show π / 2 ≤ 3 * π / 2 by linarith),
        show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      norm_num
    show liftAngle (bandAngle (2 * π)) = liftAngle (bandAngle 0) + _
    rw [h0, h1, liftAngle_ends.1, liftAngle_ends.2]
    push_cast
    ring

end FiniteTypeFoundations

end

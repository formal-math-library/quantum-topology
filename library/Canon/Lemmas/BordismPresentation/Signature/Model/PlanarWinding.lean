/-
A map to the circle of the standard pair of pants and its change under twists of the legs.
-/
import Canon.Lemmas.BordismPresentation.Model.LegTwists
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.MorseModelsPants

/-!
# The winding map of a pair of pants

The direction of the shear of the bubble, read in `ℝ / ℤ`, is a map of a standard pair of pants
to the circle which is zero on the waist.  When
the legs are turned by `i` and `j` full turns it changes by a real function which is `-i` on the
first leg, `j` on the second and zero on the waist.

## Main definitions

* `BordismPresentation.SignatureLayer.circleCoord`: a point of the unit circle in `ℝ / ℤ`.

## Main results

* `BordismPresentation.SignatureLayer.exists_pants_maps`: the map and the real function.
-/

open Set BordismB BordismB.PlanarBalance BordismPresentation.Model
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- A point of the unit circle as a point of `ℝ / ℤ`. -/
def circleCoord : C(Circle, UnitAddCircle) :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm

/-- Turning a point adds the turn to its coordinate. -/
theorem circleCoord_exp_mul (a : ℝ) (v : Circle) :
    circleCoord (Circle.exp (2 * Real.pi * a) * v) = (a : UnitAddCircle) + circleCoord v := by
  refine (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm_apply_eq.2 ?_
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add, AddCircle.toCircle_apply_mk,
    div_one, circleCoord, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg _ ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply v).symm

/-- The coordinate of a turn of `1`. -/
theorem circleCoord_exp (a : ℝ) : circleCoord (Circle.exp (2 * Real.pi * a)) = a := by
  have h0 : circleCoord 1 = 0 := by
    refine (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm_apply_eq.2 ?_
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]
  simpa [h0] using circleCoord_exp_mul a 1

/-- The direction of the shear near the left leg. -/
theorem unitDir_neg_conj (a : ℝ) :
    unitDir (-starRingEnd ℂ (Circle.exp (2 * Real.pi * a) : Circle)) =
      Circle.exp (2 * Real.pi * (1 / 2 - a)) := by
  refine Subtype.ext ?_
  rw [coe_unitDir_neg_conj, show 2 * Real.pi * (1 / 2 - a) = Real.pi + -(2 * Real.pi * a) by ring,
    Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp Real.pi,
    Complex.exp_pi_mul_I, ← Complex.exp_conj, neg_one_mul, Circle.coe_exp]
  simp [map_ofNat]

/-- **The winding map of a pair of pants.** -/
theorem exists_pants_maps {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    (h : IsStandardPants W ι) {G : ℝ → ℝ} (hc : Continuous G)
    (h0 : G (1 / 12) = 0) (hG : ∀ r, 1 / 8 ≤ r → G r = 1) (i j : ℤ) :
    ∃ (u : C(W.carrier, UnitAddCircle)) (ℓ : C(W.carrier, ℝ)),
      (∀ x, u (W.outEnd x) = 0) ∧
      (∀ p, u p = circleCoord (unitDir (shearValue (ι p)))) ∧
      (∀ x, ℓ (W.outEnd x) = 0) ∧
      (∀ v : Circle, ℓ (W.inEnd (Sum.inl v)) = -i) ∧ (∀ v : Circle, ℓ (W.inEnd (Sum.inr v)) = j) ∧
      ∀ p p' : W.carrier, ι p' = radialTurn (-1 / 4) G (2 * Real.pi * i,
          radialTurn (1 / 4) G (2 * Real.pi * j, ι p)) →
        u p' = u p + (ℓ p : UnitAddCircle) := by
  have hmem : ∀ p, ι p ∈ planePants := fun p =>
    mem_pants_iff.1 (h.2.1 ▸ mem_range_self (f := ι) p)
  have hι : Continuous ι := h.1.2.1.continuous
  let u : C(W.carrier, UnitAddCircle) := ⟨fun p => circleCoord (unitDir (shearValue (ι p))),
    circleCoord.continuous.comp (continuousOn_unitDir.comp_continuous
      (continuousOn_shearValue.comp_continuous hι fun p => ne_centre_of_mem (hmem p))
      fun p => shearValue_ne_zero (ne_centre_of_mem (hmem p)).1 (ne_centre_of_mem (hmem p)).2)⟩
  let ℓ : C(W.carrier, ℝ) := ⟨fun p => -(i : ℝ) * (1 - G ‖ι p - -1 / 4‖) +
    j * (1 - G ‖ι p - 1 / 4‖), by fun_prop⟩
  have hu : ∀ {p : W.carrier} {z : ℂ}, ι p = z →
      u p = circleCoord (unitDir (shearValue z)) := fun e => by rw [← e]; rfl
  have hl : ∀ {p : W.carrier} {z : ℂ}, ι p = z → ℓ p =
      -(i : ℝ) * (1 - G ‖z - -1 / 4‖) + j * (1 - G ‖z - 1 / 4‖) := fun e => by rw [← e]; rfl
  have hw : ∀ x : Circle, ‖((1 / 12 : ℝ) : ℂ) * (x : ℂ)‖ = 1 / 12 := fun x => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  have eL : ∀ v : Circle, ι (W.inEnd (Sum.inl v)) = -1 / 4 + ((1 / 12 : ℝ) : ℂ) * v := fun v =>
    (h.2.2.1 (halfLineMk 0, v)).trans (by simp [halfLineMk])
  have eR : ∀ v : Circle, ι (W.inEnd (Sum.inr v)) = 1 / 4 + ((1 / 12 : ℝ) : ℂ) * v := fun v =>
    (h.2.2.2.1 (halfLineMk 0, v)).trans (by simp [halfLineMk])
  have eO : ∀ v : Circle, ι (W.outEnd v) = v := fun v =>
    (h.2.2.2.2 (halfLineMk 0, v)).trans (by simp [halfLineMk])
  refine ⟨u, ℓ, fun v => ?_, fun p => rfl, fun v => ?_, fun v => ?_, fun v => ?_,
    fun p p' e => ?_⟩
  · rw [hu (eO v), unitDir_shearValue_outer ((show (1 : ℝ) / 2 ≤ 1 by norm_num).trans_eq
      (Circle.norm_coe (v : Circle)).symm)]
    simpa using circleCoord_exp 0
  · have hv : (1 : ℝ) / 2 ≤ ‖Subtype.val (p := fun z => z ∈ Submonoid.unitSphere ℂ) v‖ :=
      (show (1 : ℝ) / 2 ≤ 1 by norm_num).trans_eq (Circle.norm_coe (v : Circle)).symm
    have h1 := le_norm_sub_centre (Or.inl rfl) hv
    have h2 := le_norm_sub_centre (Or.inr rfl) hv
    rw [hl (eO v), hG _ (by linarith), hG _ (by linarith)]
    ring
  · have h1 : ‖-1 / 4 + ((1 / 12 : ℝ) : ℂ) * v - -1 / 4‖ = 1 / 12 := by
      rw [add_sub_cancel_left, hw]
    rw [hl (eL v), h1, h0, hG _ (le_trans (by norm_num) (far_of_near h1.le))]
    ring
  · have h1 : ‖1 / 4 + ((1 / 12 : ℝ) : ℂ) * v - 1 / 4‖ = 1 / 12 := by
      rw [add_sub_cancel_left, hw]
    rw [hl (eR v), h1, h0, hG _ (le_trans (by norm_num) (far_of_near' h1.le))]
    ring
  · have polar : ∀ c : ℂ, ι p ≠ c →
        ι p = c + (‖ι p - c‖ : ℂ) * (unitDir (ι p - c) : ℂ) := fun c hc => by
      rw [coe_unitDir (sub_ne_zero.2 hc), mul_div_cancel₀ _ (by simpa [sub_eq_zero] using hc)]
      ring
    have turn : ∀ (c : ℂ) (a r : ℝ) (v : Circle), 0 ≤ r →
        radialTurn c G (2 * Real.pi * a, c + (r : ℂ) * v) =
          c + (r : ℂ) * (Circle.exp (2 * Real.pi * (a * (1 - G r))) * v : Circle) := by
      intro c a r v hr
      rw [radialTurn, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr, Circle.coe_mul, Circle.coe_exp,
        show 2 * Real.pi * a * (1 - G r) = 2 * Real.pi * (a * (1 - G r)) by ring]
      ring
    obtain ⟨hcl, hcr⟩ := ne_centre_of_mem (hmem p)
    rw [hu e, hu (rfl : ι p = ι p), hl (rfl : ι p = ι p)]
    rcases region_cases (ι p) with hL | hR | ⟨hL, hR⟩
    · have hfar : G ‖ι p - 1 / 4‖ = 1 := hG _ (le_trans (by norm_num) (far_of_near hL))
      rw [radialTurn_of_one hfar, hfar, sub_self, mul_zero, add_zero]
      have hz := polar (-1 / 4) hcl
      set r := ‖ι p - -1 / 4‖
      set v := unitDir (ι p - -1 / 4)
      obtain ⟨t, -, ht⟩ := exists_exp_mem v
      have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hcl)
      rw [hz, turn _ _ _ _ hr.le, ← ht, ← Circle.exp_add, ← mul_add]
      rw [show unitDir (shearValue _) = Circle.exp (2 * Real.pi * (1 / 2 - (i * (1 - G r) + t)))
          from Subtype.ext ((unitDir_shearValue_left hr hL rfl).trans
            ((coe_unitDir_neg_conj _).symm.trans (congrArg _ (unitDir_neg_conj _)))),
        show unitDir (shearValue _) = Circle.exp (2 * Real.pi * (1 / 2 - t))
          from Subtype.ext ((unitDir_shearValue_left hr hL rfl).trans
            ((coe_unitDir_neg_conj _).symm.trans (congrArg _ (unitDir_neg_conj _)))),
        circleCoord_exp, circleCoord_exp, ← AddCircle.coe_add]
      congr 1
      ring
    · have hfar : G ‖ι p - -1 / 4‖ = 1 := hG _ (le_trans (by norm_num) (far_of_near' hR))
      have hz := polar (1 / 4) hcr
      set r := ‖ι p - 1 / 4‖
      set v := unitDir (ι p - 1 / 4)
      obtain ⟨t, -, ht⟩ := exists_exp_mem v
      have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hcr)
      have hrad : ‖radialTurn (1 / 4) G (2 * Real.pi * j, ι p) - 1 / 4‖ ≤ 1 / 8 := by
        rw [norm_radialTurn_sub]
        exact hR
      rw [radialTurn_of_one (hG _ (le_trans (by norm_num) (far_of_near' hrad))), hfar, sub_self,
        mul_zero, zero_add, hz, turn _ _ _ _ hr.le, ← ht, ← Circle.exp_add, ← mul_add,
        unitDir_shearValue_right hr hR rfl, unitDir_shearValue_right hr hR rfl, circleCoord_exp,
        circleCoord_exp, ← AddCircle.coe_add]
      congr 1
      ring
    · rw [radialTurn_of_one (hG _ hR), radialTurn_of_one (hG _ hL), hG _ hL, hG _ hR]
      simp

end BordismPresentation.SignatureLayer

/-
Turning about the puncture by an end profile.
-/
import Canon.Lemmas.BorderedFloer.Strips.Setup

/-!
# Turning by a profile

The vectors of an end profile have length one and non-negative real part, and on the ray of an end
of an arc they are `± i` by the side of the end.  Multiplying `z` by the exponential of such a
vector times a small time turns every ray of an end to its side.

## Main definitions

* `BorderedFloer.Strips.Adjunction.spun`: the turn.

## Main results

* `BorderedFloer.Strips.Adjunction.spun_ray`: the turn on the rays.
* `BorderedFloer.Strips.Adjunction.continuous_spin_mul`: continuity through the origin.
-/

open scoped Topology Real
open Set Filter Complex

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The side of an end is a sign. -/
theorem endSign_eq (q : Fin (4 * k)) : endSign Z q = 1 ∨ endSign Z q = -1 := by
  unfold endSign
  split_ifs <;> simp

/-- The two ends of an arc have opposite sides. -/
theorem endSign_partner (q : Fin (4 * k)) : endSign Z (Z.partner q) = -endSign Z q := by
  have hne := Z.partner_ne q
  have hback : Z.partner (Z.partner q) = q :=
    ((Z.eq_or_eq_partner (p := Z.partner q) (q := q) (Z.matching_partner q).symm).resolve_left
      hne.symm).symm
  unfold endSign
  rw [hback]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg h.not_gt]; norm_num
  · rw [if_neg h.not_gt, if_pos h]

variable {f : ℂ → ℝ}

/-- The vectors of a profile have length one. -/
theorem norm_spin (z : ℂ) : ‖spin f z‖ = 1 := by
  rw [spin, norm_exp_ofReal_mul_I]

variable {H : AnalyticBorderedDiagram Z}

/-- On the ray of an end it is `± i` by the side. -/
theorem IsEndProfile.spin_ray (hf : IsEndProfile H f) (q : Fin (4 * k)) {r : ℝ} (hr : 0 < r) :
    spin f ((r : ℂ) * exp ((H.angle q : ℂ) * I)) = (endSign Z q : ℂ) * I := by
  rw [spin, hf.ray q r hr]
  rcases endSign_eq (Z := Z) q with h | h <;> rw [h] <;>
    simp [exp_neg, neg_mul, exp_pi_div_two_mul_I]

/-- The vectors are continuous off the origin. -/
theorem IsEndProfile.continuousOn_spin (hf : IsEndProfile H f) :
    ContinuousOn (spin f) {0}ᶜ :=
  continuous_exp.comp_continuousOn (((continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul hf.continuousOn))).mul continuousOn_const)

namespace Adjunction

/-- A continuous function of a time, the vector and the point, times the point, is continuous. -/
theorem continuous_spin_mul (hf : IsEndProfile H f) {F : ℝ × ℂ × ℂ → ℂ} (hF : Continuous F) :
    Continuous fun x : ℝ × ℂ => F (x.1, spin f x.2, x.2) * x.2 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.2 = 0
  · obtain ⟨s, z⟩ := x
    obtain rfl : z = 0 := hx
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ)
        1))).exists_bound_of_continuousOn hF.continuousOn
    rw [ContinuousAt]
    simp only [mul_zero]
    refine squeeze_zero_norm' (a := fun x : ℝ × ℂ => C * ‖x.2‖) ?_ (by
      simpa using ((continuous_snd.norm).tendsto (s, (0 : ℂ))).const_mul C)
    filter_upwards [prod_mem_nhds (Icc_mem_nhds (sub_one_lt s) (lt_add_one s))
      (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with y hy
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (hC _ ⟨hy.1, ?_, hy.2⟩) (norm_nonneg _)
    simp [norm_spin]
  · have hs : ContinuousAt (fun y : ℝ × ℂ => spin f y.2) x :=
      (hf.continuousOn_spin.continuousAt (isOpen_compl_singleton.mem_nhds hx)).comp_of_eq
        continuous_snd.continuousAt rfl
    exact (hF.continuousAt.comp (f := fun y : ℝ × ℂ => (y.1, spin f y.2, y.2))
      (continuous_fst.continuousAt.prodMk (hs.prodMk continuous_snd.continuousAt))).mul
        continuous_snd.continuousAt

/-- The turn of `z` by the time `s`. -/
def spun (f : ℂ → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  exp ((s : ℂ) * spin f z) * z

/-- The turn is continuous. -/
theorem continuous_spun (hf : IsEndProfile H f) :
    Continuous fun x : ℝ × ℂ => spun f x.1 x.2 :=
  continuous_spin_mul hf (F := fun y => exp ((y.1 : ℂ) * y.2.1)) (by fun_prop)

/-- It stretches at most by the exponential of the time. -/
theorem norm_spun_le (s : ℝ) (z : ℂ) : ‖spun f s z‖ ≤ Real.exp |s| * ‖z‖ := by
  rw [spun, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_real, norm_spin, mul_one, Real.norm_eq_abs]

/-- It has zeros only at the origin. -/
theorem spun_eq_zero_iff {s : ℝ} {z : ℂ} : spun f s z = 0 ↔ z = 0 := by
  simp [spun, exp_ne_zero]

/-- On the ray of an end it turns to the side of the end. -/
theorem spun_ray (hf : IsEndProfile H f) (q : Fin (4 * k)) {z : ℂ}
    (hz : z = (‖z‖ : ℂ) * exp ((H.angle q : ℂ) * I)) (s : ℝ) :
    spun f s z = (‖z‖ : ℂ) * exp (((H.angle q + s * endSign Z q : ℝ) : ℂ) * I) ∧
      ‖spun f s z‖ = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [spun]
  have hspin : spin f z = (endSign Z q : ℂ) * I := by
    conv_lhs => rw [hz]
    exact hf.spin_ray q (norm_pos_iff.2 h0)
  have h1 : spun f s z = (‖z‖ : ℂ) * exp (((H.angle q + s * endSign Z q : ℝ) : ℂ) * I) := by
    rw [spun, hspin]
    conv_lhs => arg 2; rw [hz]
    rw [mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  exact ⟨h1, by rw [h1, norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one, norm_norm]⟩

end Adjunction

end BorderedFloer.Strips

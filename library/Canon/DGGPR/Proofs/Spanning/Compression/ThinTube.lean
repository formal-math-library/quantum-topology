/-
The thin tube about the new core.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.CoreChart

/-!
# The thin tube about the new core

The tube of the new core, directed so that the time increases with the angle, and the closed tube
of radius `1/4` about the core.  A point of the cylinder carried into the closed tube lies over
the part of the band of height at most `1/4`, at a middle time; so the marked points keep away.

## Main definitions

* `DGGPR.Spanning.BandSurgery.upTube`, `DGGPR.Spanning.BandSurgery.thinTube`.

## Main results

* `DGGPR.Spanning.BandSurgery.exists_eq_swap_of_carry_mem`.
* `DGGPR.Spanning.BandSurgery.carry_mark_notMem_thinTube`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function BordismB

noncomputable section

universe u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

theorem abs_sense : |B.sense| = 1 := by
  rcases Int.units_eq_one_or B.sign with h | h <;> simp [sense, h]

/-- The tube of the new core, directed so that the time increases with the angle. -/
def upTube (q : Circle × ℂ) : B.manifold.carrier :=
  B.coreTube (q.1 ^ (B.sign : ℤ), ⟨q.2.re, -(B.sense * q.2.im)⟩)

theorem upTube_exp (φ : ℝ) (w : ℂ) :
    B.upTube (Circle.exp φ, w) = B.coreMap (φ, w.re, w.im) := by
  rw [upTube, B.coreMap_apply]
  rcases Int.units_eq_one_or B.sign with h | h <;> simp [sense, h, Circle.exp_neg]

/-- The closed tube of radius `1/4` about the new core. -/
def thinTube : Set B.manifold.carrier :=
  B.coreTube '' (univ ×ˢ Metric.closedBall 0 (1 / 4))

theorem isClosed_thinTube : IsClosed B.thinTube :=
  ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    ((ofOtherDiffeomorph B.surgered).continuous.comp
      (B.isSurgery.gluing.newTube_isOpenEmbedding 0).continuous)).isClosed

theorem coreMap_mem_thinTube {φ a b : ℝ} (h : ‖Complex.mk a b‖ ≤ 1 / 4) :
    B.coreMap (φ, a, b) ∈ B.thinTube := by
  rw [B.coreMap_apply]
  refine ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
  refine le_of_eq_of_le ?_ h
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  linear_combination b ^ 2 * B.sense_mul_self

/-- A point of the exterior carried into the thin tube lies over a low part of the band, at a
middle time. -/
theorem exists_eq_swap_of_carry_mem {x : (cylinder S.surface).carrier} (hx : x ∈ B.exterior)
    (h : B.carry x ∈ B.thinTube) :
    ∃ θ c y : ℝ, |c| ≤ 1 / 4 ∧ x = cylinderSwap S.surface (B.band (θ, c), Canon.middleTime y) := by
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩ := h
  rw [mem_closedBall_zero_iff] at hw
  set φ := B.sense * (z : ℂ).arg with hφ
  have hz : Circle.exp (B.sense * φ) = z := by
    rw [hφ, ← mul_assoc, B.sense_mul_self, one_mul, Circle.exp_arg]
  set b := -(B.sense * w.im) with hb
  have hwb : (⟨w.re, -(B.sense * b)⟩ : ℂ) = w :=
    Complex.ext rfl (by rw [hb]; linear_combination w.im * B.sense_mul_self)
  have hn : ‖Complex.mk w.re b‖ = ‖w‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    rw [hb]
    linear_combination w.im ^ 2 * B.sense_mul_self
  have e1 : B.coreMap (φ, w.re, b) = B.carry x := by rw [B.coreMap_apply, hz, hwb, e]
  have h0 : w.re ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    simp only [not_or, not_not] at h0
    rw [h0.1, h0.2] at e1
    exact B.coreMap_axis_ne_carry φ hx e1
  set θ := (Complex.mk w.re (-(B.sense * b))).arg / (2 * π)
  set c := Real.cos φ * ‖Complex.mk w.re b‖ with hc
  set y := Real.sin φ * ‖Complex.mk w.re b‖ with hy
  have he : cylinderSwap S.surface (B.band (θ, c), Canon.middleTime y) ∈ B.exterior := by
    by_cases hc0 : c = 0
    · refine B.mem_exterior_of_ne fun ht => ?_
      have ht' := congrArg Subtype.val ht
      rw [Canon.coe_middleTime, Canon.coe_middleTime, Real.arctan_zero] at ht'
      have hy0 : y = 0 := by
        have : Real.arctan y = 0 := by
          simpa [Real.pi_ne_zero] using ht'
        exact Real.arctan_eq_zero_iff.1 this
      have hr : ‖Complex.mk w.re b‖ = 0 := by
        have hsq : c ^ 2 + y ^ 2 = ‖Complex.mk w.re b‖ ^ 2 := by
          rw [hc, hy]
          linear_combination ‖Complex.mk w.re b‖ ^ 2 * Real.sin_sq_add_cos_sq φ
        rw [hc0, hy0] at hsq
        exact pow_eq_zero_iff (n := 2) (by simp) |>.1 (by linarith)
      have hz0 := norm_eq_zero.1 hr
      rcases h0 with h0 | h0
      exacts [h0 (congrArg Complex.re hz0), h0 (congrArg Complex.im hz0)]
    · exact B.mem_exterior fun u => B.band_ne_core hc0 u
  refine ⟨θ, c, y, ?_, B.injOn_carry hx he (e1.symm.trans (B.coreMap_eq_carry φ h0))⟩
  rw [hc, abs_mul, abs_norm, hn]
  exact (mul_le_mul (Real.abs_cos_le_one φ) hw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The vertical segments over the marked points are carried off the thin tube. -/
theorem carry_mark_notMem_thinTube {q : MarkedPoint C S.surface} (hq : q ∈ S.marks)
    (t : Icc (0 : ℝ) 1) : B.carry (cylinderSwap S.surface (q.pt, t)) ∉ B.thinTube := fun h => by
  obtain ⟨θ, c, y, hc, e⟩ := B.exists_eq_swap_of_carry_mem (B.mark_mem_exterior hq t) h
  have e' : q.pt = B.band (θ, c) := congrArg Prod.fst ((cylinderSwap S.surface).injective e)
  by_cases hqm : q = B.mark
  · obtain ⟨h2, -⟩ := B.isAnnularBand.injective_mod _ _
      ((B.band_mark.trans (congrArg MarkedPoint.pt hqm).symm).trans e')
    simp only at h2
    rw [← h2] at hc
    norm_num at hc
  · exact B.notMem_range q hq hqm ⟨_, e'.symm⟩

/-- Points at times near the ends are carried off the thin tube. -/
theorem carry_notMem_thinTube_of_time {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∉ Ioo (1 / 4 : ℝ) (3 / 4))
    (x : S.surface.carrier) : B.carry (cylinderSwap S.surface (x, t)) ∉ B.thinTube := fun h => by
  have hne : t ≠ Canon.middleTime 0 := fun e => ht (e ▸ Canon.middleTime_mem_Ioo 0)
  obtain ⟨θ, c, y, -, e⟩ := B.exists_eq_swap_of_carry_mem (B.mem_exterior_of_ne hne) h
  have e' : t = Canon.middleTime y := congrArg Prod.snd ((cylinderSwap S.surface).injective e)
  exact ht (e' ▸ Canon.middleTime_mem_Ioo y)

end DGGPR.Spanning.BandSurgery

end

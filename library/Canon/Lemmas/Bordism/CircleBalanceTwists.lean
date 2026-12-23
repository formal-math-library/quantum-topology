/-
The twists of the waist and of the legs of a pair of pants, in a standard model.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.CircleBalancePlanar
import Canon.Lemmas.Bordism.CircleTwistProfile
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitLeft
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitRight
import Canon.Lemmas.Bordism.Oriented.TwoClassSum

/-!
# The twists of a pair of pants in a standard model

A Dehn twist of a cylinder glued to an end of a pair of pants becomes, when the cylinder is
squeezed into the collar, a twist of a collar.  In a standard model these are the positive twists
`PlanarBalance.waistTwist` and `PlanarBalance.legsTwist` of the plane.

## Main results

* `BordismB.IsStandardPants.exists_waistTwist`: the twist glued to the waist.
* `BordismB.IsStandardPants.exists_legsTwist`: the twists glued to the legs.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold (halfLineCoord halfLineMk halfLineMap shrunkCollar)
open SmoothReparam (shrink step)
open Unoriented.BordismB (stdReparam isCylinderReparam_stdReparam)

noncomputable section

namespace BordismB

open PlanarBalance TwoBordism

/-- A point at distance `r` from `c` is `c + r w` for a point `w` of the circle. -/
theorem exists_eq_centre_add (c z : ℂ) : ∃ w : Circle, z = c + (‖z - c‖ : ℂ) * (w : ℂ) :=
  ⟨Circle.exp (z - c).arg, by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]⟩

/-- The value at a point of a shrunk collar of a radial collar. -/
theorem halfLineCoord_shrink_mk {t : ℝ} (ht : 0 ≤ t) :
    halfLineCoord (halfLineMap (shrink 1) (halfLineMk t)) = shrink 1 t := by
  change halfLineCoord (halfLineMk (shrink 1 (halfLineCoord (halfLineMk t)))) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg ht,
    Manifold.halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg one_pos ht)]

/-- The bounds on `arctan t / π` for `0 ≤ t < 1`. -/
theorem arctan_div_pi_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    0 ≤ Real.arctan t / Real.pi ∧ Real.arctan t / Real.pi < 1 / 4 := by
  refine ⟨div_nonneg (Real.arctan_nonneg.2 h0) Real.pi_pos.le, ?_⟩
  rw [div_lt_iff₀ Real.pi_pos]
  have := Real.arctan_strictMono h1
  rw [Real.arctan_one] at this
  linarith

variable {m : BordismB (circle.sum circle) circle} {ι : m.carrier → ℂ}

/-- **The twist glued to the waist**: a Dehn twist of the cylinder after a pair of pants is, in
a standard model, the positive twist of a collar of the waist. -/
theorem IsStandardPants.exists_waistTwist (h : IsStandardPants m ι) :
    ∃ (Gw : ℝ → ℝ) (b : ℝ) (D : CollarDiffeo (cylinder circle) (cylinder circle)),
      ContDiff ℝ ∞ Gw ∧ 1 / 2 ≤ b ∧ b < 1 ∧ (∀ r ≤ 1 / 2, Gw r = 0) ∧
      (∀ r, b ≤ r → Gw r = 1) ∧ (Class.ofDiffeo D).IsDehnTwist ∧
      ∀ x, ι ((rightUnitDiffeo m 1 one_pos).symm.trans
        ((glueDiffeo (CollarDiffeo.refl m) D).trans (rightUnitDiffeo m 1 one_pos)) x) =
          waistTwist Gw (ι x) := by
  let rad : ℝ → ℝ := fun t => 1 - Real.arctan t / Real.pi
  let R : ℝ → ℝ := fun u => rad (shrink 1 (1 - stdReparam u))
  have hβ := isCylinderReparam_stdReparam
  have hR : ContDiff ℝ ∞ R := (contDiff_const.sub (Real.contDiff_arctan.div_const _)).comp
    ((SmoothReparam.contDiff_shrink 1).comp (contDiff_const.sub hβ.contDiff))
  have hR1 : R 1 = 1 := by
    simp only [R, rad, hβ.apply_one, sub_self, SmoothReparam.shrink_zero one_pos,
      Real.arctan_zero, zero_div, sub_zero]
  -- the inner radius of the image of the cylinder
  have hc : 3 / 4 < R 0 ∧ R 0 < 1 := by
    have h0 := SmoothReparam.shrink_nonneg (δ := 1) one_pos (zero_le_one)
    have hp : 0 < shrink 1 1 := (SmoothReparam.shrink_zero one_pos).symm.trans_lt
      (SmoothReparam.strictMono_shrink one_pos zero_lt_one)
    have e := arctan_div_pi_mem h0 (SmoothReparam.shrink_lt one_pos 1)
    have := div_pos (Real.arctan_pos.2 hp) Real.pi_pos
    simp only [R, rad, hβ.apply_zero, sub_zero]
    constructor <;> linarith
  let a₀ := (3 * R 0 + 1) / 4
  let b := (R 0 + 1) / 2
  have hab : a₀ < b := by simp only [a₀, b]; linarith
  let Gw := step a₀ b
  have hGw0 : ∀ r ≤ a₀, Gw r = 0 := fun r hr => SmoothReparam.step_of_le hab hr
  have hGw1 : ∀ r, b ≤ r → Gw r = 1 := fun r hr => SmoothReparam.step_of_ge hab hr
  have ha₀ : R 0 < a₀ ∧ b < 1 := by simp only [a₀, b]; constructor <;> linarith
  have hg : ContDiff ℝ ∞ fun u => Gw (R u) := (SmoothReparam.contDiff_step _ _).comp hR
  obtain ⟨D, hD, hDt⟩ := exists_twist_of_profile hg
    (by
      filter_upwards [hR.continuous.continuousAt.eventually_lt continuousAt_const ha₀.1] with u hu
      exact hGw0 _ hu.le)
    (by
      filter_upwards [continuousAt_const.eventually_lt hR.continuous.continuousAt
        (hR1.symm ▸ ha₀.2 : b < R 1)] with u hu
      exact hGw1 _ hu.le)
  refine ⟨Gw, b, D, SmoothReparam.contDiff_step _ _, by simp only [b]; linarith, ha₀.2,
    fun r hr => hGw0 r (by linarith [ha₀.1]), hGw1, hDt, fun x => ?_⟩
  let U := rightUnitDiffeo m 1 one_pos
  -- the image of the cylinder in the model
  have hcyl : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      ι (U (glueR m (cylinder circle) ((cylinderDiffeomorph circle).symm (u, w)))) =
        (R u : ℂ) * w := fun u w => by
    rw [rightUnitDiffeo_glueR, Diffeomorph.apply_symm_apply]
    change ι (m.outCollar (halfLineMap (shrink 1) (halfLineMk (1 - stdReparam u)), w)) = _
    refine (h.2.2.2.2 (_, w)).trans ?_
    change ((1 - Real.arctan (halfLineCoord _) / Real.pi : ℝ) : ℂ) * (w : ℂ) = _
    rw [halfLineCoord_shrink_mk (sub_nonneg.2 (hβ.le_one u.2.2))]
  obtain ⟨y, rfl⟩ : ∃ y, U y = x := U.toDiffeomorph.surjective x
  change ι (U (glueDiffeo (CollarDiffeo.refl m) D (U.symm (U y)))) = waistTwist Gw (ι (U y))
  rw [U.symm_apply_apply, waistTwist, radialTurn_neg_two_pi, sub_zero, zero_add]
  have hle : ∀ x, ‖ι x‖ ≤ 1 := fun x => (h.2.1.le (mem_range_self x)).1
  by_cases hy : R 0 ≤ ‖ι (U y)‖
  · obtain ⟨u, hu, hru⟩ := intermediate_value_Icc zero_le_one hR.continuous.continuousOn
      (show ‖ι (U y)‖ ∈ Icc (R 0) (R 1) from ⟨hy, hR1.symm ▸ hle _⟩)
    obtain ⟨w, hw⟩ := exists_eq_centre_add 0 (ι (U y))
    rw [sub_zero, zero_add, ← hru] at hw
    obtain rfl : y = glueR m (cylinder circle) ((cylinderDiffeomorph circle).symm (⟨u, hu⟩, w)) :=
      U.toDiffeomorph.injective (h.1.1 (hw.trans (hcyl ⟨u, hu⟩ w).symm))
    rw [glueDiffeo_glueR, hD, hcyl, hcyl]
    change (R u : ℂ) * _ = (Circle.exp (2 * Real.pi * Gw ‖(R u : ℂ) * (w : ℂ)‖) : ℂ) * _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (by rw [hru]; exact norm_nonneg _), Circle.coe_mul]
    ring
  · have e : Gw ‖ι (U y)‖ = 0 := hGw0 _ (le_of_lt (lt_trans (not_le.1 hy) ha₀.1))
    rw [e, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul]
    rcases glue_cases m (cylinder circle) y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [glueDiffeo_glueL]; rfl
    · obtain ⟨⟨u, w⟩, rfl⟩ := (cylinderDiffeomorph circle).symm.surjective q
      refine absurd ?_ hy
      have hmono : R 0 ≤ R u := by
        simp only [R, rad]
        gcongr
        exact (SmoothReparam.strictMono_shrink one_pos).monotone
          (by linarith [hβ.strictMono.monotone u.2.1, hβ.apply_zero])
      refine le_of_le_of_eq hmono ((congrArg norm (hcyl u w)).trans ?_).symm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (congrArg (R u * ·) (Circle.norm_coe w)).trans (mul_one _)

/-- **The twists glued to the legs**: the disjoint union of two Dehn twists before a pair of
pants is, in a standard model, the positive twist of collars of the two legs. -/
theorem IsStandardPants.exists_legsTwist (h : IsStandardPants m ι) :
    ∃ (Gl : ℝ → ℝ) (a : ℝ) (D : CollarDiffeo (cylinder circle) (cylinder circle)),
      ContDiff ℝ ∞ Gl ∧ 1 / 12 < a ∧ a ≤ 1 / 8 ∧ (∀ r ≤ a, Gl r = 0) ∧
      (∀ r, 1 / 8 ≤ r → Gl r = 1) ∧ (Class.ofDiffeo D).IsDehnTwist ∧
      ∀ x, ι ((leftUnitDiffeo m 1 one_pos).symm.trans
        ((glueDiffeo ((cylinderSumIso circle circle).symm.trans
          ((D.sum D).trans (cylinderSumIso circle circle))) (CollarDiffeo.refl m)).trans
            (leftUnitDiffeo m 1 one_pos)) x) = legsTwist Gl (ι x) := by
  let rad : ℝ → ℝ := fun t => (1 + Real.arctan t / Real.pi) / 12
  let R : ℝ → ℝ := fun u => rad (shrink 1 (stdReparam u))
  have hβ := isCylinderReparam_stdReparam
  have hR : ContDiff ℝ ∞ R :=
    ((contDiff_const.add (Real.contDiff_arctan.div_const _)).div_const _).comp
      ((SmoothReparam.contDiff_shrink 1).comp hβ.contDiff)
  have hR0 : R 0 = 1 / 12 := by
    simp only [R, rad, hβ.apply_zero, SmoothReparam.shrink_zero one_pos, Real.arctan_zero,
      zero_div, add_zero]
  -- the outer radius of the image of the cylinders
  have hc : 1 / 12 < R 1 ∧ R 1 < 1 / 8 := by
    have h0 := SmoothReparam.shrink_nonneg (δ := 1) one_pos (zero_le_one)
    have hp : 0 < shrink 1 1 := (SmoothReparam.shrink_zero one_pos).symm.trans_lt
      (SmoothReparam.strictMono_shrink one_pos zero_lt_one)
    have e := arctan_div_pi_mem h0 (SmoothReparam.shrink_lt one_pos 1)
    have := div_pos (Real.arctan_pos.2 hp) Real.pi_pos
    simp only [R, rad, hβ.apply_one]
    constructor <;> linarith
  let a := (3 / 12 + R 1) / 4
  let b := (1 / 12 + R 1) / 2
  have hab : a < b := by simp only [a, b]; linarith
  let Gl := step a b
  have hGl0 : ∀ r ≤ a, Gl r = 0 := fun r hr => SmoothReparam.step_of_le hab hr
  have hGl1 : ∀ r, b ≤ r → Gl r = 1 := fun r hr => SmoothReparam.step_of_ge hab hr
  have ha : 1 / 12 < a ∧ b < R 1 := by simp only [a, b]; constructor <;> linarith
  have hg : ContDiff ℝ ∞ fun u => Gl (R u) := (SmoothReparam.contDiff_step _ _).comp hR
  obtain ⟨D, hD, hDt⟩ := exists_twist_of_profile hg
    (by
      filter_upwards [hR.continuous.continuousAt.eventually_lt continuousAt_const
        (hR0.symm ▸ ha.1 : R 0 < a)] with u hu
      exact hGl0 _ hu.le)
    (by
      filter_upwards [continuousAt_const.eventually_lt hR.continuous.continuousAt ha.2] with u hu
      exact hGl1 _ hu.le)
  have hfar : ∀ (c : ℂ) z, b ≤ ‖z - c‖ → radialTurn c Gl (-(2 * Real.pi), z) = z :=
    fun c z hz => radialTurn_of_one (hGl1 _ hz) _
  refine ⟨Gl, a, D, SmoothReparam.contDiff_step _ _, ha.1, by linarith [hab, ha.2, hc.2], hGl0,
    fun r hr => hGl1 r (by linarith [ha.2, hc.2]), hDt, fun x => ?_⟩
  let U := leftUnitDiffeo m 1 one_pos
  let c₂ := (cylinderDiffeomorph (circle.sum circle)).symm
  let D₂ := (cylinderSumIso circle circle).symm.trans
    ((D.sum D).trans (cylinderSumIso circle circle))
  have hD₂ : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      D₂ (c₂ (u, Sum.inl w)) = c₂ (u, Sum.inl (Circle.exp (2 * Real.pi * Gl (R u)) * w)) ∧
      D₂ (c₂ (u, Sum.inr w)) = c₂ (u, Sum.inr (Circle.exp (2 * Real.pi * Gl (R u)) * w)) :=
    fun u w => by
    let e := cylinderSumIso circle circle
    let p := (cylinderDiffeomorph circle).symm (u, w)
    have hl : ∀ v : Circle, e (Sum.inl ((cylinderDiffeomorph circle).symm (u, v))) =
        c₂ (u, Sum.inl v) := fun v =>
      (cylinderSumIso_inl circle circle _).trans (congrArg (fun q : Icc (0 : ℝ) 1 × Circle =>
        c₂ (q.1, Sum.inl q.2)) ((cylinderDiffeomorph circle).apply_symm_apply (u, v)))
    have hr : ∀ v : Circle, e (Sum.inr ((cylinderDiffeomorph circle).symm (u, v))) =
        c₂ (u, Sum.inr v) := fun v =>
      (cylinderSumIso_inr circle circle _).trans (congrArg (fun q : Icc (0 : ℝ) 1 × Circle =>
        c₂ (q.1, Sum.inr q.2)) ((cylinderDiffeomorph circle).apply_symm_apply (u, v)))
    exact ⟨((congrArg D₂ (hl w).symm).trans
        (congrArg (fun z => e (D.sum D z)) (e.symm_apply_apply (Sum.inl p)))).trans
          ((congrArg (fun z => e (Sum.inl z)) (hD u w)).trans (hl _)),
      ((congrArg D₂ (hr w).symm).trans
        (congrArg (fun z => e (D.sum D z)) (e.symm_apply_apply (Sum.inr p)))).trans
          ((congrArg (fun z => e (Sum.inr z)) (hD u w)).trans (hr _))⟩
  -- the image of the two cylinders in the model
  have hcyl : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      ι (U (glueL (cylinder (circle.sum circle)) m (c₂ (u, Sum.inl w)))) =
        -1 / 4 + (R u : ℂ) * w ∧
      ι (U (glueL (cylinder (circle.sum circle)) m (c₂ (u, Sum.inr w)))) =
        1 / 4 + (R u : ℂ) * w := fun u w => by
    have hs := halfLineCoord_shrink_mk (hβ.nonneg u.2.1)
    constructor <;> rw [leftUnitDiffeo_glueL, Diffeomorph.apply_symm_apply]
    · change ι (m.inCollar (halfLineMap (shrink 1) (halfLineMk (stdReparam u)), Sum.inl w)) = _
      refine (h.2.2.1 (halfLineMap (shrink 1) (halfLineMk (stdReparam u)), w)).trans ?_
      change -1 / 4 + (((1 + Real.arctan (halfLineCoord _) / Real.pi) / 12 : ℝ) : ℂ) * _ = _
      rw [hs]
    · change ι (m.inCollar (halfLineMap (shrink 1) (halfLineMk (stdReparam u)), Sum.inr w)) = _
      refine (h.2.2.2.1 (halfLineMap (shrink 1) (halfLineMk (stdReparam u)), w)).trans ?_
      change 1 / 4 + (((1 + Real.arctan (halfLineCoord _) / Real.pi) / 12 : ℝ) : ℂ) * _ = _
      rw [hs]
  have hRle : ∀ u : Icc (0 : ℝ) 1, 0 ≤ R u ∧ R u ≤ R 1 := fun u => by
    have hmono : Monotone R := fun p q hpq => by
      simp only [R, rad]
      gcongr
      exact (SmoothReparam.strictMono_shrink one_pos).monotone (hβ.strictMono.monotone hpq)
    have := hmono u.2.1
    exact ⟨by linarith, hmono u.2.2⟩
  have hge : ∀ x, 1 / 12 ≤ ‖ι x - -1 / 4‖ ∧ 1 / 12 ≤ ‖ι x - 1 / 4‖ := fun x => by
    obtain ⟨-, h1, h2⟩ := h.2.1.le (mem_range_self x)
    exact ⟨by rwa [show ι x - -1 / 4 = ι x + 1 / 4 by ring], h2⟩
  obtain ⟨y, rfl⟩ : ∃ y, U y = x := U.toDiffeomorph.surjective x
  change ι (U (glueDiffeo D₂ (CollarDiffeo.refl m) (U.symm (U y)))) = legsTwist Gl (ι (U y))
  rw [U.symm_apply_apply]
  -- a point near a leg comes from a cylinder
  have hnear : ∀ (c : ℂ) (j : Circle → (circle.sum circle).carrier),
      (∀ (u : Icc (0 : ℝ) 1) (w : Circle),
        ι (U (glueL (cylinder (circle.sum circle)) m (c₂ (u, j w)))) = c + (R u : ℂ) * w) →
      1 / 12 ≤ ‖ι (U y) - c‖ → ‖ι (U y) - c‖ ≤ R 1 →
      ∃ (u : Icc (0 : ℝ) 1) (w : Circle),
        y = glueL (cylinder (circle.sum circle)) m (c₂ (u, j w)) := fun c j hj h1 h2 => by
    obtain ⟨u, hu, hru⟩ := intermediate_value_Icc zero_le_one hR.continuous.continuousOn
      (show ‖ι (U y) - c‖ ∈ Icc (R 0) (R 1) from ⟨hR0.symm ▸ h1, h2⟩)
    obtain ⟨w, hw⟩ := exists_eq_centre_add c (ι (U y))
    rw [← hru] at hw
    exact ⟨⟨u, hu⟩, w, U.toDiffeomorph.injective (h.1.1 (hw.trans (hj ⟨u, hu⟩ w).symm))⟩
  have hnorm : ∀ (c : ℂ) (u : Icc (0 : ℝ) 1) (w : Circle), ‖c + (R u : ℂ) * w - c‖ = R u :=
    fun c u w => by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hRle u).1]
  have hturn : ∀ (c : ℂ) (u : Icc (0 : ℝ) 1) (w : Circle),
      radialTurn c Gl (-(2 * Real.pi), c + (R u : ℂ) * w) =
        c + (R u : ℂ) * (Circle.exp (2 * Real.pi * Gl (R u)) * w : Circle) := fun c u w => by
    rw [radialTurn_neg_two_pi, hnorm, add_sub_cancel_left, Circle.coe_mul]
    ring
  have hq1 : (-(-1 / 4) : ℂ) = 1 / 4 := by ring
  have hq2 : (-(1 / 4) : ℂ) = -1 / 4 := by ring
  by_cases h1 : ‖ι (U y) - -1 / 4‖ ≤ R 1
  · obtain ⟨u, w, rfl⟩ := hnear _ Sum.inl (fun u w => (hcyl u w).1) (hge _).1 h1
    rw [glueDiffeo_glueL]
    refine (congrArg (fun q => ι (U (glueL _ m q))) (hD₂ u w).1).trans
      ((hcyl _ _).1.trans (Eq.trans ?_ (congrArg (legsTwist Gl) (hcyl u w).1).symm))
    have hsmall : ‖-1 / 4 + (R u : ℂ) * w - -1 / 4‖ ≤ 1 / 8 := by
      rw [hnorm]; linarith [(hRle u).2, hc.2]
    have h' := le_norm_sub_neg_centre (Or.inl rfl) hsmall
    rw [hq1] at h'
    rw [legsTwist, hfar (1 / 4) _ (by linarith [ha.2, hc.2]), hturn]
  by_cases h2 : ‖ι (U y) - 1 / 4‖ ≤ R 1
  · obtain ⟨u, w, rfl⟩ := hnear _ Sum.inr (fun u w => (hcyl u w).2) (hge _).2 h2
    rw [glueDiffeo_glueL]
    refine (congrArg (fun q => ι (U (glueL _ m q))) (hD₂ u w).2).trans
      ((hcyl _ _).2.trans (Eq.trans ?_ (congrArg (legsTwist Gl) (hcyl u w).2).symm))
    have hsmall : ‖1 / 4 + (R u : ℂ) * ((Circle.exp (2 * Real.pi * Gl (R u)) * w : Circle) : ℂ) -
        1 / 4‖ ≤ 1 / 8 := by
      rw [hnorm]; linarith [(hRle u).2, hc.2]
    have h' := le_norm_sub_neg_centre (Or.inr rfl) hsmall
    rw [hq2] at h'
    rw [legsTwist, hturn, hfar _ _ (by linarith [ha.2, hc.2])]
  rw [legsTwist, hfar (1 / 4) _ (by linarith [ha.2]), hfar _ _ (by linarith [ha.2])]
  rcases glue_cases (cylinder (circle.sum circle)) m y with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨⟨u, w⟩, rfl⟩ := c₂.surjective q
    rcases w with w | w
    · exact absurd (le_of_eq_of_le ((congrArg (fun z => ‖z - -1 / 4‖) (hcyl u w).1).trans
        (hnorm _ u w)) (hRle u).2) h1
    · exact absurd (le_of_eq_of_le ((congrArg (fun z => ‖z - 1 / 4‖) (hcyl u w).2).trans
        (hnorm _ u w)) (hRle u).2) h2
  · rw [glueDiffeo_glueR]; rfl

end BordismB

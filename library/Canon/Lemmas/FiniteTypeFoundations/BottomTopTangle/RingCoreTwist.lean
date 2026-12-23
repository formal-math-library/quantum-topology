/-
The twist along the disc of the ring, smooth near the core of the disc.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingBlowDown
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A twist along the disc of the ring which is smooth away from its rim

The twist `discTwist` turns by an arccosine of the depth.  Followed by a turn supported off the
tube of the ring it becomes, inside the radius `1/4` of the disc, the smooth full turn, and it is
unchanged near the tube, so it still carries the parallels of framing one to meridians.

## Main definitions

* `FiniteTypeFoundations.coreTwist`, `FiniteTypeFoundations.rimZone`.
-/

open Set Topology Metric Filter
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The smooth phase of one full turn made while the depth crosses the tube. -/
def corePhase (y : ℝ) : ℝ :=
  2 * Real.pi * smoothTransition ((12 * y + 1) / 2)

/-- The correction of the phase of the twist: full inside the radius `1/4`, none from `5/12` on. -/
def coreAngle (q : Space) : ℝ :=
  min 1 (max 0 (6 * (5 / 12 - √(q 0 ^ 2 + q 2 ^ 2)))) *
    (corePhase (q 1) - 2 * Real.arccos (-(12 * q 1)))

/-- The twist along the disc, smooth away from the rim. -/
def coreTwist (q : Space) : Space :=
  turnAxis (coreAngle (discTwist q)) (discTwist q)

/-- The rim of the disc together with a neighbourhood of the tube of the ring. -/
def rimZone : Set Space :=
  {q | 1 / 16 ≤ q 0 ^ 2 + q 2 ^ 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 4 / 9 ∧ |q 1| ≤ 1 / 6}

theorem turnAxis_turnAxis (a b : ℝ) (q : Space) :
    turnAxis a (turnAxis b q) = turnAxis (a + b) q := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [turnAxis, Real.cos_add, Real.sin_add] <;> ring

theorem turnAxis_zero (q : Space) : turnAxis 0 q = q := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [turnAxis]

theorem turnAxis_two_pi (q : Space) : turnAxis (2 * Real.pi) q = q := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [turnAxis]

theorem coreAngle_eq_zero {q : Space} (h : 5 / 12 ≤ √(q 0 ^ 2 + q 2 ^ 2)) : coreAngle q = 0 := by
  rw [coreAngle, max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul]

theorem five_twelfths_le_radius {q : Space} (h : ‖ringCoord q‖ ≤ 1 / 12) :
    5 / 12 ≤ √(q 0 ^ 2 + q 2 ^ 2) := by
  have := abs_le.1 ((Complex.abs_im_le_norm (ringCoord q)).trans h)
  simp [ringCoord] at this
  linarith [this.1]

theorem coreTwist_radius (q : Space) :
    coreTwist q 0 ^ 2 + coreTwist q 2 ^ 2 = q 0 ^ 2 + q 2 ^ 2 ∧ coreTwist q 1 = q 1 := by
  obtain ⟨h1, h2⟩ := turnAxis_radius (coreAngle (discTwist q)) (discTwist q)
  rw [coreTwist, h1, h2]
  unfold discTwist
  split_ifs
  · exact turnAxis_radius _ q
  · exact ⟨rfl, rfl⟩

theorem ringCoord_coreTwist (q : Space) : ringCoord (coreTwist q) = ringCoord q := by
  obtain ⟨h1, h2⟩ := coreTwist_radius q
  simp only [ringCoord, h1, h2]

/-- Near the ring the twist is that along the disc. -/
theorem coreTwist_of_ringCoord_le {q : Space} (h : ‖ringCoord q‖ ≤ 1 / 12) :
    coreTwist q = discTwist q := by
  rw [coreTwist, coreAngle_eq_zero (five_twelfths_le_radius (by rwa [ringCoord_discTwist])),
    turnAxis_zero]

theorem coreTwist_injective : Function.Injective coreTwist := fun q q' e => by
  have he : coreAngle (discTwist q) = coreAngle (discTwist q') := by
    obtain ⟨a1, a2⟩ := coreTwist_radius q
    obtain ⟨b1, b2⟩ := coreTwist_radius q'
    have c : ∀ x, coreTwist x 0 ^ 2 + coreTwist x 2 ^ 2 =
        discTwist x 0 ^ 2 + discTwist x 2 ^ 2 ∧ coreTwist x 1 = discTwist x 1 := fun x =>
      turnAxis_radius (coreAngle (discTwist x)) (discTwist x)
    rw [coreAngle, coreAngle, ← (c q).1, ← (c q).2, ← (c q').1, ← (c q').2, e]
  rw [coreTwist, coreTwist, he] at e
  refine discTwist_injective ?_
  rw [← turnAxis_neg (coreAngle (discTwist q')) (discTwist q), e, turnAxis_neg]

theorem exists_coreTwist_eq (q : Space) : ∃ q', coreTwist q' = q := by
  obtain ⟨q', hq'⟩ := exists_discTwist_eq (turnAxis (-coreAngle q) q)
  refine ⟨q', ?_⟩
  obtain ⟨h1, h2⟩ := turnAxis_radius (-coreAngle q) q
  have he : coreAngle (turnAxis (-coreAngle q) q) = coreAngle q := by
    rw [coreAngle, h1, h2, ← coreAngle]
  rw [coreTwist, hq', he]
  rw [turnAxis_turnAxis, add_neg_cancel, turnAxis_zero]

theorem continuousOn_coreTwist : ContinuousOn coreTwist {q | 1 / 12 ≤ ‖ringCoord q‖} := by
  have hp : Continuous corePhase := by unfold corePhase; fun_prop
  have ha : Continuous coreAngle := by
    unfold coreAngle
    exact ((continuous_const.min (continuous_const.max (by fun_prop)))).mul
      ((hp.comp (by fun_prop)).sub
        (continuous_const.mul (Real.continuous_arccos.comp (by fun_prop))))
  have ht : Continuous fun p : ℝ × Space => turnAxis p.1 p.2 := by unfold turnAxis; fun_prop
  have h : Continuous fun q : Space => turnAxis (coreAngle q) q :=
    ht.comp (f := fun q : Space => (coreAngle q, q)) (ha.prodMk continuous_id)
  exact h.comp_continuousOn continuousOn_discTwist

/-- Off the rim the twist is smooth: the full turn inside, the identity outside. -/
theorem eventuallyEq_coreTwist (q : Space) :
    (q 0 ^ 2 + q 2 ^ 2 < 1 / 16 →
      coreTwist =ᶠ[𝓝 q] fun x => turnAxis (corePhase (x 1)) x) ∧
    ((1 / 4 < q 0 ^ 2 + q 2 ^ 2 ∨ 1 / 12 < |q 1|) → coreTwist =ᶠ[𝓝 q] id) := by
  have hR : Continuous fun q : Space => q 0 ^ 2 + q 2 ^ 2 := by fun_prop
  have hy : Continuous fun q : Space => |q 1| := by fun_prop
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [(isOpen_lt hR continuous_const).mem_nhds h] with x hx
    replace hx : x 0 ^ 2 + x 2 ^ 2 < 1 / 16 := hx
    rw [coreTwist, discTwist, if_pos (by linarith), turnAxis_turnAxis]
    obtain ⟨h1, h2⟩ := turnAxis_radius (2 * Real.arccos (-(12 * x 1))) x
    have hs : √(x 0 ^ 2 + x 2 ^ 2) ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    congr 1
    rw [coreAngle, h1, h2, max_eq_right (by linarith), min_eq_left (by linarith), one_mul,
      sub_add_cancel]
  · rcases h with h | h
    · filter_upwards [(isOpen_lt continuous_const hR).mem_nhds h] with x hx
      replace hx : 1 / 4 < x 0 ^ 2 + x 2 ^ 2 := hx
      rw [coreTwist, discTwist, if_neg (by linarith), coreAngle_eq_zero, turnAxis_zero]
      · rfl
      · refine le_trans (by norm_num : (5 : ℝ) / 12 ≤ √(1 / 4)) ?_ |>.trans' le_rfl
        exact Real.sqrt_le_sqrt hx.le
    · filter_upwards [(isOpen_lt continuous_const hy).mem_nhds h] with x hx
      replace hx : 1 / 12 < |x 1| := hx
      have hd : discTwist x = x := by
        unfold discTwist
        split_ifs
        · rcases lt_abs.1 hx with h | h
          · rw [Real.arccos_of_le_neg_one (by linarith), turnAxis_two_pi]
          · rw [Real.arccos_of_one_le (by linarith), mul_zero, turnAxis_zero]
        · rfl
      have hc : corePhase (x 1) - 2 * Real.arccos (-(12 * x 1)) = 0 := by
        rcases lt_abs.1 hx with h | h
        · rw [corePhase, smoothTransition.one_of_one_le (by linarith),
            Real.arccos_of_le_neg_one (by linarith)]
          ring
        · rw [corePhase, smoothTransition.zero_of_nonpos (by linarith),
            Real.arccos_of_one_le (by linarith)]
          ring
      rw [coreTwist, hd, coreAngle, hc, mul_zero, turnAxis_zero]
      rfl

/-- Away from the rim the twist is smooth. -/
theorem contDiffAt_coreTwist {q : Space} (hq : q ∉ rimZone) : ContDiffAt ℝ ∞ coreTwist q := by
  obtain ⟨hin, hout⟩ := eventuallyEq_coreTwist q
  by_cases h : q 0 ^ 2 + q 2 ^ 2 < 1 / 16
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (hin h)
    refine ContDiff.contDiffAt (contDiff_euclidean.2 fun k => ?_)
    have hS : ContDiff ℝ ∞ fun x : Space => corePhase (x 1) := by
      unfold corePhase
      exact contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
    fin_cases k <;>
      simp only [turnAxis, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  · refine contDiffAt_id.congr_of_eventuallyEq (hout ?_)
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    exact hq ⟨by linarith, by linarith [hn.1], by linarith [hn.2]⟩

/-- The tube of the ring lies in the zone. -/
theorem ringTwistTube_mem_rimZone (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ringTwistTube (t, w) ∈ rimZone := by
  set v := (Circle.exp (2 * Real.pi * t) : ℂ) * w
  have hv : ‖v‖ ≤ 2 := by rw [norm_mul, Circle.norm_coe, one_mul]; exact hw
  have him := abs_le.1 ((Complex.abs_im_le_norm v).trans hv)
  have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
  have hR : ringTwistTube (t, w) 0 ^ 2 + ringTwistTube (t, w) 2 ^ 2 = (1 / 2 + v.im / 12) ^ 2 := by
    show (((1 / 2 + v.im / 12) * Real.cos (2 * Real.pi * t)) ^ 2 +
      ((1 / 2 + v.im / 12) * Real.sin (2 * Real.pi * t)) ^ 2 = _)
    linear_combination (1 / 2 + v.im / 12) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; nlinarith
  · rw [hR]; nlinarith
  · show |-(v.re / 12)| ≤ 1 / 6
    exact abs_le.2 ⟨by linarith, by linarith⟩

end FiniteTypeFoundations

end

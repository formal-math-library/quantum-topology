import Canon.Lemmas.Braid.Homological.HalfTwistClass
import Canon.Lemmas.Braid.Homological.Lift

/-!
# The lift of a full twist about a disc

Let `J` be a continuous family of injective maps of the disc into the plane that starts at the
inclusion and ends at a member `k` of `Braid.discHomeoGroup P`.  The lift of `k` to the cover
`Braid.LKCover P` changes the two logarithms carried by a point of the cover by the changes of
the logarithms of the moved product and of the moved squared difference along the family,
measured against their changes above the base point (`Braid.LKCover.logs_of_family`).

For the family of the twists about a centre `c` with radius `ρ` by the angles from `0` to `2 π`
this gives the lift of the full twist at the configurations `{x, y}` whose points are either in
the disc of radius `ρ / 2` about `c`, which the twists turn rigidly, or at distance at least `ρ`
from `c`, where the twists do nothing: when `x` is in the rigid disc and `y` is outside, the
lift is the covering transformation `q ^ m`, where `m` is the number of marked points in the
rigid disc.

## Main results

* `Braid.LKCover.logs_of_family`: the logarithms of the lift along a family.
* `Braid.LKCover.eq_deck_of_rotate_two_pi`: the lift of a full twist at a configuration with one
  point in the rigid disc and one point outside the twist.
-/

open Metric

namespace Braid

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}
  {J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ}

/-- **The lift along a family.**  Let `J` be a continuous family of injective maps of the disc
into the plane from the inclusion to a member `k` of `discHomeoGroup P`, and let `F` be a
continuous self-map of the cover that lies above the action of `k`, commutes with the covering
transformations and fixes the base point.  Then `F` adds to each of the two logarithms of a
point `x` of the cover the change of the logarithm of the corresponding moved function along
the family at the configuration of `x`, minus its change at the base configuration. -/
theorem logs_of_family (hJ : Continuous J) (hinj : ∀ s, Function.Injective fun z => J (s, z))
    (h0 : ∀ z : closedBall (0 : ℂ) 1, J (0, z) = z) (k : discHomeoGroup P)
    (h1 : ∀ z, J (1, z) = k.1 z) {F : LKCover P → LKCover P} (hF : Continuous F)
    (hproj : ∀ x, proj P (F x) = PairConfig.map P k (proj P x))
    (hdeck : ∀ a x, F (deck P a x) = deck P a (F x)) (hbase : F (base P) = base P)
    (x : LKCover P) :
    (F x).1.2.1 = x.1.2.1 + Complex.logChange (fun s => movedProd P J (s, proj P x)) -
        Complex.logChange (fun s => movedProd P J (s, PairConfig.base P)) ∧
      (F x).1.2.2 = x.1.2.2 + Complex.logChange (fun s => movedSep P J (s, proj P x)) -
        Complex.logChange (fun s => movedSep P J (s, PairConfig.base P)) := by
  obtain ⟨U, V, hU, hV, hUexp, hVexp, hU0, hV0, hUdeck, hVdeck⟩ := exists_logs_of_family hJ hinj h0
  have hLU : ∀ y : LKCover P, Complex.logChange (fun s => movedProd P J (s, proj P y)) =
      U (1, y) - y.1.2.1 := fun y => by
    rw [Complex.logChange_eq (ℓ := fun s => U (s, y))
      (hU.comp (continuous_id.prodMk continuous_const)) fun s => hUexp s y, hU0]
  have hLV : ∀ y : LKCover P, Complex.logChange (fun s => movedSep P J (s, proj P y)) =
      V (1, y) - y.1.2.2 := fun y => by
    rw [Complex.logChange_eq (ℓ := fun s => V (s, y))
      (hV.comp (continuous_id.prodMk continuous_const)) fun s => hVexp s y, hV0]
  have hUexp' : ∀ y, Complex.exp (U (1, y)) =
      PairConfig.punctureProd P (PairConfig.map P k (proj P y)) := fun y => by
    rw [hUexp, movedProd_eq_of_mem 1 k h1]
    rfl
  have hVexp' : ∀ y, Complex.exp (V (1, y)) =
      PairConfig.sepSq P (PairConfig.map P k (proj P y)) := fun y => by
    rw [hVexp, movedSep_eq_of_mem 1 k h1]
    rfl
  have hκa : Complex.exp (U (1, base P) - (base P).1.2.1) = 1 := by
    rw [Complex.exp_sub, hUexp', (base P).2.1]
    show PairConfig.punctureProd P (PairConfig.map P k (PairConfig.base P)) /
      PairConfig.punctureProd P (PairConfig.base P) = 1
    rw [PairConfig.map_base, div_self (PairConfig.punctureProd_ne_zero P _)]
  have hκb : Complex.exp (V (1, base P) - (base P).1.2.2) = 1 := by
    rw [Complex.exp_sub, hVexp', (base P).2.2]
    show PairConfig.sepSq P (PairConfig.map P k (PairConfig.base P)) /
      PairConfig.sepSq P (PairConfig.base P) = 1
    rw [PairConfig.map_base, div_self (PairConfig.sepSq_ne_zero P _)]
  let F' : LKCover P → LKCover P := fun y =>
    ⟨(PairConfig.map P k (proj P y), U (1, y) - (U (1, base P) - (base P).1.2.1),
      V (1, y) - (V (1, base P) - (base P).1.2.2)),
      by
        show Complex.exp (U (1, y) - (U (1, base P) - (base P).1.2.1)) = _
        rw [Complex.exp_sub, hκa, div_one, hUexp'],
      by
        show Complex.exp (V (1, y) - (V (1, base P) - (base P).1.2.2)) = _
        rw [Complex.exp_sub, hκb, div_one, hVexp']⟩
  have hF' : Continuous F' := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun y : LKCover P => ((1 : unitInterval), y) :=
      continuous_const.prodMk continuous_id
    exact (((PairConfig.map P k).continuous.comp (continuous_proj P)).prodMk
      (((hU.comp hc).sub continuous_const).prodMk ((hV.comp hc).sub continuous_const)))
  have hdeck' : ∀ a y, F' (deck P a y) = deck P a (F' y) := by
    intro a y
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show U (1, deck P a y) - (U (1, base P) - (base P).1.2.1) =
        U (1, y) - (U (1, base P) - (base P).1.2.1) +
          ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hUdeck]
      ring
    · show V (1, deck P a y) - (V (1, base P) - (base P).1.2.2) =
        V (1, y) - (V (1, base P) - (base P).1.2.2) +
          ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hVdeck]
      ring
  have hbase' : F' (base P) = base P := by
    apply Subtype.ext
    refine Prod.ext (PairConfig.map_base P k) (Prod.ext ?_ ?_)
    · show U (1, base P) - (U (1, base P) - (base P).1.2.1) = (base P).1.2.1
      ring
    · show V (1, base P) - (V (1, base P) - (base P).1.2.2) = (base P).1.2.2
      ring
  have hFF' : F = F' := eq_of_proj_eq P hF hF' (fun y => hproj y) hdeck hdeck'
    (hbase.trans hbase'.symm)
  have hb1 := hLU (base P)
  have hb2 := hLV (base P)
  have hx1 := hLU x
  have hx2 := hLV x
  rw [hFF']
  constructor
  · show U (1, x) - (U (1, base P) - (base P).1.2.1) = _
    have hb1' : Complex.logChange (fun s => movedProd P J (s, PairConfig.base P)) =
        U (1, base P) - (base P).1.2.1 := hb1
    rw [hx1, hb1']
    ring
  · show V (1, x) - (V (1, base P) - (base P).1.2.2) = _
    have hb2' : Complex.logChange (fun s => movedSep P J (s, PairConfig.base P)) =
        V (1, base P) - (base P).1.2.2 := hb2
    rw [hx2, hb2']
    ring

end LKCover

end Braid

namespace DiscTwist

/-- Along the twists about `c` with radius `ρ` by the angles from `0` to `2 π`, the logarithm of
the difference of the images of two points changes by `2 π i` when both points lie in the disc
of radius `ρ / 2` about `c`, which is turned rigidly, and it does not change when one of them
lies there and the other at distance at least `ρ` from `c`, or when both are that far. -/
theorem logChange_rotate_two_pi_sub {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z p : ℂ} (hzp : z ≠ p)
    (hz : ‖z - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖z - c‖) (hp : ‖p - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖p - c‖) :
    Complex.logChange (fun s : unitInterval =>
        rotate c ρ (2 * Real.pi * (s : ℝ)) z - rotate c ρ (2 * Real.pi * (s : ℝ)) p) =
      if ‖z - c‖ ≤ ρ / 2 ∧ ‖p - c‖ ≤ ρ / 2 then 2 * Real.pi * Complex.I else 0 := by
  have hE : ∀ s : unitInterval, Complex.exp (((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * s) := fun s => by
    congr 1
    push_cast
    ring
  have hEc : Continuous fun s : unitInterval => Complex.exp (2 * Real.pi * Complex.I * s) := by
    fun_prop
  have hEn : ∀ s : unitInterval, ‖Complex.exp (2 * Real.pi * Complex.I * s)‖ = 1 := fun s => by
    rw [← hE, Complex.norm_exp_ofReal_mul_I]
  have hE0 : Complex.exp (2 * Real.pi * Complex.I * ((0 : unitInterval) : ℝ)) = 1 := by simp
  have hE1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ)) = 1 := by
    simp [Complex.exp_two_pi_mul_I]
  rcases hz with hz | hz <;> rcases hp with hp | hp
  · rw [if_pos ⟨hz, hp⟩]
    have h : (fun s : unitInterval =>
        rotate c ρ (2 * Real.pi * (s : ℝ)) z - rotate c ρ (2 * Real.pi * (s : ℝ)) p) =
        fun s : unitInterval => (z - p) * Complex.exp (2 * Real.pi * Complex.I * s) := by
      funext s
      rw [rotate_of_le_half hρ _ hz, rotate_of_le_half hρ _ hp, hE]
      ring
    rw [h, Complex.logChange_const_mul (sub_ne_zero.2 hzp) hEc fun s => Complex.exp_ne_zero _,
      Complex.logChange_exp_two_pi]
  · rw [if_neg fun h => absurd (h.2.trans_lt (half_lt_self hρ)) (not_lt.2 hp)]
    have h : (fun s : unitInterval =>
        rotate c ρ (2 * Real.pi * (s : ℝ)) z - rotate c ρ (2 * Real.pi * (s : ℝ)) p) =
        fun s : unitInterval => c + (z - c) * Complex.exp (2 * Real.pi * Complex.I * s) - p := by
      funext s
      rw [rotate_of_le_half hρ _ hz, rotate_of_le hρ _ hp, hE]
    rw [h]
    refine Complex.logChange_eq_zero_of_norm_sub_lt (A := c - p) (by fun_prop) (fun s => ?_) ?_
    · have e : c + (z - c) * Complex.exp (2 * Real.pi * Complex.I * s) - p - (c - p) =
          (z - c) * Complex.exp (2 * Real.pi * Complex.I * s) := by ring
      rw [e, norm_mul, hEn, mul_one, norm_sub_rev c p]
      exact (hz.trans_lt (half_lt_self hρ)).trans_le hp
    · show c + (z - c) * Complex.exp (2 * Real.pi * Complex.I * ((0 : unitInterval) : ℝ)) - p =
        c + (z - c) * Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ)) - p
      rw [hE0, hE1]
  · rw [if_neg fun h => absurd (h.1.trans_lt (half_lt_self hρ)) (not_lt.2 hz)]
    have h : (fun s : unitInterval =>
        rotate c ρ (2 * Real.pi * (s : ℝ)) z - rotate c ρ (2 * Real.pi * (s : ℝ)) p) =
        fun s : unitInterval => z - (c + (p - c) * Complex.exp (2 * Real.pi * Complex.I * s)) := by
      funext s
      rw [rotate_of_le hρ _ hz, rotate_of_le_half hρ _ hp, hE]
    rw [h]
    refine Complex.logChange_eq_zero_of_norm_sub_lt (A := z - c) (by fun_prop) (fun s => ?_) ?_
    · have e : z - (c + (p - c) * Complex.exp (2 * Real.pi * Complex.I * s)) - (z - c) =
          -((p - c) * Complex.exp (2 * Real.pi * Complex.I * s)) := by ring
      rw [e, norm_neg, norm_mul, hEn, mul_one]
      exact (hp.trans_lt (half_lt_self hρ)).trans_le hz
    · show z - (c + (p - c) * Complex.exp (2 * Real.pi * Complex.I * ((0 : unitInterval) : ℝ))) =
        z - (c + (p - c) * Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ)))
      rw [hE0, hE1]
  · rw [if_neg fun h => absurd (h.1.trans_lt (half_lt_self hρ)) (not_lt.2 hz)]
    have h : (fun s : unitInterval =>
        rotate c ρ (2 * Real.pi * (s : ℝ)) z - rotate c ρ (2 * Real.pi * (s : ℝ)) p) =
        fun _ : unitInterval => z - p := by
      funext s
      rw [rotate_of_le hρ _ hz, rotate_of_le hρ _ hp]
    rw [h, Complex.logChange_const (sub_ne_zero.2 hzp)]

end DiscTwist

namespace Braid

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- The family of the twists about `c` with radius `ρ` by the angles from `0` to `2 π`, on the
disc. -/
noncomputable def turnFamily (c : ℂ) (ρ : ℝ) (q : unitInterval × closedBall (0 : ℂ) 1) : ℂ :=
  DiscTwist.rotate c ρ (2 * Real.pi * (q.1 : ℝ)) (q.2 : ℂ)

/-- The family of the twists is jointly continuous in the angle and the point. -/
theorem continuous_turnFamily (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) : Continuous (turnFamily c ρ) := by
  unfold turnFamily
  exact DiscTwist.continuous_rotate_comp c continuous_const (by fun_prop) (by fun_prop)
    fun _ => hρ

/-- Each twist of the family is injective. -/
theorem turnFamily_injective (c : ℂ) (ρ : ℝ) (s : unitInterval) :
    Function.Injective fun z : closedBall (0 : ℂ) 1 => turnFamily c ρ (s, z) := fun _ _ h =>
  Subtype.ext (DiscTwist.rotate_injective c ρ _ h)

/-- The family of the twists starts at the inclusion of the disc. -/
theorem turnFamily_zero (c : ℂ) (ρ : ℝ) (z : closedBall (0 : ℂ) 1) :
    turnFamily c ρ (0, z) = z := by
  simp [turnFamily, DiscTwist.rotate_zero]

/-- The family of the twists ends at the twist by the angle `2 π`. -/
theorem turnFamily_one (c : ℂ) (ρ : ℝ) (z : closedBall (0 : ℂ) 1) :
    turnFamily c ρ (1, z) = DiscTwist.rotate c ρ (2 * Real.pi) z := by
  simp [turnFamily]

/-- Along the family of the twists about `c`, the logarithm of the product of the differences of
a point `z` of the disc with the marked points changes by `2 π i` for each marked point in the
rigidly turned disc when `z` lies in that disc, and it does not change when `z` lies outside the
twist; here every marked point is in the rigid disc or outside the twist. -/
theorem logChange_prod_turnFamily {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖) {z : closedBall (0 : ℂ) 1}
    (hzP : (z : ℂ) ∉ punctures P) (hz : ‖(z : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(z : ℂ) - c‖) :
    Complex.logChange (fun s : unitInterval =>
        ∏ p ∈ P, (turnFamily c ρ (s, z) - turnFamily c ρ (s, punctureIncl p))) =
      if ‖(z : ℂ) - c‖ ≤ ρ / 2 then
        ((P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℂ) *
          (2 * Real.pi * Complex.I)
      else 0 := by
  have hJ := continuous_turnFamily c hρ.ne'
  have hne : ∀ p ∈ P, z ≠ punctureIncl p := fun p hp h =>
    hzP ⟨p, hp, (congrArg Subtype.val h).symm⟩
  rw [Complex.logChange_prod P
    (fun p (s : unitInterval) => turnFamily c ρ (s, z) - turnFamily c ρ (s, punctureIncl p))
    (fun p _ => (hJ.comp (continuous_id.prodMk continuous_const)).sub
      (hJ.comp (continuous_id.prodMk continuous_const)))
    (fun p hp s => sub_ne_zero.2 fun h => hne p hp (turnFamily_injective c ρ s h))]
  have hterm : ∀ p ∈ P, Complex.logChange (fun s : unitInterval =>
      turnFamily c ρ (s, z) - turnFamily c ρ (s, punctureIncl p)) =
      if ‖(z : ℂ) - c‖ ≤ ρ / 2 ∧ ‖(p : ℂ) - c‖ ≤ ρ / 2 then 2 * Real.pi * Complex.I else 0 :=
    fun p hp => DiscTwist.logChange_rotate_two_pi_sub hρ
      (fun h => hne p hp (Subtype.ext h)) hz (hP p hp)
  rw [Finset.sum_congr rfl hterm]
  by_cases hin : ‖(z : ℂ) - c‖ ≤ ρ / 2
  · simp only [hin, true_and, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · simp [hin]

/-- The moved product of the family of the twists at the configuration `{x, y}`. -/
theorem movedProd_turnFamily_mk (c : ℂ) (ρ : ℝ) (s : unitInterval) {x y : closedBall (0 : ℂ) 1}
    (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) :
    movedProd P (turnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy) =
      (∏ p ∈ P, (turnFamily c ρ (s, x) - turnFamily c ρ (s, punctureIncl p))) *
        ∏ p ∈ P, (turnFamily c ρ (s, y) - turnFamily c ρ (s, punctureIncl p)) := by
  rw [← Finset.prod_mul_distrib]
  rfl

/-- Along the family of the twists about `c`, the logarithm of the moved product at the
configuration `{x, y}` changes by the sum of the changes for `x` and for `y`. -/
theorem logChange_movedProd_turnFamily {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖) {x y : closedBall (0 : ℂ) 1}
    (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P) (hxy : x ≠ y)
    (hx : ‖(x : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(x : ℂ) - c‖)
    (hy : ‖(y : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(y : ℂ) - c‖) :
    Complex.logChange (fun s : unitInterval =>
        movedProd P (turnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) =
      (if ‖(x : ℂ) - c‖ ≤ ρ / 2 then
        ((P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℂ) *
          (2 * Real.pi * Complex.I)
      else 0) +
      if ‖(y : ℂ) - c‖ ≤ ρ / 2 then
        ((P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℂ) *
          (2 * Real.pi * Complex.I)
      else 0 := by
  have hJ := continuous_turnFamily c hρ.ne'
  have hcont : ∀ z : closedBall (0 : ℂ) 1, Continuous fun s : unitInterval =>
      ∏ p ∈ P, (turnFamily c ρ (s, z) - turnFamily c ρ (s, punctureIncl p)) := fun z =>
    continuous_finsetProd _ fun p _ => (hJ.comp (continuous_id.prodMk continuous_const)).sub
      (hJ.comp (continuous_id.prodMk continuous_const))
  have hne : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ punctures P → ∀ s : unitInterval,
      (∏ p ∈ P, (turnFamily c ρ (s, z) - turnFamily c ρ (s, punctureIncl p))) ≠ 0 :=
    fun z hzP s => Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h =>
      hzP ⟨p, hp, (congrArg Subtype.val (turnFamily_injective c ρ s h)).symm⟩
  simp only [movedProd_turnFamily_mk]
  rw [Complex.logChange_mul (hcont x) (hne x hxP) (hcont y) (hne y hyP),
    logChange_prod_turnFamily hρ hP hxP hx, logChange_prod_turnFamily hρ hP hyP hy]

/-- Along the family of the twists about `c`, the logarithm of the moved squared difference at
the configuration `{x, y}` changes by `4 π i` when both points lie in the rigidly turned disc,
and it does not change when at least one of them lies outside the twist. -/
theorem logChange_movedSep_turnFamily {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {x y : closedBall (0 : ℂ) 1}
    (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P) (hxy : x ≠ y)
    (hx : ‖(x : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(x : ℂ) - c‖)
    (hy : ‖(y : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(y : ℂ) - c‖) :
    Complex.logChange (fun s : unitInterval =>
        movedSep P (turnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) =
      if ‖(x : ℂ) - c‖ ≤ ρ / 2 ∧ ‖(y : ℂ) - c‖ ≤ ρ / 2 then 2 * (2 * Real.pi * Complex.I)
      else 0 := by
  have hJ := continuous_turnFamily c hρ.ne'
  have hcont : Continuous fun s : unitInterval => turnFamily c ρ (s, x) - turnFamily c ρ (s, y) :=
    (hJ.comp (continuous_id.prodMk continuous_const)).sub
      (hJ.comp (continuous_id.prodMk continuous_const))
  have hne : ∀ s : unitInterval, turnFamily c ρ (s, x) - turnFamily c ρ (s, y) ≠ 0 := fun s =>
    sub_ne_zero.2 fun h => hxy (turnFamily_injective c ρ s h)
  have h : (fun s : unitInterval =>
      movedSep P (turnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) = fun s : unitInterval =>
      (turnFamily c ρ (s, x) - turnFamily c ρ (s, y)) *
        (turnFamily c ρ (s, x) - turnFamily c ρ (s, y)) := by
    funext s
    show (turnFamily c ρ (s, x) - turnFamily c ρ (s, y)) ^ 2 = _
    ring
  rw [h, Complex.logChange_mul hcont hne hcont hne]
  have h2 := DiscTwist.logChange_rotate_two_pi_sub hρ
    (fun h => hxy (Subtype.ext h)) hx hy
  have h3 : Complex.logChange (fun s : unitInterval =>
      turnFamily c ρ (s, x) - turnFamily c ρ (s, y)) =
      if ‖(x : ℂ) - c‖ ≤ ρ / 2 ∧ ‖(y : ℂ) - c‖ ≤ ρ / 2 then 2 * Real.pi * Complex.I else 0 := h2
  rw [h3]
  split_ifs <;> ring

namespace LKCover

/-- **The lift of a full twist at a configuration with one point inside.**  Let `g` be a member
of `discHomeoGroup P` that acts as the twist about `c` with radius `ρ` by the angle `2 π`, and
suppose that every marked point lies in the disc of radius `ρ / 2` about `c` or at distance at
least `ρ` from `c`.  Let `F` be a continuous self-map of the cover that lies above the action of
`g`, commutes with the covering transformations and fixes the base point.  At a point of the
cover above a configuration `{x, y}` with `x` in the disc of radius `ρ / 2` and `y` at distance
at least `ρ` from `c`, the map `F` is the covering transformation `q ^ m`, where `m` is the
number of marked points in the disc of radius `ρ / 2`: along the twists from the identity to
`g`, the difference of `x` and each of these marked points turns once, and nothing else
turns. -/
theorem eq_deck_of_rotate_two_pi {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1)
    (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate c ρ (2 * Real.pi) z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖)
    {F : LKCover P → LKCover P} (hF : Continuous F)
    (hproj : ∀ x, proj P (F x) = PairConfig.map P g (proj P x))
    (hdeck : ∀ a x, F (deck P a x) = deck P a (F x)) (hbase : F (base P) = base P)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (hx : ‖(x : ℂ) - c‖ ≤ ρ / 2) (hy : ρ ≤ ‖(y : ℂ) - c‖)
    (ξ : LKCover P) (hξ : proj P ξ = PairConfig.mk P x y hxP hyP hxy) :
    F ξ = deck P (Multiplicative.ofAdd
      (((P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℤ), (0 : ℤ))) ξ := by
  obtain ⟨h1, h2⟩ := logs_of_family (continuous_turnFamily c hρ.ne') (turnFamily_injective c ρ)
    (turnFamily_zero c ρ) g (fun z => (turnFamily_one c ρ z).trans (hg z).symm) hF hproj hdeck
    hbase ξ
  have hout : ∀ b : ℂ, ‖b‖ = 1 → ρ ≤ ‖b - c‖ := fun b hb => by
    have := norm_sub_norm_le b c
    linarith
  have hnot : ∀ b : ℂ, ρ ≤ ‖b - c‖ → ¬ ‖b - c‖ ≤ ρ / 2 := fun b hb h =>
    absurd (h.trans_lt (half_lt_self hρ)) (not_lt.2 hb)
  have hB1 : Complex.logChange (fun s : unitInterval =>
      movedProd P (turnFamily c ρ) (s, PairConfig.base P)) = 0 := by
    have h := logChange_movedProd_turnFamily hρ hP
      (not_mem_punctures_of_norm_eq_one P norm_baseWest)
      (not_mem_punctures_of_norm_eq_one P norm_baseEast)
      (x := ⟨baseWest, by simp [norm_baseWest]⟩) (y := ⟨baseEast, by simp [norm_baseEast]⟩)
      (fun h => baseWest_ne_baseEast (congrArg Subtype.val h))
      (Or.inr (hout _ norm_baseWest)) (Or.inr (hout _ norm_baseEast))
    rw [if_neg (hnot _ (hout _ norm_baseWest)), if_neg (hnot _ (hout _ norm_baseEast)),
      add_zero] at h
    exact h
  have hB2 : Complex.logChange (fun s : unitInterval =>
      movedSep P (turnFamily c ρ) (s, PairConfig.base P)) = 0 := by
    have h := logChange_movedSep_turnFamily (P := P) hρ
      (not_mem_punctures_of_norm_eq_one P norm_baseWest)
      (not_mem_punctures_of_norm_eq_one P norm_baseEast)
      (x := ⟨baseWest, by simp [norm_baseWest]⟩) (y := ⟨baseEast, by simp [norm_baseEast]⟩)
      (fun h => baseWest_ne_baseEast (congrArg Subtype.val h))
      (Or.inr (hout _ norm_baseWest)) (Or.inr (hout _ norm_baseEast))
    rw [if_neg fun h' => hnot _ (hout _ norm_baseWest) h'.1] at h
    exact h
  rw [hξ, hB1, logChange_movedProd_turnFamily hρ hP hxP hyP hxy (Or.inl hx) (Or.inr hy),
    if_pos hx, if_neg (hnot _ hy)] at h1
  rw [hξ, hB2, logChange_movedSep_turnFamily hρ hxP hyP hxy (Or.inl hx) (Or.inr hy),
    if_neg fun h' => hnot _ hy h'.2] at h2
  have hgx : g.1 x = x := Subtype.ext (by
    rw [hg, DiscTwist.rotate_of_le_half hρ _ hx]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    ring)
  have hgy : g.1 y = y := Subtype.ext (by rw [hg, DiscTwist.rotate_of_le hρ _ hy])
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show proj P (F ξ) = proj P ξ
    rw [hproj, hξ]
    exact Quotient.sound (Or.inl (Prod.ext hgx hgy))
  · rw [h1, deck_logProd]
    simp
  · rw [h2, deck_logSep]
    simp

end LKCover

end Braid

/-
The diffeomorphism that straightens a zigzag onto one circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleDiffeo

/-!
# Fold coordinates

The reflection of the circle of length four that fixes `1/3` and `5/3` is to be an honest
reflection near `1/3`: it comes from a diffeomorphism `Φ` carrying `-1`, `1`, `3` to `-7/3`,
`1/3`, `5/3` and a translation near `1`. Minus the reflection, `M`, is then the translation by
`-2/3` around `1/3`, and `M ∘ M` and a translate of `M⁻¹` fit together to one map that carries a
zigzag `[-1, 3]` into the arc `[-5/3, 5/3]`.

## Main definitions

* `ConformalNet.FoldCoordinate`: such diffeomorphisms `Φ`.
* `ConformalNet.FoldCoordinate.turn`, `turnInv`, `straighten`: `M`, `M⁻¹` and the map of a zigzag.

## Main results

* `ConformalNet.FoldCoordinate.nonempty`: fold coordinates exist.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ConformalNet

namespace IsCircleDiffeo

variable {Φ : ℝ → ℝ}

/-- A lift turned about two axes. -/
theorem reflect (h : IsCircleDiffeo Φ) (c d : ℝ) : IsCircleDiffeo fun t => c - Φ (d - t) where
  contDiff := contDiff_const.sub (h.contDiff.comp (contDiff_const.sub contDiff_id))
  deriv_pos t := by
    rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact h.deriv_pos _
  map_add_four t := by
    show c - Φ (d - (t + 4)) = c - Φ (d - t) + 4
    have := h.map_add_four (d - (t + 4))
    rw [show d - (t + 4) + 4 = d - t by ring] at this
    linarith

/-- A lift with a translation before and after. -/
theorem translate (h : IsCircleDiffeo Φ) (c d : ℝ) : IsCircleDiffeo fun t => Φ (t + c) + d where
  contDiff := (h.contDiff.comp (contDiff_id.add contDiff_const)).add contDiff_const
  deriv_pos t := by
    rw [deriv_add_const, deriv_comp_add_const]
    exact h.deriv_pos _
  map_add_four t := by
    show Φ (t + 4 + c) + d = Φ (t + c) + d + 4
    rw [add_right_comm t, h.map_add_four]
    ring

/-- A diffeomorphism that fixes the arc `[-1, 1]` and carries `2` to `4/3`. -/
theorem exists_squeeze :
    ∃ G, IsCircleDiffeo G ∧ (∀ t, |t| ≤ 1 → G t = t) ∧ G 2 = 4 / 3 := by
  let θ : ℝ → ℝ := fun t => Real.smoothTransition (-2 * Real.cos (Real.pi / 2 * t))
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hθp : Function.Periodic θ 4 := fun t => by
    show Real.smoothTransition _ = Real.smoothTransition _
    rw [show Real.pi / 2 * (t + 4) = Real.pi / 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hzero : ∀ t, |t| ≤ 1 → θ t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h : 0 ≤ Real.cos (Real.pi / 2 * t) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [(abs_le.1 ht).1, Real.pi_pos], by nlinarith [(abs_le.1 ht).2, Real.pi_pos]⟩
    linarith
  have hone : ∀ t, |t - 2| ≤ 2 / 3 → θ t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h : 1 / 2 ≤ Real.cos (Real.pi / 2 * (t - 2)) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (Real.pi / 2 * (t - 2)), abs_mul,
        abs_of_pos (half_pos Real.pi_pos)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    rw [show Real.pi / 2 * (t - 2) = Real.pi / 2 * t - Real.pi by ring, Real.cos_sub_pi] at h
    linarith
  have hdθ : Function.Periodic (deriv θ) 4 := fun t => by
    rw [← deriv_comp_add_const θ 4 t, funext hθp]
  obtain ⟨R, hR⟩ := (hdθ.compact_of_continuous (by norm_num)
    (hθ.continuous_deriv (by simp))).bddAbove_image continuous_abs.continuousOn
  have hR' : ∀ t, |deriv θ t| ≤ R := fun t => hR ⟨_, ⟨t, rfl⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hn0 : (0 : ℝ) < n := ((abs_nonneg _).trans (hR' 0)).trans_lt hn
  set s : ℝ := 2 / 3 / n with hs
  have hs0 : 0 < s := by positivity
  have hsn : (n : ℝ) * s = 2 / 3 := by rw [hs]; field_simp
  let H : ℝ → ℝ := fun t => t - s * θ t
  have hH : IsCircleDiffeo H := by
    refine ⟨contDiff_id.sub (contDiff_const.mul hθ), fun t => ?_, fun t => ?_⟩
    · have hd : HasDerivAt H (1 - s * deriv θ t) t :=
        (hasDerivAt_id' t).fun_sub (((hθ.differentiable (by simp)) t).hasDerivAt.const_mul s)
      rw [hd.deriv]
      have : s * |deriv θ t| < 1 := by
        have h1 := mul_le_mul_of_nonneg_left (hR' t) hs0.le
        have h2 := mul_lt_mul_of_pos_left hn hs0
        linarith
      nlinarith [le_abs_self (deriv θ t), mul_le_mul_of_nonneg_left (le_abs_self (deriv θ t)) hs0.le]
    · show t + 4 - s * θ (t + 4) = t - s * θ t + 4
      rw [hθp t]
      ring
  have key : ∀ k : ℕ, k ≤ n → IsCircleDiffeo H^[k] ∧ (∀ t, |t| ≤ 1 → H^[k] t = t) ∧
      H^[k] 2 = 2 - k * s := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨IsCircleDiffeo.refl, fun t _ => rfl, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hd, hfix, hmove⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ']
      refine ⟨hH.comp hd, fun t ht => ?_, ?_⟩
      · show H (H^[k] t) = t
        rw [hfix t ht]
        show t - s * θ t = t
        rw [hzero t ht, mul_zero, sub_zero]
      · show H (H^[k] 2) = _
        have hk' : (k : ℝ) * s ≤ 2 / 3 := hsn ▸
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_succ_le hk)) hs0.le
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * s := by positivity
        rw [hmove]
        show 2 - (k : ℝ) * s - s * θ (2 - k * s) = _
        rw [hone _ (by rw [abs_le]; constructor <;> linarith)]
        push_cast
        ring
  obtain ⟨hd, hfix, hmove⟩ := key n le_rfl
  exact ⟨H^[n], hd, hfix, by rw [hmove, hsn]; norm_num⟩

end IsCircleDiffeo

/-- A diffeomorphism of the circle carrying `-1`, `3` to `-7/3`, `5/3` that is the translation by
`-2/3` around `1`, with its inverse. -/
structure FoldCoordinate where
  /-- The map. -/
  toFun : ℝ → ℝ
  /-- The inverse. -/
  invFun : ℝ → ℝ
  /-- It is a diffeomorphism. -/
  diffeo : IsCircleDiffeo toFun
  /-- So is the inverse. -/
  diffeo_inv : IsCircleDiffeo invFun
  /-- The inverse is a left inverse. -/
  left_inv : ∀ t, invFun (toFun t) = t
  /-- The inverse is a right inverse. -/
  right_inv : ∀ t, toFun (invFun t) = t
  /-- The upper half ends at `1/3`, near which the map is a translation. -/
  toFun_one_add : ∀ t, |t| ≤ 1 → toFun (1 + t) = 1 / 3 + t
  /-- The lower half ends at `5/3`. -/
  toFun_three : toFun 3 = 5 / 3

namespace FoldCoordinate

/-- **Fold coordinates exist.** -/
theorem nonempty : Nonempty FoldCoordinate := by
  obtain ⟨G, hG, hfix, htwo⟩ := IsCircleDiffeo.exists_squeeze
  have h := hG.translate (-1) (1 / 3)
  obtain ⟨Ψ, hΨ, hl, hr⟩ := h.exists_inverse
  refine ⟨⟨_, Ψ, h, hΨ, hl, hr, fun t ht => ?_, ?_⟩⟩
  · show G (1 + t + -1) + 1 / 3 = _
    rw [show (1 : ℝ) + t + -1 = t by ring, hfix t ht]
    ring
  · show G (3 + -1) + 1 / 3 = _
    rw [show (3 : ℝ) + -1 = 2 by norm_num, htwo]
    norm_num

variable (F : FoldCoordinate)

/-- Minus the reflection of the circle that fixes `1/3` and `5/3`. -/
def turn (x : ℝ) : ℝ := -F.toFun (2 - F.invFun x)

/-- The inverse of `turn`. -/
def turnInv (w : ℝ) : ℝ := F.toFun (2 - F.invFun (-w))

/-- `turn` after `turnInv`. -/
theorem turn_turnInv (w : ℝ) : F.turn (F.turnInv w) = w := by
  rw [turn, turnInv, F.left_inv, sub_sub_cancel, F.right_inv, neg_neg]

/-- `turnInv` after `turn`. -/
theorem turnInv_turn (x : ℝ) : F.turnInv (F.turn x) = x := by
  rw [turn, turnInv, neg_neg, F.left_inv, sub_sub_cancel, F.right_inv]

/-- `turn` is a diffeomorphism of the circle. -/
theorem diffeo_turn : IsCircleDiffeo F.turn := by
  have h := (F.diffeo.reflect 0 2).comp F.diffeo_inv
  rwa [show (fun t => 0 - F.toFun (2 - t)) ∘ F.invFun = F.turn from
    funext fun x => zero_sub _] at h

/-- `turnInv` is a diffeomorphism of the circle. -/
theorem diffeo_turnInv : IsCircleDiffeo F.turnInv := by
  have h := F.diffeo.comp (F.diffeo_inv.reflect 2 0)
  rwa [show F.toFun ∘ (fun t => 2 - F.invFun (0 - t)) = F.turnInv from
    funext fun w => congrArg (fun t => F.toFun (2 - F.invFun t)) (zero_sub w)] at h

/-- Around `1/3` the turn is a translation. -/
theorem turn_eq_sub {x : ℝ} (h₁ : -(2 / 3) ≤ x) (h₂ : x ≤ 4 / 3) : F.turn x = x - 2 / 3 := by
  have h : F.invFun x = 1 + (x - 1 / 3) := by
    have e := F.toFun_one_add (x - 1 / 3) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [show (1 : ℝ) / 3 + (x - 1 / 3) = x by ring] at e
    rw [← e, F.left_inv, e]
  rw [turn, h, show 2 - (1 + (x - 1 / 3)) = 1 + (1 / 3 - x) by ring,
    F.toFun_one_add _ (abs_le.2 ⟨by linarith, by linarith⟩)]
  ring

/-- Around `-1/3` its inverse is the opposite translation. -/
theorem turnInv_eq_add {w : ℝ} (h₁ : -(4 / 3) ≤ w) (h₂ : w ≤ 2 / 3) :
    F.turnInv w = w + 2 / 3 := by
  have e := F.turn_eq_sub (x := w + 2 / 3) (by linarith) (by linarith)
  rw [add_sub_cancel_right] at e
  conv_lhs => rw [← e]
  exact F.turnInv_turn _

/-- The value at the other fixed point of the reflection. -/
theorem turn_neg_seven_thirds : F.turn (-(7 / 3)) = -(5 / 3) := by
  have e : F.toFun (-1) = -(7 / 3) := by
    have h := F.diffeo.map_add_four (-1)
    norm_num [F.toFun_three] at h
    linarith
  rw [← e, turn, F.left_inv, show (2 : ℝ) - -1 = 3 by norm_num, F.toFun_three]

/-- The value a turn later. -/
theorem turn_five_thirds : F.turn (5 / 3) = 7 / 3 := by
  have h := F.diffeo_turn.map_add_four (-(7 / 3))
  rw [show -(7 / 3 : ℝ) + 4 = 5 / 3 by norm_num, F.turn_neg_seven_thirds] at h
  linarith

/-- The map of a zigzag. -/
def straighten (x : ℝ) : ℝ := if x ≤ 1 then F.turn (F.turn x) else F.turnInv (x - 2)

/-- Left of `4/3` the map of a zigzag is the turn twice. -/
theorem straighten_of_le {x : ℝ} (h : x ≤ 4 / 3) : F.straighten x = F.turn (F.turn x) := by
  rw [straighten]
  split_ifs with h'
  · rfl
  · rw [F.turn_eq_sub (x := x) (by linarith) h, F.turn_eq_sub (by linarith) (by linarith),
      F.turnInv_eq_add (by linarith) (by linarith)]
    ring

/-- Right of `2/3` the map of a zigzag is the inverse turn. -/
theorem straighten_of_ge {x : ℝ} (h : 2 / 3 ≤ x) : F.straighten x = F.turnInv (x - 2) := by
  rw [straighten]
  split_ifs with h'
  · rw [F.turn_eq_sub (x := x) (by linarith) (by linarith),
      F.turn_eq_sub (by linarith) (by linarith),
      F.turnInv_eq_add (by linarith) (by linarith)]
    ring
  · rfl

/-- On the two folds the map of a zigzag is the turn of a translate. -/
theorem straighten_mid {x : ℝ} (h₁ : 1 / 3 ≤ x) (h₂ : x ≤ 5 / 3) :
    F.straighten x = F.turn (x - 2 / 3) := by
  rcases le_total x (4 / 3) with h | h
  · rw [F.straighten_of_le h, F.turn_eq_sub (x := x) (by linarith) h]
  · rw [F.straighten_of_ge (by linarith), F.turnInv_eq_add (by linarith) (by linarith),
      F.turn_eq_sub (x := x - 2 / 3) (by linarith) (by linarith)]
    ring

/-- The fold of the first defect is translated. -/
theorem straighten_third {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ 5 / 3) :
    F.straighten x = x - 4 / 3 := by
  rw [F.straighten_of_ge (by linarith), F.turnInv_eq_add (by linarith) (by linarith)]
  ring

/-- The map of a zigzag is smooth. -/
theorem contDiff_straighten : ContDiff ℝ ∞ F.straighten := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge x 1 with h | h
  · exact (F.diffeo_turn.contDiff.comp F.diffeo_turn.contDiff).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds (show x < 4 / 3 by linarith))
        fun y hy => F.straighten_of_le (mem_Iio.1 hy).le)
  · exact (F.diffeo_turnInv.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Ioi_mem_nhds (show 2 / 3 < x by linarith))
        fun y hy => F.straighten_of_ge (mem_Ioi.1 hy).le)

/-- The map of a zigzag increases. -/
theorem deriv_straighten_pos (x : ℝ) : 0 < deriv F.straighten x := by
  rcases lt_or_ge x 1 with h | h
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem
      (Iio_mem_nhds (show x < 4 / 3 by linarith))
      fun y hy => F.straighten_of_le (mem_Iio.1 hy).le)]
    exact (F.diffeo_turn.comp F.diffeo_turn).deriv_pos x
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem
      (Ioi_mem_nhds (show 2 / 3 < x by linarith))
      fun y hy => F.straighten_of_ge (mem_Ioi.1 hy).le), deriv_comp_sub_const]
    exact F.diffeo_turnInv.deriv_pos _

/-- The map of a zigzag carries `[-1, 3]` into the arc `[-5/3, 5/3]`. -/
theorem straighten_mem {x : ℝ} (h : x ∈ Icc (-1 : ℝ) 3) :
    F.straighten x ∈ Icc (-(5 / 3) : ℝ) (5 / 3) := by
  have hmono := (strictMono_of_deriv_pos F.deriv_straighten_pos).monotone
  have hM := F.diffeo_turn.strictMono.monotone
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (hmono h.1)
    rw [F.straighten_of_le (by norm_num), ← F.turn_neg_seven_thirds]
    refine hM (le_trans ?_ ((le_of_eq F.turn_neg_seven_thirds.symm).trans (hM ?_)))
    · norm_num
    · norm_num
  · refine (hmono h.2).trans ?_
    rw [F.straighten_of_ge (by norm_num), show (3 : ℝ) - 2 = 1 by norm_num]
    calc F.turnInv 1 ≤ F.turnInv (7 / 3) := F.diffeo_turnInv.strictMono.monotone (by norm_num)
      _ = 5 / 3 := by rw [← F.turn_five_thirds, F.turnInv_turn]

end FoldCoordinate

end ConformalNet

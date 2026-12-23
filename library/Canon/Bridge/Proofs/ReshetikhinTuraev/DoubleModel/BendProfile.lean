/-
The height of the double over a point of the seam.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.HandlebodyDomain
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Radial

/-!
# Bending the seam

The double of the handlebody is the set where the profile is the square of the height.  Along the
seam the height is an odd increasing function of the parameter, linear near the middle and the
square root of the level of the collar from two on.

## Main definitions

* `Canon.DoubleModel.bendHeight`.

## Main results

* `Canon.DoubleModel.bendHeight_of_two_le`, `Canon.DoubleModel.exists_bendHeight_eq`,
  `Canon.DoubleModel.contDiffAt_bendInv`.
-/

noncomputable section

open Set Function Filter Real
open scoped Topology ContDiff

namespace Canon.DoubleModel

variable (g : ℕ)

/-- The slope of the height at the middle of the seam. -/
def bendSlope : ℝ := √(StandardCollar.level g / 2) / 2

/-- The switch from the linear height to the square root. -/
def bendSwitch (s : ℝ) : ℝ := smoothTransition (s - 1)

/-- Half of the height. -/
def bendHalf (s : ℝ) : ℝ :=
  bendSlope g * s / 2 + bendSwitch s * (√(collarLevel g s) - bendSlope g * s)

/-- The height over the seam. -/
def bendHeight (s : ℝ) : ℝ := bendHalf g s - bendHalf g (-s)

/-- The slope of the height at the middle is positive. -/
theorem bendSlope_pos : 0 < bendSlope g :=
  half_pos (Real.sqrt_pos.2 (half_pos (StandardCollar.level_spec g).1))

/-- The height over the seam is odd. -/
theorem bendHeight_neg (s : ℝ) : bendHeight g (-s) = -bendHeight g s := by
  rw [bendHeight, bendHeight, neg_neg]; ring

/-- The height vanishes at the middle of the seam. -/
theorem bendHeight_zero : bendHeight g 0 = 0 := by simp [bendHeight]

/-- From `-1` on the height moves from linear to the square root of the level. -/
theorem bendHeight_eq {s : ℝ} (h : -1 ≤ s) :
    bendHeight g s =
      bendSlope g * s + bendSwitch s * (√(collarLevel g s) - bendSlope g * s) := by
  rw [bendHeight, bendHalf, bendHalf, show bendSwitch (-s) = 0 from
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From two on the height is the square root of the level of the collar. -/
theorem bendHeight_of_two_le {s : ℝ} (h : 2 ≤ s) : bendHeight g s = √(collarLevel g s) := by
  rw [bendHeight_eq g (by linarith), show bendSwitch s = 1 from
    smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The height over the seam is smooth. -/
theorem contDiff_bendHeight : ContDiff ℝ ∞ (bendHeight g) := by
  have hr : ContDiff ℝ ∞ fun s => √(collarLevel g s) :=
    (contDiff_collarLevel g).sqrt fun s => (collarLevel_mem g s).1.ne'
  have hb : ContDiff ℝ ∞ bendSwitch :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hw : ContDiff ℝ ∞ (bendHalf g) :=
    ((contDiff_const.mul contDiff_id).div_const 2).add
      (hb.mul (hr.sub (contDiff_const.mul contDiff_id)))
  exact hw.sub (hw.comp contDiff_neg)

/-- Up to two the linear height stays below the square root of the level. -/
theorem slope_mul_le_sqrt {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 2) :
    bendSlope g * s ≤ √(collarLevel g s) := by
  have h1 : bendSlope g * s ≤ √(StandardCollar.level g / 2) := by
    rw [bendSlope]
    nlinarith [Real.sqrt_nonneg (StandardCollar.level g / 2)]
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  rw [← collarLevel_zero]
  exact (strictMono_collarLevel g).monotone h0

/-- The height has a positive derivative on the upper half of the seam. -/
theorem deriv_bendHeight_pos_of_nonneg {s : ℝ} (h : 0 ≤ s) : 0 < deriv (bendHeight g) s := by
  have heq : bendHeight g =ᶠ[𝓝 s]
      fun t => bendSlope g * t + bendSwitch t * (√(collarLevel g t) - bendSlope g * t) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < s by linarith)] with t ht
    exact bendHeight_eq g (le_of_lt ht)
  have hL : HasDerivAt (collarLevel g) (deriv (collarLevel g) s) s :=
    ((contDiff_collarLevel g).differentiable (by simp) s).hasDerivAt
  have hr := hL.sqrt (collarLevel_mem g s).1.ne'
  have hb : HasDerivAt bendSwitch (deriv smoothTransition (s - 1)) s := by
    have := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        (s - 1)).hasDerivAt.comp s
      ((hasDerivAt_id' s).sub_const 1)
    exact this.congr_deriv (mul_one _)
  have hlin : HasDerivAt (fun t => bendSlope g * t) (bendSlope g) s := by
    simpa using (hasDerivAt_id' s).const_mul (bendSlope g)
  have hv : HasDerivAt
      (fun t => bendSlope g * t + bendSwitch t * (√(collarLevel g t) - bendSlope g * t)) _ s :=
    hlin.add (hb.mul (hr.sub hlin))
  rw [heq.deriv_eq, hv.deriv]
  set c := bendSlope g
  have hc : 0 < c := bendSlope_pos g
  set d := deriv (collarLevel g) s / (2 * √(collarLevel g s))
  have hd : 0 < d := div_pos (deriv_collarLevel_pos g s)
    (by have := Real.sqrt_pos.2 (collarLevel_mem g s).1; positivity)
  set b := bendSwitch s
  have hb0 : 0 ≤ b := smoothTransition.nonneg _
  have hb1 : b ≤ 1 := smoothTransition.le_one _
  have hdb : 0 ≤ deriv smoothTransition (s - 1) * (√(collarLevel g s) - c * s) := by
    rcases le_or_gt s 2 with h2 | h2
    · exact mul_nonneg smoothTransition.monotone.deriv_nonneg
        (sub_nonneg.2 (slope_mul_le_sqrt g h h2))
    · have h1 : smoothTransition =ᶠ[𝓝 (s - 1)] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < s - 1 by linarith)] with t ht
        exact smoothTransition.one_of_one_le (le_of_lt ht)
      rw [h1.deriv_eq, deriv_const, zero_mul]
  rcases hb1.lt_or_eq with hlt | heq1
  · nlinarith [mul_pos (sub_pos.2 hlt) hc, mul_nonneg hb0 hd.le]
  · nlinarith

/-- The height has a positive derivative everywhere. -/
theorem deriv_bendHeight_pos (s : ℝ) : 0 < deriv (bendHeight g) s := by
  rcases le_total 0 s with h | h
  · exact deriv_bendHeight_pos_of_nonneg g h
  · have e : bendHeight g = fun t => -bendHeight g (-t) := funext fun t => by
      rw [bendHeight_neg, neg_neg]
    rw [e, show deriv (fun t => -bendHeight g (-t)) s = deriv (bendHeight g) (-s) by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]]
    exact deriv_bendHeight_pos_of_nonneg g (by linarith)

/-- The height increases strictly. -/
theorem strictMono_bendHeight : StrictMono (bendHeight g) :=
  strictMono_of_deriv_pos (deriv_bendHeight_pos g)

/-- The height stays below the square root of the total level. -/
theorem bendHeight_lt_sqrt (s : ℝ) : bendHeight g s < √(StandardCollar.level g) := by
  refine ((strictMono_bendHeight g).monotone (le_max_left s 2)).trans_lt ?_
  rw [bendHeight_of_two_le g (le_max_right s 2)]
  exact Real.sqrt_lt_sqrt (collarLevel_mem g _).1.le (collarLevel_mem g _).2

/-- The square of the height stays below the total level. -/
theorem sq_bendHeight_lt (s : ℝ) : bendHeight g s ^ 2 < StandardCollar.level g := by
  have h1 := bendHeight_lt_sqrt g s
  have h2 := bendHeight_lt_sqrt g (-s)
  rw [bendHeight_neg] at h2
  calc bendHeight g s ^ 2 < √(StandardCollar.level g) ^ 2 :=
        sq_lt_sq' (by linarith) h1
    _ = _ := Real.sq_sqrt (StandardCollar.level_spec g).1.le

/-- The square of the height is a level between `0` and the total level. -/
theorem sq_bendHeight_mem (s : ℝ) : bendHeight g s ^ 2 ∈ Ico 0 (StandardCollar.level g) :=
  ⟨sq_nonneg _, sq_bendHeight_lt g s⟩

/-- Every height whose square is below the depth lies over the seam. -/
theorem exists_bendHeight_eq {t : ℝ} (h : t ^ 2 < StandardCollar.level g) :
    ∃ s, bendHeight g s = t := by
  have hL := (StandardCollar.level_spec g).1
  have key : ∀ u : ℝ, 0 ≤ u → u ^ 2 < StandardCollar.level g → ∃ s, bendHeight g s = u := by
    intro u hu hu2
    obtain ⟨s₁, hs₁⟩ : ∃ s, Real.sigmoid s = (u ^ 2 / StandardCollar.level g + 1) / 2 :=
      (Set.ext_iff.1 Real.range_sigmoid _).2
        ⟨by positivity, by linarith [(div_lt_one hL).2 hu2]⟩
    have h2 : u ≤ bendHeight g (max s₁ 2) := by
      rw [bendHeight_of_two_le g (le_max_right _ _)]
      refine Real.le_sqrt_of_sq_le (le_trans ?_
        ((strictMono_collarLevel g).monotone (le_max_left s₁ 2)))
      rw [collarLevel, hs₁]
      field_simp
      nlinarith
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ max s₁ 2 by positivity)
      (contDiff_bendHeight g).continuous.continuousOn
      (show u ∈ Icc (bendHeight g 0) (bendHeight g (max s₁ 2)) by
        rw [bendHeight_zero]; exact ⟨hu, h2⟩)
    exact ⟨s, hs⟩
  rcases le_total 0 t with h0 | h0
  · exact key t h0 h
  · obtain ⟨s, hs⟩ := key (-t) (by linarith) (by simpa using h)
    exact ⟨-s, by rw [bendHeight_neg, hs, neg_neg]⟩

/-- The parameter of a height. -/
def bendInv (t : ℝ) : ℝ := invFunOn (bendHeight g) univ t

/-- The parameter of the height at `s` is `s`. -/
theorem bendInv_bendHeight (s : ℝ) : bendInv g (bendHeight g s) = s :=
  (strictMono_bendHeight g).injective.injOn.leftInvOn_invFunOn (mem_univ s)

/-- A height whose square is below the total level is the height at its parameter. -/
theorem bendHeight_bendInv {t : ℝ} (h : t ^ 2 < StandardCollar.level g) :
    bendHeight g (bendInv g t) = t := by
  obtain ⟨s, rfl⟩ := exists_bendHeight_eq g h
  rw [bendInv_bendHeight]

/-- The parameter is smooth in the heights whose square is below the total level. -/
theorem contDiffAt_bendInv {t : ℝ} (h : t ^ 2 < StandardCollar.level g) :
    ContDiffAt ℝ ∞ (bendInv g) t := by
  obtain ⟨s, rfl⟩ := exists_bendHeight_eq g h
  exact contDiffAt_invFunOn isOpen_univ (contDiff_bendHeight g).contDiffOn
    (strictMono_bendHeight g).injective.injOn (mem_univ s) (deriv_bendHeight_pos g s)

end Canon.DoubleModel

end

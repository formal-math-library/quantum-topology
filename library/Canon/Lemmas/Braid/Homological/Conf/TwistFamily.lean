import Canon.Lemmas.Braid.Homological.Conf.CentredLog
import Canon.Lemmas.Braid.Homological.Conf.RayShapes
import Canon.Lemmas.Braid.Homological.Config.LiftLogs

/-!
# The changes of the logarithms along the half twist

The half twist `σ_i` of the standard punctures is the end of the family of twists by the angles
`s π`, `s ∈ [0, 1]`.  Along it the logarithms of the differences of two moving points change as
follows, in the branches `lowerLog` and `centredLog`: not at all, after the branches are carried
along, except that a point of the disc of the two punctures adds one turn to the sum over the
punctures.

## Main definitions and results

* `Braid.Config.twistPath n i`: the family.
* `Braid.Config.pairLog n i`: the centred logarithm in the coordinate of the two punctures.
* `Braid.Config.logChange_twistPath_prod_of_im_neg`,
  `Braid.Config.logChange_twistPath_prod_of_norm_lt_one`,
  `Braid.Config.logChange_twistPath_far`, `Braid.Config.logChange_twistPath_pair`,
  `Braid.Config.logChange_twistPath_pair_window`: the changes.
-/

open Complex Set Metric

namespace Braid

namespace LKCover

/-- Along a curve that avoids the closed upward half axis the logarithm changes by the difference
of the values of `lowerLog`. -/
theorem logChange_eq_lowerLog {γ : unitInterval → ℂ} (hγ : Continuous γ)
    (h : ∀ s, ¬((γ s).re = 0 ∧ 0 ≤ (γ s).im)) :
    logChange γ = lowerLog (γ 1) - lowerLog (γ 0) :=
  logChange_eq (ℓ := fun s => lowerLog (γ s))
    (continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := lowerLog) (continuousAt_lowerLog (h s)) hγ.continuousAt)
    fun s => exp_lowerLog fun e => h s (by simp [e])

/-- For two points below the axis the centred logarithms at either of them differ by a half
turn. -/
theorem centredLog_swap {z r : ℂ} (hz : z.im < 0) (hr : r.im < 0) (h : arg z < arg r) :
    centredLog z r = centredLog r z + Real.pi * I := by
  have hc : IsCentred z r := ⟨hr, Or.inr h.ne⟩
  have hc' : IsCentred r z := ⟨hz, Or.inr h.ne'⟩
  obtain ⟨hz1, hz2⟩ := Ray.arg_mem_of_im_neg hz
  obtain ⟨hr1, hr2⟩ := Ray.arg_mem_of_im_neg hr
  have him : 0 < (r / z).im := by
    have hn : 0 < normSq z := normSq_pos.2 hc'.ne_zero
    have hsin : 0 < Real.sin (arg r - arg z) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [div_im, ← sub_div]
    refine div_pos ?_ hn
    rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z, ← norm_mul_cos_arg r, ← norm_mul_sin_arg r]
    have e : ‖r‖ * Real.sin (arg r) * (‖z‖ * Real.cos (arg z)) -
        ‖r‖ * Real.cos (arg r) * (‖z‖ * Real.sin (arg z)) =
          ‖r‖ * ‖z‖ * Real.sin (arg r - arg z) := by
      rw [Real.sin_sub]
      ring
    rw [e]
    exact mul_pos (mul_pos (norm_pos_iff.2 hc.ne_zero) (norm_pos_iff.2 hc'.ne_zero)) hsin
  have h1 : (1 - r / z).im < 0 := by simpa using him
  have h2 : 0 < (1 - z / r).im := by
    have : (z / r).im < 0 := by
      rw [← inv_div r z, inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos him)
        (normSq_pos.2 fun e => by simp [e] at him)
    simpa using this
  refine eq_of_exp_eq_of_im_lt ?_ ?_ ?_
  · rw [exp_centredLog hc, exp_add, exp_centredLog hc', exp_pi_mul_I]
    ring
  all_goals
    have a1 := arg_neg_iff.2 h1
    have a2 := arg_nonneg_iff.2 h2.le
    have := neg_pi_lt_arg (1 - r / z)
    have := arg_le_pi (1 - z / r)
    have := im_lowerLog_of_im_neg hz
    have := im_lowerLog_of_im_neg hr
    rw [add_im, im_centredLog, im_centredLog]
    simp
    linarith

end LKCover

namespace Config

open LKCover

variable {n : ℕ}

/-- The twist by the angle `s π` in the coordinate of the two punctures. -/
noncomputable def turn (s : unitInterval) (u : ℂ) : ℂ :=
  u * exp ((((s : ℝ) * (Real.pi * (1 - Ray.ramp ‖u‖)) : ℝ) : ℂ) * I)

/-- The twist preserves the norm. -/
theorem norm_turn (s : unitInterval) (u : ℂ) : ‖turn s u‖ = ‖u‖ := by
  rw [turn, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- Up to the radius one the twist is a rotation. -/
theorem turn_of_norm_le_one (s : unitInterval) {u : ℂ} (h : ‖u‖ ≤ 1) :
    turn s u = u * exp ((((s : ℝ) * Real.pi : ℝ) : ℂ) * I) := by
  simp [turn, Ray.ramp_of_le_one h]

/-- From the radius two on the twist is the identity. -/
theorem turn_of_two_le_norm (s : unitInterval) {u : ℂ} (h : 2 ≤ ‖u‖) : turn s u = u := by
  simp [turn, Ray.ramp_of_two_le h]

/-- If a point and its half turn are below the axis, so is the twist in between, and its argument
moves affinely. -/
theorem im_turn_neg {u : ℂ} (hu : u.im < 0) (hu' : (Ray.halfTurn u).im < 0) (s : unitInterval) :
    (turn s u).im < 0 ∧ arg (turn s u) = arg u + (s : ℝ) * (Real.pi * (1 - Ray.ramp ‖u‖)) := by
  obtain ⟨h1, h2⟩ := Ray.arg_mem_of_im_neg hu
  have hne : u ≠ 0 := fun e => by simp [e] at hu
  have hk : 0 ≤ Real.pi * (1 - Ray.ramp ‖u‖) :=
    mul_nonneg Real.pi_pos.le (by linarith [Ray.ramp_le_one ‖u‖])
  have hk' : Real.pi * (1 - Ray.ramp ‖u‖) ≤ Real.pi := by
    nlinarith [Ray.ramp_nonneg ‖u‖, Real.pi_pos]
  have hend : arg u + Real.pi * (1 - Ray.ramp ‖u‖) < 0 := by
    by_contra hcon
    have h := hu'
    rw [Ray.halfTurn, ← norm_mul_exp_arg_mul_I u, mul_assoc, ← exp_add,
      norm_mul_exp_arg_mul_I, ← add_mul, ← ofReal_add, im_ofReal_mul, exp_ofReal_mul_I_im] at h
    exact (mul_nonneg (norm_nonneg u) (Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hcon)
      (by linarith))).not_gt h
  refine Ray.im_mul_exp_neg_and_arg_mul_exp hne ?_ ?_
  · nlinarith [mul_nonneg s.2.1 hk]
  · nlinarith [mul_le_mul_of_nonneg_right s.2.2 hk]

/-- The family of twists about the midpoint of the punctures `i`, `i + 1` that ends at the half
twist. -/
noncomputable def twistPath (n i : ℕ) (s : unitInterval) (z : closedBall (0 : ℂ) 1) : ℂ :=
  DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) ((s : ℝ) * Real.pi) z

/-- The family in the coordinate. -/
theorem twistCoord_twistPath (n i : ℕ) (s : unitInterval) (z : closedBall (0 : ℂ) 1) :
    twistCoord n i (twistPath n i s z) = turn s (twistCoord n i z) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp : DiscTwist.profile (2 / ((n : ℝ) + 1)) ‖(z : ℂ) - (standardMid n i : ℂ)‖ =
      1 - Ray.ramp ‖twistCoord n i z‖ := by
    rw [norm_twistCoord]
    set r := ‖(z : ℂ) - (standardMid n i : ℂ)‖
    have e : 2 * (2 / ((n : ℝ) + 1) - r) / (2 / ((n : ℝ) + 1)) = 2 - r * ((n : ℝ) + 1) := by
      field_simp
    rw [DiscTwist.profile, e, Ray.ramp]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rw [twistPath, DiscTwist.rotate, hp, twistCoord, turn]
  simp only [twistCoord]
  push_cast
  ring_nf

variable (i : Fin (n - 1))

/-- The family is jointly continuous. -/
theorem continuous_twistPath :
    Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => twistPath n i q.1 q.2 :=
  DiscTwist.continuous_rotate_comp (r := fun _ => 2 / ((n : ℝ) + 1)) _ continuous_const
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    (continuous_subtype_val.comp continuous_snd) fun _ => by positivity

/-- Each member of the family is injective. -/
theorem twistPath_injective (s : unitInterval) : Function.Injective (twistPath n i s) :=
  fun z w h => by
    have h1 := congrArg
      (DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) (-((s : ℝ) * Real.pi))) h
    simp only [twistPath, DiscTwist.rotate_rotate, neg_add_cancel, DiscTwist.rotate_zero] at h1
    exact Subtype.ext h1

/-- The family starts at the inclusion. -/
theorem twistPath_zero (z : closedBall (0 : ℂ) 1) : twistPath n i 0 z = z := by
  simp [twistPath, DiscTwist.rotate_zero]

/-- The family ends at the half twist. -/
theorem twistPath_one (z : closedBall (0 : ℂ) 1) :
    twistPath n i 1 z = ((halfTwist n i).1 z : ℂ) := by
  show DiscTwist.rotate _ _ _ _ = DiscTwist.rotate _ _ _ _
  simp

/-- The family fixes the boundary. -/
theorem twistPath_of_norm_eq_one (s : unitInterval) (z : closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ = 1) : twistPath n i s z = z :=
  DiscTwist.rotate_of_norm_eq_one (by positivity)
    (norm_standardMid_add_le i.isLt (two_div_le_three_div n)) _ hz

/-- The family stays in the disc. -/
theorem norm_twistPath_le (s : unitInterval) (z : closedBall (0 : ℂ) 1) :
    ‖twistPath n i s z‖ ≤ 1 :=
  DiscTwist.norm_rotate_le (by positivity)
    (norm_standardMid_add_le i.isLt (two_div_le_three_div n)) _ (mem_closedBall_zero_iff.1 z.2)

/-- A member of the group of the disc only reorders the sum over the marked points. -/
theorem sum_image_marked {P : Finset (ball (0 : ℂ) 1)} {A : Type*} [AddCommMonoid A]
    (h : discHomeoGroup P) (g : ℂ → A) :
    ∑ p ∈ P, g ((h.1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : closedBall (0 : ℂ) 1) : ℂ) =
      ∑ p ∈ P, g (p : ℂ) := by
  have hmem : ∀ p ∈ P, ∃ q ∈ P, (h.1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ) = (q : ℂ) :=
    fun p hp => by
      obtain ⟨q, hq, e⟩ := (h.2.2 ⟨(p : ℂ), ball_subset_closedBall p.2⟩).2 ⟨p, hp, rfl⟩
      exact ⟨q, hq, e.symm⟩
  choose f hf hfe using hmem
  refine Finset.sum_bij f hf (fun p hp p' hp' e => ?_) (fun q hq => ?_) fun p hp => by rw [hfe p hp]
  · have e' := (hfe p hp).trans ((congrArg Subtype.val e).trans (hfe p' hp').symm)
    exact Subtype.ext
      (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (h.1.injective (Subtype.ext e')) :)
  · obtain ⟨p, hp, e⟩ := (h.2.2 (h.1.symm ⟨(q : ℂ), ball_subset_closedBall q.2⟩)).1
      (by rw [Homeomorph.apply_symm_apply]; exact ⟨q, hq, rfl⟩)
    refine ⟨p, hp, Subtype.ext ?_⟩
    rw [← hfe p hp, show (⟨(p : ℂ), ball_subset_closedBall p.2⟩ : closedBall (0 : ℂ) 1) =
      h.1.symm ⟨(q : ℂ), ball_subset_closedBall q.2⟩ from Subtype.ext e,
      Homeomorph.apply_symm_apply]

/-- The sum over the punctures of `lowerLog (z - p)`. -/
noncomputable def rayLog (n : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ standardPunctures n, lowerLog (z - p)

/-- The centred logarithm of the difference of two points in the coordinate of the punctures
`i`, `i + 1`, in the units of the disc. -/
noncomputable def pairLog (n i : ℕ) (z w : ℂ) : ℂ :=
  centredLog (twistCoord n i z) (twistCoord n i w) - Real.log ((n : ℝ) + 1)

/-- A marked point along the family. -/
theorem twistCoord_markedImage (s : unitInterval) (p : ball (0 : ℂ) 1) :
    twistCoord n i (markedImage (twistPath n i s) p) = turn s (twistCoord n i p) :=
  twistCoord_twistPath n i s _

/-- The coordinate of a marked point is `1`, `-1`, or real and at distance at least `3`. -/
theorem twistCoord_puncture {p : ball (0 : ℂ) 1} (hp : p ∈ standardPunctures n) :
    (twistCoord n i p = -1 ∨ twistCoord n i p = 1) ∨
      (3 ≤ |(twistCoord n i p).re| ∧ (twistCoord n i p).im = 0) := by
  by_cases h : |(twistCoord n i p).re| < 3
  · exact Or.inl (eq_or_eq_of_mem_punctures ⟨p, hp, rfl⟩ h)
  · refine Or.inr ⟨not_lt.1 h, ?_⟩
    obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1
      (⟨p, hp, rfl⟩ : (p : ℂ) ∈ punctures (standardPunctures n))
    simp [twistCoord_im, ← hj]

/-- The differences of the coordinates and of the points vanish on the same axes. -/
theorem twistCoord_sub (z w : ℂ) :
    twistCoord n i z - twistCoord n i w = (z - w) * (((n : ℝ) + 1 : ℝ) : ℂ) := by
  simp only [twistCoord]
  push_cast
  ring

/-- A difference avoids the upward axis if it does so in the coordinate. -/
theorem not_upward_of_twistCoord {z w : ℂ}
    (h : ¬((twistCoord n i z - twistCoord n i w).re = 0 ∧
      0 ≤ (twistCoord n i z - twistCoord n i w).im)) : ¬((z - w).re = 0 ∧ 0 ≤ (z - w).im) := by
  intro hh
  apply h
  rw [twistCoord_sub, re_mul_ofReal, im_mul_ofReal, hh.1, zero_mul]
  exact ⟨rfl, mul_nonneg hh.2 (by positivity)⟩

/-- On the boundary the sum of the changes along the family vanishes. -/
theorem logChange_twistPath_prod_of_norm_eq_one (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    ∑ p ∈ standardPunctures n,
      logChange (fun s => twistPath n i s z - markedImage (twistPath n i s) p) = 0 := by
  have hz0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
  have key : ∀ p ∈ standardPunctures n,
      logChange (fun s => twistPath n i s z - markedImage (twistPath n i s) p) =
        Complex.log (1 - ((halfTwist n i).1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ) / z) -
          Complex.log (1 - (p : ℂ) / z) := by
    intro p hp
    have hc : Continuous fun s => 1 - markedImage (twistPath n i s) p / (z : ℂ) :=
      continuous_const.sub (((continuous_twistPath i).comp
        (continuous_id.prodMk continuous_const)).div_const _)
    have hne : ∀ s, markedImage (twistPath n i s) p ≠ (z : ℂ) := fun s e => by
      have h1 : twistPath n i s ⟨(p : ℂ), ball_subset_closedBall p.2⟩ = twistPath n i s z :=
        e.trans (twistPath_of_norm_eq_one i s z hz).symm
      have h2 := congrArg (fun w : closedBall (0 : ℂ) 1 => ‖(w : ℂ)‖) (twistPath_injective i s h1)
      simp only [hz] at h2
      exact (mem_ball_zero_iff.1 p.2).ne h2
    have hs : ∀ s, 1 - markedImage (twistPath n i s) p / (z : ℂ) ∈ slitPlane := fun s => by
      set u := markedImage (twistPath n i s) p / (z : ℂ)
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_div, hz, div_one]
        exact norm_twistPath_le i s _
      have hu1 : u ≠ 1 := fun e => hne s (div_eq_one_iff_eq hz0 |>.1 e)
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      rw [sub_re, one_re]
      by_contra hcon
      have h1 : u.re = 1 := le_antisymm ((re_le_norm u).trans hu) (by linarith)
      have h2 : u.im = 0 := by
        have h3 : normSq u ≤ 1 := by
          rw [normSq_eq_norm_sq]
          exact pow_le_one₀ (norm_nonneg u) hu
        rw [normSq_apply, h1] at h3
        nlinarith
      exact hu1 (Complex.ext h1 h2)
    have e : (fun s => twistPath n i s z - markedImage (twistPath n i s) p) =
        fun s => (z : ℂ) * (1 - markedImage (twistPath n i s) p / (z : ℂ)) := by
      funext s
      rw [twistPath_of_norm_eq_one i s z hz]
      field_simp
    rw [e, logChange_const_mul hz0 hc fun s => slitPlane_ne_zero (hs s),
      logChange_of_mem_slitPlane hc hs]
    simp only [markedImage, twistPath_one, twistPath_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib,
    sum_image_marked (halfTwist n i) fun w => Complex.log (1 - w / (z : ℂ)), sub_self]

/-- The change against a puncture when the difference avoids the upward axis. -/
theorem logChange_twistPath_puncture (z : closedBall (0 : ℂ) 1) (p : ball (0 : ℂ) 1)
    (h : ∀ s, ¬((turn s (twistCoord n i z) - turn s (twistCoord n i p)).re = 0 ∧
      0 ≤ (turn s (twistCoord n i z) - turn s (twistCoord n i p)).im)) :
    logChange (fun s => twistPath n i s z - markedImage (twistPath n i s) p) =
      lowerLog (((halfTwist n i).1 z : ℂ) -
          ((halfTwist n i).1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ)) -
        lowerLog ((z : ℂ) - p) := by
  have hc : Continuous fun s => twistPath n i s z - markedImage (twistPath n i s) p :=
    ((continuous_twistPath i).comp (continuous_id.prodMk continuous_const)).sub
      ((continuous_twistPath i).comp (continuous_id.prodMk continuous_const))
  rw [logChange_eq_lowerLog hc fun s => not_upward_of_twistCoord i (by
    rw [twistCoord_twistPath, twistCoord_markedImage]; exact h s)]
  simp only [markedImage, twistPath_one, twistPath_zero]

/-- **A point below the axis outside the disc of the two punctures** carries its sum of
logarithms along. -/
theorem logChange_twistPath_prod_of_im_neg (z : closedBall (0 : ℂ) 1)
    (hz : (twistCoord n i z).im < 0) (hz' : (Ray.halfTurn (twistCoord n i z)).im < 0)
    (hr : 1 < ‖twistCoord n i z‖) :
    ∑ p ∈ standardPunctures n,
      logChange (fun s => twistPath n i s z - markedImage (twistPath n i s) p) =
        rayLog n ((halfTwist n i).1 z) - rayLog n z := by
  rw [rayLog, rayLog, ← sum_image_marked (halfTwist n i) fun w =>
    lowerLog (((halfTwist n i).1 z : ℂ) - w), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => logChange_twistPath_puncture i z p fun s => ?_
  have him := (im_turn_neg hz hz' s).1
  rintro ⟨hre, him'⟩
  rw [sub_re, sub_eq_zero] at hre
  rw [sub_im] at him'
  rcases twistCoord_puncture i hp with h | ⟨h3, h0⟩
  · have hu : ‖turn s (twistCoord n i p)‖ = 1 := by
      rw [norm_turn]
      rcases h with h | h <;> simp [h]
    have h1 : ‖turn s (twistCoord n i z)‖ ≤ ‖turn s (twistCoord n i p)‖ := by
      rw [norm_def, norm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [normSq_apply, normSq_apply, hre]
      nlinarith
    rw [norm_turn, hu] at h1
    linarith
  · rw [turn_of_two_le_norm s ((le_trans (by norm_num) h3).trans (abs_re_le_norm _)), h0] at him'
    linarith

/-- **A point of the disc of the two punctures** gains one turn. -/
theorem logChange_twistPath_prod_of_norm_lt_one (z : closedBall (0 : ℂ) 1)
    (hz : ‖twistCoord n i z‖ < 1) :
    ∑ p ∈ standardPunctures n,
      logChange (fun s => twistPath n i s z - markedImage (twistPath n i s) p) =
        rayLog n ((halfTwist n i).1 z) - rayLog n z + 2 * Real.pi * I := by
  have hre : |(twistCoord n i z).re| < 1 := (abs_re_le_norm _).trans_lt hz
  let a : ball (0 : ℂ) 1 := ⟨(standardCoord n i : ℂ), by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
    exact abs_standardCoord_lt (by omega)⟩
  have ha : a ∈ standardPunctures n := by
    obtain ⟨q, hq, e⟩ := (mem_punctures_standardPunctures (n := n)).2 ⟨⟨i, by omega⟩, rfl⟩
    rwa [show q = a from Subtype.ext e] at hq
  have key : ∀ p ∈ standardPunctures n,
      logChange (fun s => twistPath n i s z - markedImage (twistPath n i s) p) =
        lowerLog (((halfTwist n i).1 z : ℂ) -
            ((halfTwist n i).1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ)) -
          lowerLog ((z : ℂ) - p) + if p = a then 2 * (Real.pi : ℂ) * I else 0 := by
    intro p hp
    rcases twistCoord_puncture i hp with h | ⟨h3, h0⟩
    · have hu : ‖twistCoord n i p‖ ≤ 1 := by rcases h with h | h <;> simp [h]
      have hne : (z : ℂ) - p ≠ 0 := sub_ne_zero.2 fun e => by
        rw [e] at hz
        rcases h with h | h <;> simp [h] at hz
      have e : (fun s => twistPath n i s z - markedImage (twistPath n i s) p) =
          fun s : unitInterval =>
            ((z : ℂ) - p) * exp ((((s : ℝ) * Real.pi : ℝ) : ℂ) * I) := by
        funext s
        have h1 := twistCoord_sub i (twistPath n i s z) (markedImage (twistPath n i s) p)
        rw [twistCoord_twistPath, twistCoord_markedImage, turn_of_norm_le_one s hz.le,
          turn_of_norm_le_one s hu, ← sub_mul, twistCoord_sub] at h1
        refine mul_right_cancel₀ (b := ((((n : ℝ) + 1) : ℝ) : ℂ)) ?_ ?_
        · exact_mod_cast (by positivity : ((n : ℝ) + 1) ≠ 0)
        · linear_combination -h1
      have hend : ((halfTwist n i).1 z : ℂ) -
          ((halfTwist n i).1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ) = -((z : ℂ) - p) := by
        have := congrFun e 1
        simp only [markedImage, twistPath_one] at this
        rw [this]
        simp [exp_pi_mul_I]
      rw [hend, e, logChange_const_mul hne (by fun_prop) fun s => exp_ne_zero _,
        logChange_exp (by fun_prop)]
      have hscale := congrArg Complex.re (twistCoord_sub i z p)
      rw [re_mul_ofReal, sub_re] at hscale
      rcases h with h | h
      · have hpa : p = a :=
          Subtype.ext (twistCoord_injective n i (h.trans (twistCoord_left n i).symm))
        rw [if_pos hpa, lowerLog_neg_of_re_pos]
        · simp
          ring
        · rw [h, neg_re, one_re] at hscale
          nlinarith [(abs_lt.1 hre).1, n.cast_nonneg (α := ℝ)]
      · have hpa : p ≠ a := fun e => by
          rw [e, show twistCoord n i (a : ℂ) = -1 from twistCoord_left n i] at h
          norm_num at h
        rw [if_neg hpa, lowerLog_neg_of_re_neg]
        · simp
        · rw [h, one_re] at hscale
          nlinarith [(abs_lt.1 hre).2, n.cast_nonneg (α := ℝ)]
    · have hpa : p ≠ a := fun e => by
        rw [e, show twistCoord n i (a : ℂ) = -1 from twistCoord_left n i] at h3
        norm_num at h3
      rw [if_neg hpa, add_zero]
      refine logChange_twistPath_puncture i z p fun s hh => ?_
      rw [turn_of_two_le_norm s ((le_trans (by norm_num) h3).trans (abs_re_le_norm _)),
        sub_re, sub_eq_zero] at hh
      have h1 : |(turn s (twistCoord n i z)).re| < 1 :=
        (abs_re_le_norm _).trans_lt (by rwa [norm_turn])
      rw [hh.1] at h1
      linarith
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' _ a, if_pos ha,
    Finset.sum_sub_distrib,
    sum_image_marked (halfTwist n i) fun w => lowerLog (((halfTwist n i).1 z : ℂ) - w)]
  rfl

/-- The change of the logarithm of a difference does not depend on its sign. -/
theorem logChange_twistPath_comm (z w : closedBall (0 : ℂ) 1) (h : z ≠ w) :
    logChange (fun s => twistPath n i s z - twistPath n i s w) =
      logChange (fun s => twistPath n i s w - twistPath n i s z) := by
  have hc : Continuous fun s => twistPath n i s w - twistPath n i s z :=
    ((continuous_twistPath i).comp (continuous_id.prodMk continuous_const)).sub
      ((continuous_twistPath i).comp (continuous_id.prodMk continuous_const))
  rw [← logChange_const_mul (c := -1) (by norm_num) hc fun s =>
    sub_ne_zero.2 fun e => h (twistPath_injective i s e.symm)]
  simp

/-- **A point near the two punctures and a point beside them.**  Their difference keeps the side,
and `lowerLog` of it is carried along. -/
theorem logChange_twistPath_far (z w : closedBall (0 : ℂ) 1)
    (hz : |(twistCoord n i z).re| < 5 / 2) (hw : 5 / 2 < |(twistCoord n i w).re|) :
    logChange (fun s => twistPath n i s z - twistPath n i s w) =
        lowerLog (((halfTwist n i).1 z : ℂ) - (halfTwist n i).1 w) - lowerLog ((z : ℂ) - w) ∧
      logChange (fun s => twistPath n i s w - twistPath n i s z) =
        lowerLog (((halfTwist n i).1 w : ℂ) - (halfTwist n i).1 z) - lowerLog ((w : ℂ) - z) := by
  have hw' : 2 ≤ ‖twistCoord n i w‖ :=
    (by linarith : (2 : ℝ) ≤ |(twistCoord n i w).re|).trans (abs_re_le_norm _)
  have hre : ∀ s, (turn s (twistCoord n i z)).re ≠ (turn s (twistCoord n i w)).re := by
    intro s e
    rw [turn_of_two_le_norm s hw'] at e
    rw [← e] at hw
    rcases le_or_gt 2 ‖twistCoord n i z‖ with h | h
    · rw [turn_of_two_le_norm s h] at hw
      linarith
    · have h1 := (abs_re_le_norm (turn s (twistCoord n i z))).trans_lt
        ((norm_turn s _).trans_lt h)
      linarith
  have hc : ∀ a b : closedBall (0 : ℂ) 1,
      Continuous fun s => twistPath n i s a - twistPath n i s b := fun a b =>
    ((continuous_twistPath i).comp (continuous_id.prodMk continuous_const)).sub
      ((continuous_twistPath i).comp (continuous_id.prodMk continuous_const))
  constructor
  all_goals
    rw [logChange_eq_lowerLog (hc _ _) fun s => not_upward_of_twistCoord i (fun hh => ?_)]
    · simp only [twistPath_one, twistPath_zero]
    rw [twistCoord_twistPath, twistCoord_twistPath, sub_re, sub_eq_zero] at hh
  · exact hre s hh.1
  · exact hre s hh.1.symm

/-- **Two points with a centred difference throughout** carry the centred logarithm along. -/
theorem logChange_twistPath_pair (z w : closedBall (0 : ℂ) 1)
    (h : ∀ s, IsCentred (turn s (twistCoord n i z)) (turn s (twistCoord n i w))) :
    logChange (fun s => twistPath n i s w - twistPath n i s z) =
      pairLog n i ((halfTwist n i).1 z) ((halfTwist n i).1 w) - pairLog n i z w := by
  have hexp : ∀ s, exp (pairLog n i (twistPath n i s z) (twistPath n i s w)) =
      twistPath n i s w - twistPath n i s z := fun s => by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [pairLog, twistCoord_twistPath, twistCoord_twistPath, exp_sub, exp_centredLog (h s),
      ← ofReal_exp, Real.exp_log hpos, ← twistCoord_twistPath, ← twistCoord_twistPath,
      twistCoord_sub, mul_div_assoc, div_self (by exact_mod_cast hpos.ne'), mul_one]
  have hcont : Continuous fun s => pairLog n i (twistPath n i s z) (twistPath n i s w) := by
    refine Continuous.sub ?_ continuous_const
    refine continuous_iff_continuousAt.2 fun s => ?_
    have h1 := continuousAt_centredLog (h s)
    rw [← twistCoord_twistPath, ← twistCoord_twistPath] at h1
    exact ContinuousAt.comp (f := fun s =>
        (twistCoord n i (twistPath n i s z), twistCoord n i (twistPath n i s w)))
      (g := fun q : ℂ × ℂ => centredLog q.1 q.2) h1
      (((continuous_twistCoord n i).comp ((continuous_twistPath i).comp
        (continuous_id.prodMk continuous_const))).prodMk ((continuous_twistCoord n i).comp
        ((continuous_twistPath i).comp (continuous_id.prodMk continuous_const)))).continuousAt
  rw [logChange_eq hcont hexp]
  simp only [twistPath_one, twistPath_zero]

/-- **Two points in neighbouring windows.**  The point `z` is on the left of `w`; on the left of
the twist the branch centred at `z` is used, on the right the one centred at `w`. -/
theorem logChange_twistPath_pair_window (z w : closedBall (0 : ℂ) 1)
    (hz : (twistCoord n i z).im < 0) (hz' : (Ray.halfTurn (twistCoord n i z)).im < 0)
    (hw : (twistCoord n i w).im < 0) (hw' : (Ray.halfTurn (twistCoord n i w)).im < 0)
    (hl : ‖twistCoord n i z‖ ≤ ‖twistCoord n i w‖ →
      arg (twistCoord n i z) < arg (twistCoord n i w))
    (hr : ‖twistCoord n i w‖ ≤ ‖twistCoord n i z‖ →
      arg (Ray.halfTurn (twistCoord n i z)) < arg (Ray.halfTurn (twistCoord n i w))) :
    logChange (fun s => twistPath n i s w - twistPath n i s z) =
      pairLog n i ((halfTwist n i).1 z) ((halfTwist n i).1 w) -
        (pairLog n i w z + Real.pi * I) := by
  set u := twistCoord n i z with hu
  set v := twistCoord n i w with hv
  have hzero : pairLog n i z w =
      centredLog u v - Real.log ((n : ℝ) + 1) := rfl
  by_cases hcase : ‖u‖ ≤ ‖v‖
  · have hc : ∀ s, IsCentred (turn s u) (turn s v) := fun s => by
      obtain ⟨-, a1⟩ := im_turn_neg hz hz' s
      obtain ⟨b0, b1⟩ := im_turn_neg hw hw' s
      refine ⟨b0, ?_⟩
      rcases lt_or_eq_of_le hcase with h | h
      · exact Or.inl (by rwa [norm_turn, norm_turn])
      · exact Or.inr (by rw [a1, b1, h]; linarith [hl hcase])
    rw [logChange_twistPath_pair i z w hc, hzero, centredLog_swap hz hw (hl hcase)]
    simp only [pairLog, ← hu, ← hv]
    ring
  · have hlt := not_le.1 hcase
    have hc : ∀ s, IsCentred (turn s v) (turn s u) := fun s =>
      ⟨(im_turn_neg hz hz' s).1, Or.inl (by rwa [norm_turn, norm_turn])⟩
    have hne : w ≠ z := fun e => by simp [u, v, e] at hlt
    rw [logChange_twistPath_comm i w z hne, logChange_twistPath_pair i w z hc,
      pairLog, pairLog, pairLog, twistCoord_halfTwist, twistCoord_halfTwist, ← hu, ← hv,
      centredLog_swap (z := Ray.halfTurn u) (r := Ray.halfTurn v) hz' hw' (hr hlt.le)]
    ring

end Config

end Braid

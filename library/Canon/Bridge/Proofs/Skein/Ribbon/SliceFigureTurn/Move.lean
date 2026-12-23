import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Profile

/-!
# Turning a plain arc against its direction

Space is moved in two steps at once: near the plain arc the normals are turned about the arc, then
each level is rotated about the axis between the branches. At the end the plain arc has become the
arc against its direction: a rotated arc with crossing branches, one of them twisted. The move has
compact support and is followed with its derivative along the plain arc.

## Main definitions

* `RibbonSkein.OtherBridge.normalTurn`, `turnMove`, `turnDiff`, `turnCurve`.

## Main results

* `RibbonSkein.OtherBridge.hasFDerivAt_turnMove`, `injective_turnDiff`.
* `RibbonSkein.OtherBridge.turnDiff_one_normal`: the normal at the end of the move.
-/

noncomputable section

open Set Function Complex Filter RibbonGraphB
open scoped ContDiff Topology ComplexConjugate

namespace RibbonSkein.OtherBridge

/-- The velocity of the plain arc along the row. -/
def arcAlong (σ : ℝ) : ℝ := deriv (smoothStep (1 / 3) (2 / 3)) σ / 2

/-- The velocity of the plain arc upwards. -/
def arcUp (σ : ℝ) : ℝ := -deriv arcHeight σ

/-- The squared speed of the plain arc. -/
def arcSpeedSq (σ : ℝ) : ℝ := arcAlong σ ^ 2 + arcUp σ ^ 2

/-- The change of a vector given by its change `m` across the plain arc. -/
def acrossShift (σ : ℝ) (m : ℂ) : ℂ × ℝ :=
  (((-(arcUp σ * m.im) : ℝ) : ℂ) + ((m.re : ℝ) : ℂ) * I, arcAlong σ * m.im)

/-- The coordinate of a vector across the plain arc in the plane of the drawing. -/
def acrossCoord (σ : ℝ) : ℂ × ℝ →L[ℝ] ℝ :=
  (-(arcUp σ) / arcSpeedSq σ) • (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
    (arcAlong σ / arcSpeedSq σ) • ContinuousLinearMap.snd ℝ ℂ ℝ

/-- The change of the vectors when the normals of the plain arc are multiplied by `w`. -/
def turnShift (p : ℝ × ℂ) : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (acrossShift p.1 (p.2 - 1)) +
    (acrossCoord p.1).smulRight (acrossShift p.1 ((p.2 - 1) * I))

/-- The map fixing the velocity of the plain arc and multiplying the normals by `w`. -/
def normalTurn (σ : ℝ) (w : ℂ) : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  ContinuousLinearMap.id ℝ (ℂ × ℝ) + turnShift (σ, w)

theorem arcSpeedSq_pos (σ : ℝ) : 0 < arcSpeedSq σ := by
  rw [arcSpeedSq]
  rcases deriv_plainArc_ne_zero σ with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero h two_ne_zero)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.2 h))

theorem deriv_plainArc (σ : ℝ) : deriv plainArc σ = ((arcAlong σ : ℂ), arcUp σ) :=
  (hasDerivAt_plainArc σ).deriv

theorem contDiff_turnShift : ContDiff ℝ ∞ turnShift := by
  have ha : ContDiff ℝ ∞ arcAlong :=
    ((contDiff_infty_iff_deriv.1 (contDiff_smoothStep _ _)).2).div_const 2
  have hb : ContDiff ℝ ∞ arcUp := ((contDiff_infty_iff_deriv.1 contDiff_arcHeight).2).neg
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℂ => arcAlong p.1 := ha.comp contDiff_fst
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℂ => arcUp p.1 := hb.comp contDiff_fst
  have hQ : ContDiff ℝ ∞ fun p : ℝ × ℂ => arcSpeedSq p.1 := (hA.pow 2).add (hB.pow 2)
  have hout : ∀ f : ℝ × ℂ → ℂ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => acrossShift p.1 (f p) := fun f hf =>
    ((ofRealCLM.contDiff.comp (hB.mul (imCLM.contDiff.comp hf)).neg).add
      ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp hf)).mul contDiff_const)).prodMk
        (hA.mul (imCLM.contDiff.comp hf))
  exact (contDiff_const.smulRight (hout _ (contDiff_snd.sub contDiff_const))).add
    (((((hB.neg).div hQ fun p => (arcSpeedSq_pos p.1).ne').smul contDiff_const).add
      ((hA.div hQ fun p => (arcSpeedSq_pos p.1).ne').smul contDiff_const)).smulRight
        (hout _ ((contDiff_snd.sub contDiff_const).mul contDiff_const)))

theorem turnShift_one (σ : ℝ) : turnShift (σ, 1) = 0 := by
  have h : acrossShift σ 0 = 0 := by simp [acrossShift]
  ext ξ <;> simp [turnShift, h]

theorem turnShift_deriv_plainArc (σ : ℝ) (w : ℂ) : turnShift (σ, w) (deriv plainArc σ) = 0 := by
  rw [deriv_plainArc]
  simp [turnShift, acrossCoord]
  have : -arcUp σ / arcSpeedSq σ * arcAlong σ + arcAlong σ / arcSpeedSq σ * arcUp σ = 0 := by
    ring
  simp [this]

theorem injective_normalTurn (σ : ℝ) {w : ℂ} (hw : w ≠ 0) : Injective (normalTurn σ w) := by
  intro ξ ξ' h
  rw [← sub_eq_zero, ← map_sub] at h
  rw [← sub_eq_zero]
  set η := ξ - ξ'
  set a := arcAlong σ
  set b := arcUp σ
  set e := η.1.im
  set n := -b / arcSpeedSq σ * η.1.re + a / arcSpeedSq σ * η.2
  set m := (w - 1) * ((e : ℂ) + (n : ℂ) * I)
  have h1 : η.1.re + -(b * m.im) = 0 := by
    have := congrArg (fun z : ℂ × ℝ => z.1.re) h
    simp [normalTurn, turnShift, acrossShift, acrossCoord] at this
    simp [m, e, n, a, b]
    linarith
  have h2 : η.1.im + m.re = 0 := by
    have := congrArg (fun z : ℂ × ℝ => z.1.im) h
    simp [normalTurn, turnShift, acrossShift, acrossCoord] at this
    simp [m, e, n, a, b]
    linarith
  have h3 : η.2 + a * m.im = 0 := by
    have := congrArg (fun z : ℂ × ℝ => z.2) h
    simp [normalTurn, turnShift, acrossShift, acrossCoord] at this
    simp [m, e, n, a, b]
    linarith
  have hn : n + m.im = 0 := by
    have hQ : arcSpeedSq σ = a ^ 2 + b ^ 2 := rfl
    have hne := (arcSpeedSq_pos σ).ne'
    have e1 : η.1.re = b * m.im := by linarith
    have e3 : η.2 = -(a * m.im) := by linarith
    show -b / arcSpeedSq σ * η.1.re + a / arcSpeedSq σ * η.2 + m.im = 0
    rw [e1, e3]
    field_simp
    rw [hQ]
    ring
  have hz : w * ((e : ℂ) + (n : ℂ) * I) = 0 := by
    have : m + ((e : ℂ) + (n : ℂ) * I) = 0 := by
      apply Complex.ext
      · simp only [add_re, zero_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
        linarith [show e = η.1.im from rfl]
      · simp only [add_im, zero_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
        linarith
    linear_combination this
  rcases mul_eq_zero.1 hz with h' | h'
  · exact absurd h' hw
  have hm : m = 0 := by simp [m, h']
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simpa [hm] using h1
  · simpa [hm] using h2
  · simpa [hm] using h3

/-- Turning the normals. -/
def normalMove (s : ℝ) (ξ : ℂ × ℝ) : ℂ × ℝ :=
  ξ + turnShift (arcParam ξ, exp ((s : ℂ) * turnLog (arcParam ξ))) (ξ - plainArc (arcParam ξ))

/-- Rotating the levels. -/
def levelTurn (s : ℝ) (ξ : ℂ × ℝ) : ℂ × ℝ := (exp ((s : ℂ) * crossLog ξ.2) * ξ.1, ξ.2)

/-- The cutoff of the move. -/
def turnCutoff (ξ : ℂ × ℝ) : ℝ :=
  smoothStep (-2) (-1) ξ.2 * (1 - smoothStep 1 (3 / 2) ξ.2) *
    (1 - smoothStep (1 / 9) (4 / 25) (normSq ξ.1))

/-- **The move.** -/
def turnMove (s : ℝ) (ξ : ℂ × ℝ) : ℂ × ℝ :=
  ξ + turnCutoff ξ • (levelTurn s (normalMove s ξ) - ξ)

/-- The derivative of the move along the plain arc. -/
def turnDiff (s σ : ℝ) : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  (fderiv ℝ (levelTurn s) (plainArc σ)).comp (normalTurn σ (exp ((s : ℂ) * turnLog σ)))

/-- The arc against its direction. -/
def turnCurve (σ : ℝ) : ℂ × ℝ :=
  (crossPoint (plainArc σ).2 * (plainArc σ).1, (plainArc σ).2)

theorem contDiff_ofReal_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun p : ℝ × F => exp ((p.1 : ℂ) * f p.2) :=
  (contDiff_exp (𝕜 := ℝ) (n := ∞)).comp
    ((ofRealCLM.contDiff.comp contDiff_fst).mul (hf.comp contDiff_snd))

theorem contDiff_normalMove : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => normalMove p.1 p.2 := by
  have hτ : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => arcParam p.2 := contDiff_arcParam.comp contDiff_snd
  exact contDiff_snd.add ((contDiff_turnShift.comp (hτ.prodMk
    (contDiff_ofReal_mul (contDiff_turnLog.comp contDiff_arcParam)))).clm_apply
      (contDiff_snd.sub (contDiff_plainArc.comp hτ)))

theorem contDiff_levelTurn : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => levelTurn p.1 p.2 :=
  ((contDiff_ofReal_mul (contDiff_crossLog.comp contDiff_snd)).mul
    (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)

theorem contDiff_turnCutoff : ContDiff ℝ ∞ turnCutoff :=
  (((contDiff_smoothStep _ _).comp contDiff_snd).mul
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_snd))).mul
      (contDiff_const.sub ((contDiff_smoothStep _ _).comp
        ((reCLM.contDiff.comp contDiff_fst).mul (reCLM.contDiff.comp contDiff_fst) |>.add
          ((imCLM.contDiff.comp contDiff_fst).mul (imCLM.contDiff.comp contDiff_fst)))))

theorem contDiff_turnMove : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => turnMove p.1 p.2 :=
  contDiff_snd.add ((contDiff_turnCutoff.comp contDiff_snd).smul
    ((contDiff_levelTurn.comp (contDiff_fst.prodMk contDiff_normalMove)).sub contDiff_snd))

theorem turnMove_zero (ξ : ℂ × ℝ) : turnMove 0 ξ = ξ := by
  simp [turnMove, normalMove, levelTurn, turnShift_one]

theorem turnMove_of_notMem (s : ℝ) {ξ : ℂ × ℝ}
    (h : ξ.2 ∉ Icc (-2) (3 / 2) ∨ 4 / 25 ≤ normSq ξ.1) : turnMove s ξ = ξ := by
  have h0 : turnCutoff ξ = 0 := by
    rw [turnCutoff]
    rcases h with h | h
    · rcases not_and_or.1 h with h | h
      · rw [smoothStep_of_le (by norm_num) (not_le.1 h).le]; ring
      · rw [smoothStep_of_ge (a := 1) (by norm_num) (not_le.1 h).le]; ring
    · rw [smoothStep_of_ge (a := 1 / 9) (by norm_num) h]; ring
  simp [turnMove, h0]

theorem normalMove_plainArc (s σ : ℝ) : normalMove s (plainArc σ) = plainArc σ := by
  simp [normalMove]

theorem neg_half_le_plainArc_snd (σ : ℝ) : -(1 / 2) ≤ (plainArc σ).2 :=
  neg_le_neg (arcHeight_le_half σ)

theorem normSq_plainArc_le (σ : ℝ) : normSq (plainArc σ).1 ≤ 1 / 16 := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) σ
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) σ
  show normSq ((-(1 / 4) + smoothStep (1 / 3) (2 / 3) σ / 2 : ℝ) : ℂ) ≤ _
  rw [normSq_ofReal]
  nlinarith

/-- High on the branches nothing turns. -/
theorem turnLog_eq_zero_of_high {σ : ℝ} (h : 7 / 9 < (plainArc σ).2) :
    σ < -(4 / 9) ∨ 1 + 7 / 9 < σ := by
  rcases le_or_gt σ (1 / 3) with h1 | h1
  · rw [plainArc_of_le h1] at h
    left; linarith
  rcases le_or_gt (2 / 3) σ with h2 | h2
  · rw [plainArc_of_ge h2] at h
    right; linarith
  · have := arcHeight_nonneg (s := σ) ⟨by linarith, by linarith⟩
    have h' : 7 / 9 < -arcHeight σ := h
    linarith

theorem turnMove_eventuallyEq (s σ : ℝ) :
    turnMove s =ᶠ[𝓝 (plainArc σ)] fun ξ => levelTurn s (normalMove s ξ) := by
  by_cases hd : (plainArc σ).2 < 1
  · have h1 : ∀ᶠ ξ in 𝓝 (plainArc σ), ξ.2 ∈ Ioo (-1 : ℝ) 1 :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds
        (by linarith [neg_half_le_plainArc_snd σ]) hd)
    have h2 : ∀ᶠ ξ in 𝓝 (plainArc σ), normSq ξ.1 < 1 / 9 :=
      (Complex.continuous_normSq.comp continuous_fst).continuousAt.eventually
        (Iio_mem_nhds (show normSq (plainArc σ).1 < 1 / 9 by linarith [normSq_plainArc_le σ]))
    filter_upwards [h1, h2] with ξ hξ hξ'
    have h3 : smoothStep (1 / 9) (4 / 25) (normSq ξ.1) = 0 :=
      smoothStep_of_le (by norm_num) hξ'.le
    simp only [turnMove, turnCutoff, h3,
      smoothStep_of_ge (show (-2 : ℝ) < -1 by norm_num) hξ.1.le,
      smoothStep_of_le (show (1 : ℝ) < 3 / 2 by norm_num) hξ.2.le]
    simp
  · have hd' : 7 / 9 < (plainArc σ).2 := by linarith [not_lt.1 hd]
    have h1 : ∀ᶠ ξ in 𝓝 (plainArc σ), 4 / 9 < ξ.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    have h2 : ∀ᶠ ξ in 𝓝 (plainArc σ), turnLog (arcParam ξ) = 0 := by
      have ht : ∀ᶠ t in 𝓝 σ, turnLog t = 0 := by
        rcases turnLog_eq_zero_of_high hd' with h | h
        · filter_upwards [Iio_mem_nhds h] with t ht
          exact turnLog_eq_zero (Or.inl (le_of_lt ht))
        · filter_upwards [Ioi_mem_nhds h] with t ht
          exact turnLog_eq_zero (Or.inr (le_of_lt ht))
      exact contDiff_arcParam.continuous.continuousAt.eventually (by rwa [arcParam_plainArc])
    filter_upwards [h1, h2] with ξ hξ hξ'
    have e : levelTurn s (normalMove s ξ) = ξ := by
      simp [normalMove, levelTurn, hξ', turnShift_one, crossLog_of_ge hξ.le]
    simp [turnMove, e]

theorem turnMove_plainArc (s σ : ℝ) : turnMove s (plainArc σ) = levelTurn s (plainArc σ) := by
  rw [(turnMove_eventuallyEq s σ).eq_of_nhds, normalMove_plainArc]

theorem turnMove_one_plainArc (σ : ℝ) : turnMove 1 (plainArc σ) = turnCurve σ := by
  simp [turnMove_plainArc, levelTurn, turnCurve, exp_crossLog]

/-- **The derivative of the move along the plain arc.** -/
theorem hasFDerivAt_turnMove (s σ : ℝ) : HasFDerivAt (turnMove s) (turnDiff s σ) (plainArc σ) := by
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (turnMove_eventuallyEq s σ)
  have hR : HasFDerivAt (levelTurn s) (fderiv ℝ (levelTurn s) (plainArc σ)) (plainArc σ) :=
    ((contDiff_levelTurn.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) _).hasFDerivAt
  have hτ := (contDiff_arcParam.differentiable (by simp) (plainArc σ)).hasFDerivAt
  set δ : ℂ × ℝ → (ℂ × ℝ →L[ℝ] ℂ × ℝ) := fun ξ =>
    turnShift (arcParam ξ, exp ((s : ℂ) * turnLog (arcParam ξ)))
  have hδ : ContDiff ℝ ∞ δ := contDiff_turnShift.comp (contDiff_arcParam.prodMk
    ((contDiff_ofReal_mul (contDiff_turnLog.comp contDiff_arcParam)).comp
      (contDiff_const.prodMk contDiff_id)))
  have hc : HasFDerivAt (fun ξ => ξ - plainArc (arcParam ξ))
      (ContinuousLinearMap.id ℝ (ℂ × ℝ) -
        (fderiv ℝ arcParam (plainArc σ)).smulRight (deriv plainArc σ)) (plainArc σ) := by
    refine (hasFDerivAt_id _).sub ?_
    have hb : HasFDerivAt plainArc (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv plainArc σ)) (arcParam (plainArc σ)) := by
      rw [arcParam_plainArc]
      exact (hasDerivAt_plainArc σ).differentiableAt.hasDerivAt.hasFDerivAt
    exact (hb.comp _ hτ).congr_fderiv (by ext v <;> simp)
  have hG := (hasFDerivAt_id (plainArc σ)).add
    ((hδ.differentiable (by simp) (plainArc σ)).hasFDerivAt.clm_apply hc)
  have hG' : HasFDerivAt (normalMove s) (normalTurn σ (exp ((s : ℂ) * turnLog σ))) (plainArc σ) :=
    hG.congr_fderiv (ContinuousLinearMap.ext fun v => by
      simp [δ, normalTurn, turnShift_deriv_plainArc])
  rw [← normalMove_plainArc s σ] at hR
  exact (hR.comp (plainArc σ) hG').congr_fderiv (by simp [turnDiff, normalMove_plainArc])

theorem fderiv_levelTurn (s : ℝ) (ξ : ℂ × ℝ) : ∃ a : ℂ, ∀ v : ℂ × ℝ,
    fderiv ℝ (levelTurn s) ξ v = (exp ((s : ℂ) * crossLog ξ.2) * v.1 + v.2 • a, v.2) := by
  have hd : HasDerivAt (fun d => exp ((s : ℂ) * crossLog d))
      (deriv (fun d => exp ((s : ℂ) * crossLog d)) ξ.2) ξ.2 :=
    (((contDiff_ofReal_mul contDiff_crossLog).comp
        (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) ξ.2).hasDerivAt
  have h := ((hd.hasFDerivAt.comp ξ hasFDerivAt_snd).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := ξ))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := ξ))
  refine ⟨deriv (fun d => exp ((s : ℂ) * crossLog d)) ξ.2 * ξ.1, fun v => ?_⟩
  have h' : HasFDerivAt (levelTurn s) _ ξ := h
  rw [h'.fderiv]
  refine Prod.ext ?_ rfl
  simp
  ring

theorem injective_turnDiff (s σ : ℝ) : Injective (turnDiff s σ) := by
  obtain ⟨a, ha⟩ := fderiv_levelTurn s (plainArc σ)
  intro v v' h
  apply injective_normalTurn σ (exp_ne_zero ((s : ℂ) * turnLog σ))
  generalize e : normalTurn σ (exp ((s : ℂ) * turnLog σ)) v = u,
    e' : normalTurn σ (exp ((s : ℂ) * turnLog σ)) v' = u'
  simp only [turnDiff, ContinuousLinearMap.comp_apply, e, e'] at h
  rw [ha, ha] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only at h1 h2
  refine Prod.ext ?_ h2
  rw [h2, add_left_inj] at h1
  exact mul_left_cancel₀ (exp_ne_zero _) h1

theorem hasDerivAt_turnCurve (σ : ℝ) :
    HasDerivAt turnCurve (turnDiff 1 σ (deriv plainArc σ)) σ := by
  have h := (hasFDerivAt_turnMove 1 σ).comp_hasDerivAt σ
    (hasDerivAt_plainArc σ).differentiableAt.hasDerivAt
  rwa [show turnMove 1 ∘ plainArc = turnCurve from funext turnMove_one_plainArc] at h

/-- **The normal at the end of the move.** -/
theorem turnDiff_one_normal (σ : ℝ) :
    turnDiff 1 σ (I, 0) = ((normSq (crossPoint (plainArc σ).2) : ℂ) * (I * twistPoint (σ - 1)),
      (0 : ℝ)) := by
  obtain ⟨a, ha⟩ := fderiv_levelTurn 1 (plainArc σ)
  have hn : normalTurn σ (exp (turnLog σ)) (I, 0) =
      (((-(arcUp σ * (exp (turnLog σ)).im) : ℝ) : ℂ) + ((exp (turnLog σ)).re : ℂ) * I,
        arcAlong σ * (exp (turnLog σ)).im) := by
    simp [normalTurn, turnShift, acrossCoord, acrossShift]
    apply Complex.ext <;> simp
  rw [turnDiff, ContinuousLinearMap.comp_apply, Complex.ofReal_one, one_mul, hn, ha,
    Complex.ofReal_one, one_mul, exp_crossLog]
  simp only
  rcases le_or_gt σ 0 with h | h
  · have ea : arcAlong σ = 0 := by
      rw [arcAlong, deriv_smoothStep_of_lt (by norm_num) (by linarith), zero_div]
    have eb : arcUp σ = -1 := by rw [arcUp, deriv_arcHeight_of_lt (by linarith)]
    have eq : twistPoint (σ - 1) = 1 := by
      rw [← exp_twistLog, twistLog_of_le (by linarith), exp_zero]
    have ed : (plainArc σ).2 = -σ := by rw [plainArc_of_le (by linarith)]
    rw [ea, eb, eq, ed, turnLog_of_le (by linarith), exp_crossLog, zero_mul, zero_smul, add_zero]
    refine Prod.ext ?_ rfl
    apply Complex.ext <;> simp [normSq_apply]
    ring
  rcases le_or_gt σ 1 with h' | h'
  · have hd : (plainArc σ).2 ≤ 0 := neg_nonpos.2 (arcHeight_nonneg ⟨h.le, h'⟩)
    have eq : twistPoint (σ - 1) = 1 := by
      rw [← exp_twistLog, twistLog_of_le (by linarith), exp_zero]
    rw [turnLog_of_le h', crossLog_of_le (d := -σ) (by linarith), exp_pi_mul_I,
      crossPoint_of_le (d := (plainArc σ).2) (by linarith), eq]
    simp
  · have ea : arcAlong σ = 0 := by
      rw [arcAlong, deriv_smoothStep_of_gt (by norm_num) (by linarith), zero_div]
    have eb : arcUp σ = 1 := by rw [arcUp, deriv_arcHeight_of_gt (by linarith), neg_neg]
    have ed : (plainArc σ).2 = σ - 1 := by rw [plainArc_of_ge (by linarith)]
    rw [ea, eb, ed, exp_turnLog_of_ge h'.le, zero_mul, zero_smul, add_zero]
    refine Prod.ext ?_ rfl
    apply Complex.ext <;> simp [normSq_apply] <;> ring

end RibbonSkein.OtherBridge

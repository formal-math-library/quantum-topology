/-
The legs of a turned crossing off the small ball of the turning.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingTwist

/-!
# The turned legs off the small ball

The turning of a crossing shrinks the coupon with the size of its ball.  A point of a turned leg is
either as small as that ball or on the straight direction of the leg, moving out, with the framing
of the straight leg up to the direction and a positive factor; and the straight legs are framed
towards the viewer of the pole.

## Main results

* `FurtherProofs.Orbifold.exists_twistRadius`: the two kinds of points of a turned leg.
* `FurtherProofs.Orbifold.ray_toViewer`: the straight directions and framings at the pole.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT.DualModel FieldTheoryResults.Orbifold
open TangleB (spaceEquiv)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The straight legs at a pole are seen, and framed to its viewer.** -/
theorem ray_toViewer (above i : Bool) {K : ℝ} (j : Fin 4) :
    poleScreen above i K (rayDir j) ≠ 0 ∧ ∀ c : ℝ,
      poleScreen above i K (faceFraming j) = c • poleScreen above i K (rayDir j) →
        0 < ((faceFraming j).1 - (faceFraming j).2.1) -
          c * ((rayDir j).1 - (rayDir j).2.1) := by
  refine ⟨fun h => ?_, fun c hc => ?_⟩
  · simp only [poleScreen, Prod.mk_eq_zero] at h
    obtain ⟨h₁, h₂⟩ := h
    cases above <;> cases i <;> fin_cases j <;>
      simp [rayDir, isUpper, side, outward] at h₁ h₂ <;> linarith
  · simp only [poleScreen, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at hc
    obtain ⟨h₁, h₂⟩ := hc
    cases above <;> cases i <;> fin_cases j <;>
      simp [rayDir, faceFraming, vertex, firstVertex, lastVertex, isUpper, side, outward]
        at h₁ h₂ ⊢ <;>
      nlinarith

/-- The chart of a pole shrinks by a bounded factor. -/
theorem exists_bound_poleChart (K : ℝ) : ∃ C > 0, ∀ (above i : Bool) (q : ℝ × ℝ × ℝ),
    ‖(poleChart above i K).symm q‖ ≤ C * ‖q‖ ∧ ‖poleChart above i K q‖ ≤ C * ‖q‖ := by
  set f : Bool × Bool → ℝ := fun z =>
    ‖((poleChart z.1 z.2 K).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)‖ +
      ‖(poleChart z.1 z.2 K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)‖
  refine ⟨(Finset.univ.sum f) + 1, by positivity, fun above i q => ?_⟩
  have hle : f (above, i) ≤ Finset.univ.sum f + 1 :=
    (Finset.single_le_sum (fun z _ => by positivity) (Finset.mem_univ (above, i))).trans
      (by linarith)
  constructor
  · refine ((((poleChart above i K).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ hle) (norm_nonneg _))
    exact le_add_of_nonneg_right (norm_nonneg _)
  · refine ((poleChart above i K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ hle) (norm_nonneg _))
    exact le_add_of_nonneg_left (norm_nonneg _)

variable {above i : Bool} {K r lam : ℝ} {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The turning is the identity at the ends of the legs. -/
theorem twist_leg_one (h : IsCrossingTwist above i K r lam R) (j : Fin 4) :
    R (leg j 1) = (1 / 3 : ℝ) • rayDir j := by
  obtain ⟨C, -, hC, hid⟩ := h.support
  have he : leg j 1 = (1 / 3 : ℝ) • rayDir j := by
    have hd : legDistance 1 = 1 / 3 := by simp only [legDistance]; norm_num
    rw [leg_eq_ray j zero_le_one (by rw [hd]; norm_num), hd]
    rfl
  rw [he] at *
  refine hid _ fun hm => ?_
  have hb := hC hm j
  fin_cases j <;> simp [bary, rayDir, isUpper, side] at hb <;> norm_num at hb

/-- A leg that does not turn. -/
theorem exists_straight : ∀ above i : Bool, ∃ j : Fin 4, isBent above i j = false := by decide

/-- The height at the pole of the first point of a leg. -/
theorem screen_leg_zero (h : IsCrossingTwist above i K r lam R) (j : Fin 4) :
    outward (twistCorner i j).1 * (poleScreen above i K (R (leg j 0))).2 = lam / 20 := by
  rw [show poleScreen above i K (R (leg j 0)) = (poleChart above i K (R (leg j 0))).2 from rfl,
    h.coupon _ (norm_leg_lt j le_rfl (by simp [legDistance]; norm_num)).le, Prod.smul_snd,
    couponChart_apply, Prod.smul_mk, outward_corner_fst]
  simp only [(leg_screen j 0).2, legDistance, mul_zero, add_zero, smul_eq_mul]
  cases i <;> cases isUpper j <;> simp [outward] <;> ring

/-- The size of the turned coupon is positive. -/
theorem lam_pos (h : IsCrossingTwist above i K r lam R) : 0 < lam := by
  obtain ⟨j, hj⟩ := exists_straight above i
  linarith [(h.straight j hj 0 (left_mem_Icc.2 zero_le_one)).1, screen_leg_zero h j]

/-- The size of the turned coupon is bounded by the ball. -/
theorem lam_le (h : IsCrossingTwist above i K r lam R) (hK : 1 ≤ K) {C : ℝ}
    (hC : ∀ q, ‖poleChart above i K q‖ ≤ C * ‖q‖) (hC0 : 0 ≤ C) : lam ≤ 3 * C * r := by
  set v : ℝ × ℝ × ℝ := (1 / 5, 1 / 5, 0) with hv
  have h2 : ‖spaceEquiv v‖ ^ 2 = 2 / 25 := by
    rw [norm_spaceEquiv_sq, hv]
    norm_num
  have hn : ‖spaceEquiv v‖ ≤ 17 / 40 := by nlinarith [norm_nonneg (spaceEquiv v)]
  have hR := h.coupon v hn
  have hlt : ‖R v‖ < r := by
    by_contra hle
    obtain ⟨c, hc, e⟩ := h.radial v (not_lt.1 hle)
    rw [e, map_smul, poleChart_apply, couponChart_apply] at hR
    simp only [hv, poleScreen, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hR
    obtain ⟨-, -, h₃⟩ := hR
    cases above <;> cases i <;> simp [outward] at h₃ <;> rcases h₃ with h₃ | h₃ <;> linarith
  have hP := hC (R v)
  rw [hR, norm_smul, Real.norm_of_nonneg (lam_pos h).le] at hP
  have h₂ : (2 / 5 : ℝ) ≤ ‖couponChart i v‖ := by
    refine le_trans ?_ ((norm_fst_le _).trans (norm_snd_le _))
    rw [couponChart_apply, hv, Real.norm_eq_abs]
    cases i <;> norm_num [outward]
  have h₃ : lam * (2 / 5) ≤ C * r :=
    (mul_le_mul_of_nonneg_left h₂ (lam_pos h).le).trans
      (hP.trans (mul_le_mul_of_nonneg_left hlt.le hC0))
  nlinarith [lam_pos h]

/-- On the ball where the map is linear the points are small. -/
theorem norm_le_of_coupon (h : IsCrossingTwist above i K r lam R) (hK : 1 ≤ K) {C : ℝ}
    (hC : ∀ q, ‖(poleChart above i K).symm q‖ ≤ C * ‖q‖ ∧ ‖poleChart above i K q‖ ≤ C * ‖q‖)
    (hC0 : 0 ≤ C) {y : ℝ × ℝ × ℝ} (hy : ‖spaceEquiv y‖ ≤ 17 / 40) :
    ‖R y‖ ≤ 6 * C ^ 2 * r := by
  have hb : ‖couponChart i y‖ ≤ 2 := by
    have h2 : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ 1 / 4 := by
      nlinarith [norm_spaceEquiv_sq y, norm_nonneg (spaceEquiv y)]
    have e : ∀ a : ℝ, a ^ 2 ≤ 1 / 4 → |a| ≤ 1 / 2 := fun a ha =>
      abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have e₁ := abs_le.1 (e y.1 (by nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]))
    have e₂ := abs_le.1 (e y.2.1 (by nlinarith [sq_nonneg y.1, sq_nonneg y.2.2]))
    have e₃ := abs_le.1 (e y.2.2 (by nlinarith [sq_nonneg y.2.1, sq_nonneg y.1]))
    simp only [couponChart_apply, norm_prod_le_iff, Real.norm_eq_abs, abs_mul, abs_outward,
      one_mul, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [← (poleChart above i K).symm_apply_apply (R y), h.coupon y hy]
  refine (hC _).1.trans ?_
  rw [norm_smul, Real.norm_of_nonneg (lam_pos h).le]
  have hl := lam_le h hK (fun q => (hC q).2) hC0
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hl hb (norm_nonneg _)
    ((lam_pos h).le.trans hl)) hC0).trans (le_of_eq ?_)
  ring

/-- Past the linear ball, where a point is not small, a leg follows its straight direction. -/
theorem exists_radial (h : IsCrossingTwist above i K r lam R) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : 3 / 10 < legDistance t) (hbig : r < ‖R (leg j t)‖) :
    ∃ d : ℝ, 0 < d ∧ ∃ μ a b : ℝ, 0 < b ∧ R (leg j t) = d • rayDir j ∧
      fderiv ℝ R (leg j t) (deriv (leg j) t) = μ • rayDir j ∧
      fderiv ℝ R (leg j t) (legFraming j t) = a • rayDir j + b • faceFraming j := by
  set e : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with he
  set f : ℝ × ℝ × ℝ → ℝ := fun y => ⟪e (R y), e y⟫ / ⟪e y, e y⟫ with hf
  have hray : leg j t = legDistance t • rayDir j := leg_eq_ray j ht.1 (by linarith)
  have hq0 : rayDir j ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
    fin_cases j <;> simp [rayDir, isUpper] at this
  have hx0 : leg j t ≠ 0 := by
    rw [hray]
    exact smul_ne_zero (by linarith) hq0
  have hne : ∀ y : ℝ × ℝ × ℝ, y ≠ 0 → ⟪e y, e y⟫ ≠ 0 := fun y hy0 => inner_self_ne_zero.2
    fun h0 => hy0 (spaceEquiv.injective (h0.trans (map_zero spaceEquiv).symm))
  have hrad : ∀ y, r ≤ ‖R y‖ → y ≠ 0 → R y = f y • y ∧ 0 < f y := fun y hy hy0 => by
    obtain ⟨c, hc, ec⟩ := h.radial y hy
    have hfy : f y = c := by
      simp only [hf, ec, map_smul, real_inner_smul_left, mul_div_cancel_right₀ _ (hne y hy0)]
    rw [hfy]
    exact ⟨ec, hc⟩
  have hev : R =ᶠ[𝓝 (leg j t)] fun y => f y • y := by
    filter_upwards [(h.contDiff.continuous.norm.tendsto _).eventually (eventually_gt_nhds hbig),
      isOpen_ne.mem_nhds hx0] with y hy hy0 using (hrad y hy.le hy0).1
  have hfd : DifferentiableAt ℝ f (leg j t) := by
    simp only [hf, div_eq_mul_inv]
    exact (DifferentiableAt.inner ℝ (e.differentiableAt.comp _
      ((h.contDiff.differentiable (by simp)) _)) e.differentiableAt).mul
        ((DifferentiableAt.inner ℝ e.differentiableAt e.differentiableAt).inv (hne _ hx0))
  obtain ⟨hRt, hc⟩ := hrad _ hbig.le hx0
  have hD : ∀ v, fderiv ℝ R (leg j t) v =
      fderiv ℝ f (leg j t) v • leg j t + f (leg j t) • v := fun v => by
    have hm := hfd.hasFDerivAt.smul (hasFDerivAt_id (leg j t))
    rw [hev.fderiv_eq, hm.fderiv (f := fun y => f y • y)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq]
    exact add_comm _ _
  have ht₀ : 0 < t := by
    by_contra h'
    simp only [legDistance] at hd
    linarith
  have hder : deriv (leg j) t = (17 / 60 : ℝ) • rayDir j := by
    have hev' : leg j =ᶠ[𝓝 t] fun u => legDistance u • rayDir j := by
      filter_upwards [eventually_gt_nhds ht₀,
        (hasDerivAt_legDistance t).continuousAt.eventually (eventually_gt_nhds
          (show 1 / 4 < legDistance t by linarith))] with u hu hu'
      exact leg_eq_ray j hu.le hu'.le
    rw [hev'.deriv_eq]
    exact ((hasDerivAt_legDistance t).smul_const _).deriv
  have hfr : legFraming j t = faceFraming j := by
    rw [legFraming, blend_eq_one (by rw [abs_height ht.1]; exact hd.le)]
    simp [faceFraming]
  set c := f (leg j t)
  generalize fderiv ℝ f (leg j t) = φ at hD
  refine ⟨c * legDistance t, mul_pos hc (by linarith),
    φ (deriv (leg j) t) * legDistance t + c * (17 / 60), φ (faceFraming j) * legDistance t, c, hc,
    ?_, ?_, ?_⟩
  · rw [hRt, hray, smul_smul]
  · rw [hD, hray, hder]
    module
  · rw [hfr, hD, hray]
    module

/-- Such a point moves out, to no farther than the end of the leg, and is beyond any turn. -/
theorem radial_out (h : IsCrossingTwist above i K r lam R) (hK : 1 ≤ K) (j : Fin 4) {t d μ : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : 0 < d) (hR : R (leg j t) = d • rayDir j)
    (hvel : fderiv ℝ R (leg j t) (deriv (leg j) t) = μ • rayDir j) :
    0 < μ ∧ d ≤ 1 / 3 ∧ (isBent above i j = true → ∀ t₀ ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Ico 0 t₀, 0 < outward (twistCorner i j).1 *
        deriv (fun t => (poleScreen above i K (R (leg j t))).2) s) → t₀ < t) := by
  set σ := outward (twistCorner i j).1
  set S := (poleScreen above i K (rayDir j)).2
  set F := fun t => σ * (poleScreen above i K (R (leg j t))).2 with hF
  have hval : ∀ (a : ℝ) (q : ℝ × ℝ × ℝ),
      (poleScreen above i K (a • q)).2 = a * (poleScreen above i K q).2 := fun a q => by
    simp [poleScreen]
    ring
  have hFd : ∀ s, HasDerivAt F
      (σ * deriv (fun t => (poleScreen above i K (R (leg j t))).2) s) s := fun s =>
    ((((contDiff_snd.comp (contDiff_snd.comp ((poleChart above i K).contDiff.comp
      (h.contDiff.comp (contDiff_leg j))))).differentiable (by simp)) s).hasDerivAt.const_mul σ)
  have hS : deriv (fun t => (poleScreen above i K (R (leg j t))).2) t = μ * S := by
    have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (poleChart above i K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
        (((h.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
          ((contDiff_leg j).differentiable (by simp) t).hasDerivAt)
    rw [hvel, map_smul, smul_eq_mul] at h1
    exact h1.deriv
  have hF1 : F 1 = 1 / 3 * (σ * S) := by
    simp only [hF, twist_leg_one h j, hval, S]
    ring
  have hFt : F t = d * (σ * S) := by
    simp only [hF, hR, hval, S]
    ring
  have hF0 : 0 < F 0 := by
    show 0 < σ * _
    rw [screen_leg_zero h j]
    linarith [lam_pos h]
  have hmonoOn : ∀ {a b : ℝ}, (∀ s ∈ Ioo a b, 0 < σ *
      deriv (fun t => (poleScreen above i K (R (leg j t))).2) s) → MonotoneOn F (Icc a b) :=
    fun {a b} hp => monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hFd s).continuousAt.continuousWithinAt)
      (fun s _ => (hFd s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hFd s).deriv]
        exact (hp s hs).le
  cases hj : isBent above i j
  · obtain ⟨h1, h2⟩ := h.straight j hj t ht
    have hSpos : 0 < σ * S := (pos_iff_pos_of_mul_pos (hFt ▸ h1 : 0 < d * (σ * S))).1 hd
    have hm : 0 < μ * (σ * S) := by
      rw [hS] at h2
      linarith [h2]
    have hle := hmonoOn (fun s hs => (h.straight j hj s ⟨ht.1.trans hs.1.le, hs.2.le⟩).2)
      (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2) ht.2
    rw [hFt, hF1] at hle
    exact ⟨(pos_iff_pos_of_mul_pos hm).2 hSpos, le_of_mul_le_mul_right hle hSpos,
      fun h0 => absurd h0 Bool.false_ne_true⟩
  · obtain ⟨t₁, ht₁, -, -, hup, hdown, -, -, -⟩ := h.bent j hj
    have hSneg : σ * S < 0 := by
      have := (legEnd_bent hK hj).2.2
      simp only [legEnd] at this
      linarith
    have hneg : F t < 0 := hFt ▸ mul_neg_of_pos_of_neg hd hSneg
    have hbefore : ∀ t₀ ∈ Icc (0 : ℝ) 1, (∀ s ∈ Ico 0 t₀, 0 < σ *
        deriv (fun t => (poleScreen above i K (R (leg j t))).2) s) → t₀ < t := fun t₀ _ hp => by
      by_contra hle
      linarith [hmonoOn (a := 0) (b := t) (fun s hs => hp s ⟨hs.1.le, hs.2.trans_le (not_lt.1 hle)⟩)
        (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1]
    have ht₁t : t₁ < t := hbefore t₁ ⟨ht₁.1.le, ht₁.2.le⟩ fun s hs => hup s hs
    have hm : σ * (μ * S) < 0 := hS ▸ hdown t ⟨ht₁t, ht.2⟩
    have hanti : AntitoneOn F (Icc t 1) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hFd s).continuousAt.continuousWithinAt)
      (fun s _ => (hFd s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hFd s).deriv]
        exact (hdown s ⟨ht₁t.trans hs.1, hs.2.le⟩).le
    have hle := hanti (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2) ht.2
    rw [hFt, hF1] at hle
    refine ⟨?_, by nlinarith, fun _ => hbefore⟩
    by_contra hμ
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hμ) hSneg.le]

/-- **A point of a turned leg is small or moves out along the straight direction.** -/
theorem exists_twistRadius {K : ℝ} (hK : 1 ≤ K) :
    ∃ C > 0, ∀ {above i : Bool} {r lam : ℝ} {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
      IsCrossingTwist above i K r lam R → 0 < r →
      (∀ q ∈ unitSquare, ‖R (square q)‖ ≤ C * r) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖R (leg j t)‖ ≤ C * r ∨
        ∃ d ∈ Ioc (0 : ℝ) (1 / 3), ∃ μ : ℝ, 0 < μ ∧ ∃ a b : ℝ, 0 < b ∧
          R (leg j t) = d • rayDir j ∧
          fderiv ℝ R (leg j t) (deriv (leg j) t) = μ • rayDir j ∧
          fderiv ℝ R (leg j t) (legFraming j t) = a • rayDir j + b • faceFraming j ∧
          (isBent above i j = true → ∀ t₀ ∈ Icc (0 : ℝ) 1,
            (∀ s ∈ Ico 0 t₀, 0 < outward (twistCorner i j).1 *
              deriv (fun t => (poleScreen above i K (R (leg j t))).2) s) → t₀ < t) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_poleChart K
  refine ⟨6 * C ^ 2 + 1, by positivity, fun {above i r lam R} h hr => ?_⟩
  have hball : ∀ y, ‖spaceEquiv y‖ ≤ 17 / 40 → ‖R y‖ ≤ (6 * C ^ 2 + 1) * r := fun y hy =>
    (norm_le_of_coupon h hK (hbound above i) hC.le hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  refine ⟨fun q hq => hball _ ?_, fun j t ht => ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hq
    have h2 : (square q).1 ^ 2 + (square q).2.1 ^ 2 + (square q).2.2 ^ 2 ≤ 3 / 25 := by
      simp only [square]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), mul_nonneg h₁ (sub_nonneg.2 h₂),
        mul_nonneg h₃ (sub_nonneg.2 h₄)]
    nlinarith [norm_spaceEquiv_sq (square q), norm_nonneg (spaceEquiv (square q))]
  rcases le_or_gt (legDistance t) (3 / 10) with hd | hd
  · exact .inl (hball _ (norm_leg_lt j ht.1 hd).le)
  rcases le_or_gt ‖R (leg j t)‖ r with hsm | hbig
  · exact .inl (hsm.trans (le_mul_of_one_le_left hr.le (le_add_of_nonneg_left (by positivity))))
  obtain ⟨d, hd0, μ, a, b, hb, hR, hvel, hfr⟩ := exists_radial h j ht hd hbig
  obtain ⟨hμ, hd1, hbefore⟩ := radial_out h hK j ht hd0 hR hvel
  exact .inr ⟨d, ⟨hd0, hd1⟩, μ, hμ, a, b, hb, hR, hvel, hfr, hbefore⟩

end FurtherProofs.Orbifold

end

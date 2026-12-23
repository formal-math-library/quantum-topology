/-
The legs of a crossing along the turning of its screen.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingScreen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LargeShrink

/-!
# The legs along the turning

The turning from the upright coupon to the screen of the pole is spread along the radius between
`17 / 40` and `89 / 200`, where the legs are straight, and is over at half of its profile.  In the
distance `ζ` of a point of a leg from the middle height the screen shows the leg, up to a factor,
at `legAcross` outwards and `legHeight` in the direction of its corner.  For a large rate of
shrinking a straight leg keeps rising, a bent one turns once, and a bent one stays the farther.

## Main definitions

* `FieldTheoryResults.Orbifold.twistProfile`, `twistStage`: the profile and the stage of the turning.
* `FieldTheoryResults.Orbifold.legAcross`, `legHeight`: a leg on the turned screen.

## Main results

* `FieldTheoryResults.Orbifold.eventually_straight`, `eventually_bent`: heights for a large rate.
* `FieldTheoryResults.Orbifold.eventually_outside`: the order of a bent leg and another one.
-/

open Set Filter RibbonGraphB DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### The profile -/

/-- **The profile of the turning** along the radius. -/
def twistProfile (r : ℝ) : ℝ :=
  Real.smoothTransition (50 * r - 85 / 4)

/-- The stage of the turning at a value of the profile. -/
def twistStage (σ : ℝ) : ℝ :=
  Real.smoothTransition (2 * σ)

theorem contDiff_twistProfile : ContDiff ℝ ∞ twistProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_twistStage : ContDiff ℝ ∞ twistStage :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem monotone_twistProfile : Monotone twistProfile := fun x y h =>
  Real.smoothTransition.monotone (by linarith)

theorem twistProfile_of_le {r : ℝ} (h : r ≤ 17 / 40) : twistProfile r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem twistProfile_of_ge {r : ℝ} (h : 89 / 200 ≤ r) : twistProfile r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem twistProfile_mem (r : ℝ) : twistProfile r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem twistStage_mem (σ : ℝ) : twistStage σ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem twistStage_of_le {σ : ℝ} (h : σ ≤ 0) : twistStage σ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem twistStage_of_ge {σ : ℝ} (h : 1 / 2 ≤ σ) : twistStage σ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The smooth step grows strictly from a value strictly between its ends. -/
theorem smoothTransition_lt_of_mem {x y : ℝ} (h : Real.smoothTransition x ∈ Ioo (0 : ℝ) 1)
    (hxy : x < y) : Real.smoothTransition x < Real.smoothTransition y := by
  have hx₀ : 0 < x := not_le.1 fun hx => h.1.ne' (Real.smoothTransition.zero_of_nonpos hx)
  rcases le_or_gt y 1 with hy | hy
  · exact Real.smoothTransition_lt_of_lt hx₀.le hy hxy
  · rw [Real.smoothTransition.one_of_one_le hy.le]
    exact h.2

/-! ### Along a leg -/

/-- The profile along a leg, by its distance from the middle height. -/
def legProfile (ζ : ℝ) : ℝ :=
  twistProfile (Real.sqrt 2 * ζ)

/-- The stage along a leg. -/
def legStage (ζ : ℝ) : ℝ :=
  twistStage (legProfile ζ)

theorem contDiff_legProfile : ContDiff ℝ ∞ legProfile :=
  contDiff_twistProfile.comp (contDiff_const.mul contDiff_id)

theorem contDiff_legStage : ContDiff ℝ ∞ legStage :=
  contDiff_twistStage.comp contDiff_legProfile

theorem monotone_legProfile : Monotone legProfile := fun _ _ h =>
  monotone_twistProfile (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2))

theorem monotone_legStage : Monotone legStage := fun x y h =>
  Real.smoothTransition.monotone (by linarith [monotone_legProfile h])

theorem legProfile_of_le {ζ : ℝ} (h : ζ ≤ 3 / 10) : legProfile ζ = 0 := by
  refine twistProfile_of_le ((mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)).trans ?_)
  have h2 : Real.sqrt 2 ≤ 17 / 12 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

theorem legStage_of_le {ζ : ℝ} (h : ζ ≤ 3 / 10) : legStage ζ = 0 :=
  twistStage_of_le (legProfile_of_le h).le

theorem legProfile_third : legProfile (1 / 3) = 1 := by
  refine twistProfile_of_ge ?_
  have h2 : (267 / 200 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- Where the profile is still, so is the stage. -/
theorem deriv_legStage (ζ : ℝ) :
    deriv legStage ζ = deriv twistStage (legProfile ζ) * deriv legProfile ζ :=
  deriv_comp ζ (contDiff_twistStage.differentiable (by simp) _)
    (contDiff_legProfile.differentiable (by simp) _)

/-- The stage grows strictly from a value strictly between its ends. -/
theorem legStage_lt {ζ ζ' : ℝ} (h : legStage ζ ∈ Ioo (0 : ℝ) 1) (hlt : ζ < ζ') :
    legStage ζ < legStage ζ' := by
  have hp : twistProfile (Real.sqrt 2 * ζ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨not_le.1 fun hp => h.1.ne' (twistStage_of_le hp),
      not_le.1 fun hp => h.2.ne (twistStage_of_ge (by
        linarith [show 1 ≤ legProfile ζ from hp]))⟩
  refine smoothTransition_lt_of_mem h (mul_lt_mul_of_pos_left ?_ two_pos)
  exact smoothTransition_lt_of_mem hp
    (by linarith [mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))])

/-- Strictly inside the turning the profile and the stage move. -/
theorem deriv_legStage_pos {ζ : ℝ} (h : legStage ζ ∈ Ioo (0 : ℝ) 1) :
    0 < deriv legProfile ζ ∧ 0 < deriv legStage ζ := by
  have hp : legProfile ζ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨not_le.1 fun hp => h.1.ne' (twistStage_of_le hp),
      not_le.1 fun hp => h.2.ne (twistStage_of_ge hp)⟩
  have hx : 0 < 50 * (Real.sqrt 2 * ζ) - 85 / 4 ∧ 50 * (Real.sqrt 2 * ζ) - 85 / 4 < 1 :=
    ⟨not_le.1 fun hx => hp.1.ne' (Real.smoothTransition.zero_of_nonpos hx),
      not_le.1 fun hx => by
        have : legProfile ζ = 1 := Real.smoothTransition.one_of_one_le hx
        linarith [hp.2]⟩
  have h₁ : 0 < deriv legProfile ζ := by
    have hd : HasDerivAt legProfile
        (deriv Real.smoothTransition (50 * (Real.sqrt 2 * ζ) - 85 / 4) *
          (50 * (Real.sqrt 2 * 1))) ζ :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp ζ
        ((((hasDerivAt_id ζ).const_mul (Real.sqrt 2)).const_mul 50).sub_const _)
    rw [hd.deriv]
    exact mul_pos (Real.deriv_smoothTransition_pos hx.1 hx.2) (by positivity)
  refine ⟨h₁, ?_⟩
  rw [deriv_legStage]
  refine mul_pos ?_ h₁
  have hd : HasDerivAt twistStage (deriv Real.smoothTransition (2 * legProfile ζ) * (2 * 1))
      (legProfile ζ) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp
      (legProfile ζ) ((hasDerivAt_id (legProfile ζ)).const_mul 2)
  rw [hd.deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos (by linarith [hp.1]) (by linarith [hp.2]))
    (by norm_num)

theorem continuous_legSpread (up : Bool) : Continuous (legSpread up) := by
  have hm : Continuous fun ζ => outward up * ζ := continuous_const.mul continuous_id
  exact (contDiff_radius.continuous.comp hm).mul
    ((Real.continuous_cos.comp (contDiff_angle.continuous.comp hm)).sub
      (Real.continuous_sin.comp (contDiff_angle.continuous.comp hm)))

variable (above i : Bool) (K : ℝ)

/-- **The place across of a leg on the turned screen**, outwards. -/
def legAcross (j : Fin 4) (ζ : ℝ) : ℝ :=
  (1 - legStage ζ) * legSpread (isUpper j) ζ + legStage ζ * (ζ * (legEnd above i K j).1)

/-- **The height of a leg on the turned screen**, in the direction of its corner. -/
def legHeight (j : Fin 4) (ζ : ℝ) : ℝ :=
  ζ * ((1 - legStage ζ) + legStage ζ * (legEnd above i K j).2)

theorem continuous_legAcross (j : Fin 4) : Continuous (legAcross above i K j) := by
  have := contDiff_legStage.continuous
  have := continuous_legSpread (isUpper j)
  unfold legAcross
  fun_prop

theorem contDiff_legHeight (j : Fin 4) : ContDiff ℝ ∞ (legHeight above i K j) :=
  contDiff_id.mul ((contDiff_const.sub contDiff_legStage).add
    (contDiff_legStage.mul contDiff_const))

theorem deriv_legHeight (j : Fin 4) (ζ : ℝ) :
    deriv (legHeight above i K j) ζ = (1 - legStage ζ) + legStage ζ * (legEnd above i K j).2 +
      ζ * (deriv legStage ζ * ((legEnd above i K j).2 - 1)) := by
  have h := (contDiff_legStage.differentiable (by simp) ζ).hasDerivAt
  have hd : HasDerivAt (legHeight above i K j) (1 * ((1 - legStage ζ) + legStage ζ *
      (legEnd above i K j).2) + ζ * (-deriv legStage ζ +
      deriv legStage ζ * (legEnd above i K j).2)) ζ :=
    (hasDerivAt_id ζ).mul ((h.const_sub 1).add (h.mul_const _))
  rw [hd.deriv]
  ring

variable {above i} {K}

theorem legHeight_of_le (j : Fin 4) {ζ : ℝ} (h : ζ ≤ 3 / 10) : legHeight above i K j ζ = ζ := by
  simp [legHeight, legStage_of_le h]

theorem legAcross_of_le (j : Fin 4) {ζ : ℝ} (h : ζ ≤ 3 / 10) :
    legAcross above i K j ζ = legSpread (isUpper j) ζ := by
  simp [legAcross, legStage_of_le h]

/-- An unbent leg ends in its direction. -/
theorem quarter_le_legEnd (hK : 1 ≤ K) {j : Fin 4} (hb : isBent above i j = false) :
    1 / 4 ≤ (legEnd above i K j).2 := by
  cases hs : isStrand above i j
  · linarith [((legEnd_cases above i hK j).1 hs).2]
  · refine (((legEnd_cases above i hK j).2 hs).2.1) ?_
    simpa [isBent, hs] using hb

/-- The far direction of a bent leg. -/
theorem legEnd_bent (hK : 1 ≤ K) {j : Fin 4} (hb : isBent above i j = true) :
    (legEnd above i K j).1 = 0 ∧ (legEnd above i K j).2 ∈ Icc (-(3 / 4) : ℝ) (-(1 / 4)) := by
  simp only [isBent, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  exact ⟨((legEnd_cases above i hK j).2 hb.2).1, ((legEnd_cases above i hK j).2 hb.2).2.2 hb.1⟩

/-- An unbent leg is on the side of its corner. -/
theorem legHeight_pos (hK : 1 ≤ K) {j : Fin 4} (hb : isBent above i j = false) {ζ : ℝ}
    (hζ : 0 < ζ) : 0 < legHeight above i K j ζ := by
  have := quarter_le_legEnd hK hb
  obtain ⟨h₀, h₁⟩ := twistStage_mem (legProfile ζ)
  exact mul_pos hζ (by rw [legStage]; nlinarith)

/-- **An unbent leg rises for a large rate.** -/
theorem eventually_straight (hK : 1 ≤ K) {j : Fin 4} (hb : isBent above i j = false) :
    ∀ᶠ L in atTop, ∀ ζ ∈ Icc (1 / 20 : ℝ) (1 / 3), 0 < deriv (legHeight above i K j) ζ +
      L * (deriv legProfile ζ * legHeight above i K j ζ) := by
  refine eventually_pos_add isCompact_Icc
    ((contDiff_infty_iff_deriv.1 (contDiff_legHeight above i K j)).2.continuous.continuousOn)
    (((contDiff_infty_iff_deriv.1 contDiff_legProfile).2.continuous.mul
      (contDiff_legHeight above i K j).continuous).continuousOn)
    (fun ζ hζ => mul_nonneg monotone_legProfile.deriv_nonneg
      (legHeight_pos hK hb (by linarith [hζ.1])).le) fun ζ hζ h0 => ?_
  have hp := (mul_eq_zero.1 h0).resolve_right (legHeight_pos hK hb (by linarith [hζ.1])).ne'
  rw [deriv_legHeight, deriv_legStage, hp, mul_zero, zero_mul, mul_zero, add_zero]
  have := quarter_le_legEnd hK hb
  obtain ⟨h₀, h₁⟩ := twistStage_mem (legProfile ζ)
  rw [legStage]
  nlinarith

/-- **A bent leg for a large rate**: it rises, turns once past a quarter and before the turning
is over, and beyond the turn it is farther out at each height. -/
theorem eventually_bent (hK : 1 ≤ K) {j : Fin 4} (hb : isBent above i j = true) :
    ∀ᶠ L in atTop, ∃ T ∈ Ioo (3 / 10 : ℝ) (1 / 3), legProfile T < 1 / 2 ∧
      (∀ ζ ∈ Ico (1 / 20 : ℝ) T, 0 < deriv (legHeight above i K j) ζ +
        L * (deriv legProfile ζ * legHeight above i K j ζ)) ∧
      (∀ ζ ∈ Ioc T (1 / 3), deriv (legHeight above i K j) ζ +
        L * (deriv legProfile ζ * legHeight above i K j ζ) < 0) ∧
      deriv (legHeight above i K j) T + L * (deriv legProfile T * legHeight above i K j T) = 0 ∧
      deriv (fun ζ => deriv (legHeight above i K j) ζ +
        L * (deriv legProfile ζ * legHeight above i K j ζ)) T < 0 ∧
      ∀ ζ ∈ Ico (1 / 20 : ℝ) T, ∀ ζ' ∈ Ioc T (1 / 3),
        Real.exp (L * legProfile ζ) * legHeight above i K j ζ =
            Real.exp (L * legProfile ζ') * legHeight above i K j ζ' →
          Real.exp (L * legProfile ζ) * legAcross above i K j ζ <
            Real.exp (L * legProfile ζ') * legAcross above i K j ζ' := by
  obtain ⟨hX, hY₀, hY₁⟩ := legEnd_bent hK hb
  set E := (legEnd above i K j).2 with hE
  set τ₀ := 1 / (1 - E) with hτ₀def
  have hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.2 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have h310 : legStage (3 / 10) = 0 := legStage_of_le le_rfl
  have h13 : legStage (1 / 3) = 1 := twistStage_of_ge (by rw [legProfile_third]; norm_num)
  obtain ⟨c₀, hc₀, hτc⟩ := intermediate_value_Ioo (show (3 / 10 : ℝ) ≤ 1 / 3 by norm_num)
    contDiff_legStage.continuous.continuousOn
    (show τ₀ ∈ Ioo (legStage (3 / 10)) (legStage (1 / 3)) by rwa [h310, h13])
  obtain ⟨c₁, hc₁, hτ₁⟩ := intermediate_value_Ioo hc₀.1.le
    contDiff_legStage.continuous.continuousOn
    (show τ₀ / 2 ∈ Ioo (legStage (3 / 10)) (legStage c₀) by
      rw [h310, hτc]; constructor <;> linarith [hτ₀.1])
  have hzero : (1 - τ₀) + τ₀ * E = 0 := by
    rw [hτ₀def]
    field_simp [show (1 - E) ≠ 0 by linarith]
    ring
  have hYc : legHeight above i K j c₀ = 0 := by simp [legHeight, hτc, ← hE, hzero]
  obtain ⟨hp₀, hs₀⟩ := deriv_legStage_pos (hτc.symm ▸ hτ₀)
  have hY'c : deriv (legHeight above i K j) c₀ < 0 := by
    rw [deriv_legHeight, hτc, hzero, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith [hc₀.1]) (mul_neg_of_pos_of_neg hs₀ (by linarith))
  have hsign : ∀ ζ, (ζ < c₀ → legStage ζ < τ₀) ∧ (c₀ < ζ → τ₀ < legStage ζ) := fun ζ =>
    ⟨fun h => lt_of_le_of_ne (hτc ▸ monotone_legStage h.le) fun e =>
        (legStage_lt (e.symm ▸ hτ₀) h).ne (e.trans hτc.symm),
      fun h => hτc ▸ legStage_lt (hτc.symm ▸ hτ₀) h⟩
  have hval : ∀ ζ, (1 - legStage ζ) + legStage ζ * E = (1 - E) * (τ₀ - legStage ζ) := fun ζ => by
    rw [hτ₀def]
    field_simp [show (1 - E) ≠ 0 by linarith]
    ring
  have hflat : ∀ ζ, deriv legProfile ζ = 0 → deriv (legHeight above i K j) ζ =
      (1 - E) * (τ₀ - legStage ζ) := fun ζ h => by
    rw [deriv_legHeight, deriv_legStage, h, mul_zero, zero_mul, mul_zero, add_zero, ← hval]
  have hleft : ∀ ζ, 0 < ζ → ζ < c₀ → 0 < legHeight above i K j ζ ∧
      (deriv legProfile ζ = 0 → 0 < deriv (legHeight above i K j) ζ) := fun ζ hζ h => by
    have hp : 0 < (1 - E) * (τ₀ - legStage ζ) :=
      mul_pos (by linarith) (sub_pos.2 ((hsign ζ).1 h))
    refine ⟨mul_pos hζ ?_, fun e => (hflat ζ e).symm ▸ hp⟩
    rw [← hE, hval]
    exact hp
  have hright : ∀ ζ ∈ Ioc c₀ (1 / 3), legHeight above i K j ζ < 0 ∧
      (deriv legProfile ζ = 0 → deriv (legHeight above i K j) ζ < 0) := fun ζ hζ => by
    have hp : (1 - E) * (τ₀ - legStage ζ) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (sub_neg.2 ((hsign ζ).2 hζ.1))
    refine ⟨mul_neg_of_pos_of_neg (by linarith [hc₀.1, hζ.1]) ?_, fun e => (hflat ζ e).symm ▸ hp⟩
    rw [← hE, hval]
    exact hp
  have hp₁ : 0 < legProfile c₁ :=
    not_le.1 fun h => by linarith [hτ₀.1, hτ₁.symm.trans (twistStage_of_le h)]
  have ht := eventually_turn contDiff_legProfile (contDiff_legHeight above i K j)
    monotone_legProfile (a := 1 / 20) (by linarith [hc₀.1]) hc₀.2.le hc₁.2 hp₀ hYc hY'c
    (fun ζ hζ => hleft ζ (by linarith [hζ.1]) hζ.2) hright
  -- the coupon side against the part beyond the turn
  have ho := eventually_beyond (isCompact_Icc (a := c₁) (b := 1 / 3))
    (isCompact_Icc (a := 1 / 20) (b := 3 / 10)) contDiff_legProfile.continuous
    contDiff_legProfile.continuous
    (u := fun ζ => (legAcross above i K j ζ, legHeight above i K j ζ))
    (u' := fun ζ => (legAcross above i K j ζ, legHeight above i K j ζ))
    ((continuous_legAcross above i K j).prodMk (contDiff_legHeight above i K j).continuous)
    ((continuous_legAcross above i K j).prodMk (contDiff_legHeight above i K j).continuous)
    (fun ζ hζ ζ' hζ' e => by
      rw [legProfile_of_le hζ'.2] at e
      linarith [monotone_legProfile hζ.1])
    (fun ζ hζ e => by
      have hs : legStage ζ = τ₀ := by
        rcases lt_trichotomy ζ c₀ with h | h | h
        · exact absurd e (hleft ζ (by linarith [hζ.1, hc₁.1]) h).1.ne'
        · rw [h, hτc]
        · exact absurd e (hright ζ ⟨h, hζ.2⟩).1.ne
      simp only [legAcross, hX, hs, mul_zero, add_zero]
      exact mul_pos (by linarith [hτ₀.2]) (legSpread_spec _ (by linarith [hζ.1, hc₁.1])).1)
    (fun ζ hζ e => absurd e (by rw [legHeight_of_le j hζ.2]; linarith [hζ.1]))
  filter_upwards [ht, ho, eventually_ge_atTop (0 : ℝ)] with L ⟨T, hT, h₁, h₂, h₃, h₄⟩ ho hL
  have hT₁ : c₁ < T := (le_max_right _ _).trans_lt hT.1
  refine ⟨T, ⟨hc₁.1.trans hT₁, hT.2.trans hc₀.2⟩, ?_, h₁, h₂, h₃, h₄, ?_⟩
  · by_contra h
    linarith [(hsign T).1 hT.2, twistStage_of_ge (not_lt.1 h), hτ₀.2,
      show legStage T = twistStage (legProfile T) from rfl]
  intro ζ hζ ζ' hζ' e
  rcases le_or_gt ζ (3 / 10) with h | h
  · exact ho ζ' ⟨(hT₁.trans hζ'.1).le, hζ'.2⟩ ζ ⟨hζ.1, h⟩ e.symm
  -- both beyond a quarter: the slope grows with the stage
  have hpos := (hleft ζ (by linarith) (hζ.2.trans hT.2)).1
  have hpos' : 0 < legHeight above i K j ζ' := by
    have := e ▸ mul_pos (Real.exp_pos (L * legProfile ζ)) hpos
    exact (pos_iff_pos_of_mul_pos this).1 (Real.exp_pos _)
  have hlt := hζ.2.trans hζ'.1
  have hs : legStage ζ < legStage ζ' := by
    refine lt_of_le_of_ne (monotone_legStage hlt.le) fun hse => ?_
    have hle : Real.exp (L * legProfile ζ) ≤ Real.exp (L * legProfile ζ') :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (monotone_legProfile hlt.le) hL)
    simp only [legHeight, ← hse, ← mul_assoc] at e hpos
    have hq : 0 < (1 - legStage ζ) + legStage ζ * (legEnd above i K j).2 :=
      (pos_iff_pos_of_mul_pos hpos).1 (by linarith)
    have := mul_right_cancel₀ hq.ne' e
    nlinarith [mul_lt_mul_of_pos_left hlt (Real.exp_pos (L * legProfile ζ'))]
  simp only [legAcross, hX, mul_zero, add_zero,
    (legSpread_spec (isUpper j) (show (1 / 20 : ℝ) ≤ ζ by linarith)).2.2 (by linarith),
    (legSpread_spec (isUpper j) (show (1 / 20 : ℝ) ≤ ζ' by linarith)).2.2 (by linarith)]
  simp only [legHeight, ← hE] at e hpos hpos'
  set a := Real.exp (L * legProfile ζ) * ζ with ha
  set a' := Real.exp (L * legProfile ζ') * ζ' with ha'
  have hq : 0 < (1 - legStage ζ) + legStage ζ * E := (pos_iff_pos_of_mul_pos hpos).1 (by linarith)
  have hq' : 0 < (1 - legStage ζ') + legStage ζ' * E :=
    (pos_iff_pos_of_mul_pos hpos').1 (by linarith)
  have e' : a * ((1 - legStage ζ) + legStage ζ * E) =
      a' * ((1 - legStage ζ') + legStage ζ' * E) := by
    rw [ha, ha', mul_assoc, mul_assoc, e]
  have ha₀ : 0 < a := mul_pos (Real.exp_pos _) (by linarith)
  have hgoal : a * (1 - legStage ζ) < a' * (1 - legStage ζ') := by
    refine lt_of_mul_lt_mul_right ?_ hq'.le
    nlinarith [mul_pos (mul_pos ha₀ (sub_pos.2 hs)) (show (0 : ℝ) < -E by linarith)]
  linear_combination hgoal

/-- **A bent leg and another one for a large rate**: at one height the bent one is the farther. -/
theorem eventually_outside (hK : 1 ≤ K) {j j' : Fin 4} (hb : isBent above i j = true)
    (hne : j' ≠ j) : ∀ᶠ L in atTop, ∀ ζ ∈ Icc (1 / 20 : ℝ) (1 / 3),
      ∀ ζ' ∈ Icc (1 / 20 : ℝ) (1 / 3),
        Real.exp (L * legProfile ζ) *
              (outward (twistCorner i j).1 * legHeight above i K j ζ) =
            Real.exp (L * legProfile ζ') *
              (outward (twistCorner i j').1 * legHeight above i K j' ζ') →
          Real.exp (L * legProfile ζ') * (outward (twistCorner i j).2 *
              (outward (twistCorner i j').2 * legAcross above i K j' ζ')) <
            Real.exp (L * legProfile ζ) * legAcross above i K j ζ := by
  obtain ⟨hX, hY₀, hY₁⟩ := legEnd_bent hK hb
  have hs : isStrand above i j = true := by
    simp only [isBent, Bool.and_eq_true] at hb
    exact hb.2
  have hc := twistCorner_of_strand above i j j' hs hne
  refine eventually_beyond isCompact_Icc isCompact_Icc contDiff_legProfile.continuous
    contDiff_legProfile.continuous
    (u := fun ζ => (legAcross above i K j ζ,
      outward (twistCorner i j).1 * legHeight above i K j ζ))
    (u' := fun ζ => (outward (twistCorner i j).2 * (outward (twistCorner i j').2 *
      legAcross above i K j' ζ), outward (twistCorner i j').1 * legHeight above i K j' ζ))
    ((continuous_legAcross above i K j).prodMk
      (continuous_const.mul (contDiff_legHeight above i K j).continuous))
    ((continuous_const.mul (continuous_const.mul (continuous_legAcross above i K j'))).prodMk
      (continuous_const.mul (contDiff_legHeight above i K j').continuous))
    (fun ζ hζ ζ' hζ' hp a ha e => ?_) (fun ζ hζ e => ?_) fun ζ' hζ' e => ?_
  · have hst : legStage ζ' = legStage ζ := congrArg twistStage hp.symm
    obtain ⟨h₀, h₁⟩ := twistStage_mem (legProfile ζ)
    have hs₁ := (legSpread_spec (isUpper j) hζ.1)
    have hs₂ := (legSpread_spec (isUpper j') hζ'.1)
    simp only [legAcross, legHeight, hst] at e ⊢
    rcases h₀.eq_or_lt with hz | hz
    · -- in the coupon
      rw [show legStage ζ = 0 from hz.symm] at e ⊢
      simp only [sub_zero, one_mul, zero_mul, add_zero, mul_one] at e ⊢
      have hT : (twistCorner i j').1 = (twistCorner i j).1 := by
        by_contra h
        rw [Bool.eq_not_of_ne h] at e
        cases hT : (twistCorner i j).1 <;> simp [hT, outward] at e <;>
          nlinarith [ha.1, ha.2, hζ.1, hζ'.1]
      have hR : (twistCorner i j').2 = !(twistCorner i j).2 :=
        Bool.eq_not_of_ne fun h => hne (twistCorner_injective i (Prod.ext hT h))
      have hneg : outward (twistCorner i j).2 * (outward (twistCorner i j').2 *
          legSpread (isUpper j') ζ') = -legSpread (isUpper j') ζ' := by
        rw [hR]
        cases (twistCorner i j).2 <;> simp [outward]
      rw [hneg]
      nlinarith [mul_pos ha.1 hs₁.1, mul_pos (sub_pos.2 ha.2) hs₂.1]
    · -- beyond a quarter: the directions
      have h310 : ∀ {x}, legStage x = legStage ζ → 3 / 10 < x := fun {x} hx =>
        not_le.1 fun h => hz.ne (by rw [← legStage_of_le h, hx]; rfl)
      have hζ₁ := h310 (x := ζ) rfl
      have hζ₂ := h310 hst
      rw [hs₁.2.2 (by linarith), hs₂.2.2 (by linarith)]
      set b := a * ζ / (a * ζ + (1 - a) * ζ') with hbdef
      have hp₁ : 0 < a * ζ := mul_pos ha.1 (by linarith)
      have hp₂ : 0 < (1 - a) * ζ' := mul_pos (sub_pos.2 ha.2) (by linarith)
      have hsum : 0 < a * ζ + (1 - a) * ζ' := add_pos hp₁ hp₂
      have hb₁ : 1 - b = (1 - a) * ζ' / (a * ζ + (1 - a) * ζ') := by
        rw [hbdef]; field_simp; ring
      obtain ⟨hx, hy⟩ := legPath_eq above i K j (legStage ζ)
      obtain ⟨hx', hy'⟩ := legPath_eq above i K j' (legStage ζ)
      have hsq : ∀ x : Bool, ∀ y : ℝ, outward x * (outward x * y) = y := fun x y => by
        cases x <;> simp [outward]
      have key := legPath_beyond hK hb hne (τ := legStage ζ) (a := b) ⟨h₀, h₁⟩
        ⟨div_pos hp₁ hsum, (div_lt_one hsum).2 (by linarith)⟩ (by
          rw [hb₁, hbdef, div_mul_eq_mul_div, div_mul_eq_mul_div]
          congr 1
          rw [← hy, ← hy', mul_left_comm (outward (twistCorner i j).1), hsq,
            mul_left_comm (outward (twistCorner i j').1), hsq] at e
          linear_combination e)
      rw [hb₁, hbdef, hx, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_lt_div_iff_of_pos_right hsum] at key
      rw [show (legPath above i K j' (legStage ζ)).1 = outward (twistCorner i j').2 *
          ((1 - legStage ζ) + legStage ζ * (legEnd above i K j').1) by
        rw [← hx', hsq]] at key
      linear_combination key
  · simp only [mul_eq_zero] at e
    have e' := e.resolve_left (by cases (twistCorner i j).1 <;> simp [outward])
    simp only [legHeight, mul_eq_zero] at e'
    have e'' := e'.resolve_left (by linarith [hζ.1])
    obtain ⟨h₀, h₁⟩ := twistStage_mem (legProfile ζ)
    simp only [legAcross, hX, mul_zero, add_zero]
    refine mul_pos (sub_pos.2 (lt_of_le_of_ne h₁ fun h => ?_))
      (legSpread_spec _ hζ.1).1
    rw [show legStage ζ = 1 from h] at e''
    linarith
  · simp only [mul_eq_zero] at e
    have e' := e.resolve_left (by cases (twistCorner i j').1 <;> simp [outward])
    have hb' : isBent above i j' = true := by
      by_contra h
      exact (legHeight_pos hK (Bool.eq_false_iff.2 h) (by linarith [hζ'.1])).ne' e'
    obtain ⟨hX', hY₀', hY₁'⟩ := legEnd_bent hK hb'
    have hs' : isStrand above i j' = true := by
      simp only [isBent, Bool.and_eq_true] at hb'
      exact hb'.2
    simp only [legHeight, mul_eq_zero] at e'
    have e'' := e'.resolve_left (by linarith [hζ'.1])
    obtain ⟨h₀, h₁⟩ := twistStage_mem (legProfile ζ')
    have hneg : outward (twistCorner i j).2 * (outward (twistCorner i j').2 *
        legAcross above i K j' ζ') = -legAcross above i K j' ζ' := by
      rw [(hc.2 hs').2]
      cases (twistCorner i j).2 <;> simp [outward]
    show outward (twistCorner i j).2 * (outward (twistCorner i j').2 *
        legAcross above i K j' ζ') < 0
    rw [hneg, neg_lt_zero]
    simp only [legAcross, hX', mul_zero, add_zero]
    refine mul_pos (sub_pos.2 (lt_of_le_of_ne h₁ fun h => ?_))
      (legSpread_spec _ hζ'.1).1
    rw [show legStage ζ' = 1 from h] at e''
    linarith

end FieldTheoryResults.Orbifold

end

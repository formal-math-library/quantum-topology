/-
A radial map of space which carries the ball of radius 4 onto the unit ball.
-/
import Canon.Lemmas.CGP.Pants.Chart

/-!
# The radial shrinking of the ball of radius `4`

For a profile `ψ`, an increasing function of the line equal to `t / 16` up to `33/10` and to
`t - 3` from `18/5` on, the radial map `CGP.UnitValue.shrink ψ` moves the sphere of radius `t` to
that of radius `ψ t`.  It is the homothety of ratio `1/16` near the centre, where the coupon of
the pants lies, and it carries radial collars of the sphere of radius `4` to radial collars of
the unit sphere with the same depths.

## Main definitions and results

* `CGP.UnitValue.IsProfile`, `CGP.UnitValue.exists_isProfile`: profiles.
* `CGP.UnitValue.shrink`: the map, smooth, injective and orientation-preserving.
* `CGP.UnitValue.IsProfile.image_shrink`: it carries the ball of radius `4` onto the unit ball.
* `CGP.UnitValue.IsProfile.fderiv_shrink_axis`: on the first axis it keeps the first two
  directions up to positive factors.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Filter

noncomputable section

namespace CGP.UnitValue

/-- A profile of the shrinking: smooth and increasing, `t / 16` up to `33/10` and `t - 3` from
`18/5` on. -/
structure IsProfile (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  deriv_pos : ∀ t, 0 < deriv ψ t
  eq_low : ∀ t, t ≤ 33 / 10 → ψ t = t / 16
  eq_high : ∀ t, 18 / 5 ≤ t → ψ t = t - 3

/-- There is a profile. -/
theorem exists_isProfile : ∃ ψ, IsProfile ψ := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_smooth_increasing_glue
    (f := fun t : ℝ => t / 16) (g := fun t : ℝ => t - 3) (contDiff_id.div_const _)
    (contDiff_id.sub contDiff_const)
    (fun t => by simp) (fun t => by simp)
    (a := 33 / 10) (b := 18 / 5) (by norm_num) (by norm_num)
  exact ⟨ψ, h1, h2, h3, h4⟩

/-- The distance of a point of space from the origin. -/
def radius (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)

theorem radius_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ radius p :=
  Real.sqrt_nonneg _

theorem radius_sq (p : ℝ × ℝ × ℝ) : radius p ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

theorem radius_smul (c : ℝ) (p : ℝ × ℝ × ℝ) : radius (c • p) = |c| * radius p := by
  rw [radius, radius, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem eq_zero_of_radius_eq_zero {p : ℝ × ℝ × ℝ} (h : radius p = 0) : p = 0 := by
  have h' := radius_sq p
  rw [h] at h'
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_ <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

theorem radius_le_iff {p : ℝ × ℝ × ℝ} {R : ℝ} (hR : 0 ≤ R) :
    radius p ≤ R ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 :=
  Real.sqrt_le_left hR

/-- The radial map which moves the sphere of radius `t` to that of radius `ψ t`, the homothety of
ratio `1/16` in the ball of radius `3`. -/
def shrink (ψ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if radius p ≤ 3 then (1 / 16 : ℝ) • p else (ψ (radius p) / radius p) • p

namespace IsProfile

variable {ψ : ℝ → ℝ} (h : IsProfile ψ)
include h

theorem strictMono : StrictMono ψ :=
  strictMono_of_deriv_pos h.deriv_pos

theorem map_four : ψ 4 = 1 := by
  rw [h.eq_high 4 (by norm_num)]
  norm_num

theorem nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t :=
  (by rw [h.eq_low 0 (by norm_num)]; norm_num : ψ 0 = 0) ▸ h.strictMono.monotone ht

/-- Near the centre the shrinking is the homothety. -/
theorem shrink_of_le {p : ℝ × ℝ × ℝ} (hp : radius p ≤ 33 / 10) :
    shrink ψ p = (1 / 16 : ℝ) • p := by
  unfold shrink
  split_ifs with h3
  · rfl
  · have : radius p ≠ 0 := by linarith [not_le.1 h3]
    rw [h.eq_low _ hp]
    congr 1
    field_simp

/-- The shrinking on a ray. -/
theorem shrink_smul {y : ℝ × ℝ × ℝ} (hy : radius y = 1) {t : ℝ} (ht : 0 ≤ t) :
    shrink ψ (t • y) = ψ t • y := by
  have hr : radius (t • y) = t := by rw [radius_smul, hy, abs_of_nonneg ht, mul_one]
  rcases le_or_gt t (33 / 10) with h1 | h1
  · rw [h.shrink_of_le (hr.trans_le h1), h.eq_low t h1, smul_smul]
    congr 1
    ring
  · rw [shrink, if_neg (by linarith), hr, smul_smul, div_mul_cancel₀]
    linarith

/-- The shrinking moves the radius by the profile. -/
theorem radius_shrink (p : ℝ × ℝ × ℝ) : radius (shrink ψ p) = ψ (radius p) := by
  rcases (radius_nonneg p).eq_or_lt with h0 | h0
  · rw [eq_zero_of_radius_eq_zero h0.symm, h.shrink_of_le (by simp [radius]; norm_num),
      smul_zero, h.eq_low _ (by simp [radius]; norm_num)]
    simp [radius]
  · rw [shrink]
    split_ifs with h3
    · rw [radius_smul, h.eq_low _ (by linarith)]
      norm_num
      ring
    · rw [radius_smul, abs_of_nonneg (div_nonneg (h.nonneg h0.le) h0.le),
        div_mul_cancel₀ _ h0.ne']

/-- The shrinking is injective. -/
theorem injective_shrink : Function.Injective (shrink ψ) := fun p q e => by
  have hr : radius p = radius q :=
    h.strictMono.injective (by rw [← h.radius_shrink, ← h.radius_shrink, e])
  rcases (radius_nonneg p).eq_or_lt with h0 | h0
  · rw [eq_zero_of_radius_eq_zero h0.symm, eq_zero_of_radius_eq_zero (hr.symm.trans h0.symm)]
  · unfold shrink at e
    rw [← hr] at e
    split_ifs at e with h3
    · exact smul_right_injective (ℝ × ℝ × ℝ) (by norm_num : (1 / 16 : ℝ) ≠ 0) e
    · refine smul_right_injective (ℝ × ℝ × ℝ) (div_pos ?_ h0).ne' e
      have := h.strictMono h0
      rwa [h.eq_low 0 (by norm_num), zero_div] at this

/-- **The shrinking carries the ball of radius `4` onto the unit ball.** -/
theorem image_shrink :
    shrink ψ '' {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2} =
      {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hr := (radius_le_iff (by norm_num)).2 hp
    have := (radius_le_iff zero_le_one).1 ((h.radius_shrink p).trans_le
      ((h.strictMono.monotone hr).trans h.map_four.le))
    rwa [one_pow] at this
  · intro hq
    have hq' : radius q ≤ 1 := (radius_le_iff zero_le_one).2 (by rwa [one_pow])
    rcases (radius_nonneg q).eq_or_lt with h0 | h0
    · refine ⟨0, by simp, ?_⟩
      rw [h.shrink_of_le (by simp [radius]; norm_num), smul_zero,
        eq_zero_of_radius_eq_zero h0.symm]
    · have h00 : ψ 0 ≤ radius q := by rw [h.eq_low 0 (by norm_num)]; linarith
      obtain ⟨t, ⟨ht, ht4⟩, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4)
        h.contDiff.continuous.continuousOn ⟨h00, hq'.trans h.map_four.ge⟩
      have hy : radius ((radius q)⁻¹ • q) = 1 := by
        rw [radius_smul, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
      refine ⟨t • (radius q)⁻¹ • q, ?_, ?_⟩
      · refine (radius_le_iff (by norm_num)).1 ?_
        rwa [radius_smul, hy, abs_of_nonneg ht, mul_one]
      · rw [h.shrink_smul hy ht, he, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

/-- The shrinking is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ (shrink ψ) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge (radius p) (33 / 10) with hp | hp
  · refine (contDiff_const_smul (1 / 16 : ℝ)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage continuous_radius).mem_nhds hp] with q hq using
      h.shrink_of_le (le_of_lt hq)
  · have hn : ContDiffAt ℝ ∞ radius p := by
      refine ContDiffAt.sqrt (by fun_prop) fun h0 => ?_
      rw [radius, h0, Real.sqrt_zero] at hp
      norm_num at hp
    refine (((h.contDiff.contDiffAt.comp p hn).div hn (by linarith)).smul
      contDiffAt_id).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_radius).mem_nhds
      (show 3 < radius p by linarith)] with q hq using if_neg (not_le.2 hq)

/-- The derivative of the shrinking outside the ball of radius `3`, at the point `p` in the
direction `v`. -/
theorem fderiv_shrink {p : ℝ × ℝ × ℝ} (hp : 3 < radius p) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (shrink ψ) p v = (ψ (radius p) / radius p) • v +
      ((deriv ψ (radius p) - ψ (radius p) / radius p) *
        (p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2) / radius p ^ 2) • p := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hF : HasDerivAt (fun t : ℝ => shrink ψ (p + t • v)) (fderiv ℝ (shrink ψ) p v) 0 :=
    ((h.contDiff_shrink.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)
  have hq : HasDerivAt
      (fun t : ℝ => (p + t • v).1 ^ 2 + (p + t • v).2.1 ^ 2 + (p + t • v).2.2 ^ 2)
      (2 * (p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2)) 0 := by
    have hc : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => (a + t * b) ^ 2) (2 * (a * b)) 0 := fun a b =>
      ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).pow 2).congr_deriv (by simp; ring)
    have := ((hc p.1 v.1).add (hc p.2.1 v.2.1)).add (hc p.2.2 v.2.2)
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => by simp
  have hn0 : radius p ≠ 0 := by linarith
  have hn : HasDerivAt (fun t : ℝ => radius (p + t • v))
      ((p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2) / radius p) 0 := by
    refine (hq.sqrt ?_).congr_deriv ?_
    · simp only [zero_smul, add_zero]
      rw [← radius_sq]
      exact pow_ne_zero 2 hn0
    · simp only [zero_smul, add_zero]
      rw [← radius]
      field_simp
  have hK := ((h.contDiff.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) hn).fun_div hn
    (by simpa using hn0)
  refine hF.unique ((((hK.smul hl).congr_deriv ?_)).congr_of_eventuallyEq ?_)
  · simp only [Function.comp_apply, zero_smul, add_zero]
    congr 2
    field_simp
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 3 < radius (p + t • v) := by
      refine ((continuous_radius.comp (by fun_prop : Continuous fun t : ℝ => p + t • v)).tendsto
        0).eventually (Ioi_mem_nhds ?_)
      simpa using hp
    filter_upwards [hev] with t ht using if_neg (not_le.2 ht)

/-- The derivative of the shrinking near the centre. -/
theorem fderiv_shrink_of_lt {p : ℝ × ℝ × ℝ} (hp : radius p < 33 / 10) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (shrink ψ) p v = (1 / 16 : ℝ) • v := by
  have he : shrink ψ =ᶠ[𝓝 p] fun q => (1 / 16 : ℝ) • q := by
    filter_upwards [(isOpen_Iio.preimage continuous_radius).mem_nhds hp] with q hq using
      h.shrink_of_le (le_of_lt hq)
  have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (1 / 16 : ℝ) • q)
      ((1 / 16 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
    ((1 / 16 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).hasFDerivAt
  rw [he.fderiv_eq, hd.fderiv]
  rfl

/-- **The shrinking preserves the orientation of space.** -/
theorem preservesAt_shrink (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (shrink ψ) p := by
  apply Pants.preservesAt_of_det3_fderiv_pos
  rcases lt_or_ge (radius p) (33 / 10) with hp | hp
  · simp only [h.fderiv_shrink_of_lt hp]
    norm_num [det3]
  · have hs := radius_sq p
    have hρ : 0 < radius p := by linarith
    have hK : 0 < ψ (radius p) / radius p := by
      refine div_pos ?_ hρ
      have := h.strictMono hρ
      rwa [h.eq_low 0 (by norm_num), zero_div] at this
    simp only [h.fderiv_shrink (show 3 < radius p by linarith)]
    have hd := h.deriv_pos (radius p)
    generalize ψ (radius p) / radius p = K at hK ⊢
    generalize deriv ψ (radius p) = d at hd ⊢
    have e : det3
        (K • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + ((d - K) * (p.1 * 1 + p.2.1 * 0 + p.2.2 * 0) /
          radius p ^ 2) • p)
        (K • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ((d - K) * (p.1 * 0 + p.2.1 * 1 + p.2.2 * 0) /
          radius p ^ 2) • p)
        (K • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + ((d - K) * (p.1 * 0 + p.2.1 * 0 + p.2.2 * 1) /
          radius p ^ 2) • p) = K ^ 2 * d := by
      refine Eq.trans (b := K ^ 3 + K ^ 2 * (d - K) *
        ((p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / radius p ^ 2)) ?_ ?_
      · simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      · rw [← hs, div_self (pow_ne_zero 2 hρ.ne')]
        ring
    rw [e]
    positivity

/-- The shrinking on the first axis. -/
theorem shrink_axis (x : ℝ) :
    shrink ψ (x, 0, 0) = ((if 0 ≤ x then ψ x else -ψ (-x)), 0, 0) := by
  split_ifs with hx
  · have := h.shrink_smul (y := ((1 : ℝ), 0, 0)) (by simp [radius]) hx
    simpa using this
  · have := h.shrink_smul (y := ((-1 : ℝ), 0, 0)) (by simp [radius]) (t := -x) (by linarith)
    simpa using this

/-- **On the first axis the shrinking keeps the first two directions up to positive factors.** -/
theorem fderiv_shrink_axis (x : ℝ) :
    (∃ k > (0 : ℝ), fderiv ℝ (shrink ψ) (x, 0, 0) (1, 0, 0) = k • ((1 : ℝ), 0, 0)) ∧
      ∃ k > (0 : ℝ), fderiv ℝ (shrink ψ) (x, 0, 0) (0, 1, 0) =
        k • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  rcases lt_or_ge (radius (x, 0, 0)) (33 / 10) with hp | hp
  · exact ⟨⟨_, by norm_num, h.fderiv_shrink_of_lt hp _⟩, _, by norm_num,
      h.fderiv_shrink_of_lt hp _⟩
  · have hρ : 0 < radius (x, 0, 0) := by linarith
    have hp3 : 3 < radius (x, 0, 0) := by linarith
    have hx : radius (x, 0, 0) ^ 2 = x ^ 2 := by simpa using radius_sq (x, 0, 0)
    have hx0 : x ≠ 0 := fun e => hρ.ne' (by simp [radius, e])
    refine ⟨⟨deriv ψ (radius (x, 0, 0)), h.deriv_pos _, ?_⟩,
      ψ (radius (x, 0, 0)) / radius (x, 0, 0), div_pos ?_ hρ, ?_⟩
    · rw [h.fderiv_shrink hp3]
      simp only [mul_one, mul_zero, add_zero, hx, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp <;> ring
    · have := h.strictMono hρ
      rwa [h.eq_low 0 (by norm_num), zero_div] at this
    · rw [h.fderiv_shrink hp3]
      simp

end IsProfile

end CGP.UnitValue

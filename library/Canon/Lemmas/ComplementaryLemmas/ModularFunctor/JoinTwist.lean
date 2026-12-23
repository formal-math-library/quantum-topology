import Canon.Lemmas.ComplementaryLemmas.LogChange
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PantsPairGluing

/-!
# The Dehn twist about the circle that joins two pairs of pants

## Main definitions

* `ComplementaryLemmas.joinTwist`: the Dehn twist of the sphere with four holes about the circle along
  which its two pairs of pants are glued.  It moves points of the first pair of pants only.

## Main results

* `ComplementaryLemmas.logChange_joinTurn`: the twist adds a full turn to the argument around a hole.
-/

open Set Topology Complex ExtendedSurface ModularFunctor StandardSurfaceConstruction
open scoped Real

noncomputable section

namespace ComplementaryLemmas

/-- One turn, between the radii `1/6` and `1/4`. -/
def joinProfile (r : ℝ) : ℝ := 2 * π * clamp ((r - 1 / 6) * 12)

/-- The angle of the twist is continuous. -/
theorem continuous_joinProfile : Continuous joinProfile :=
  continuous_const.mul (Profile.continuous_clamp.comp (by fun_prop))

/-- Inside the annulus nothing is turned. -/
theorem joinProfile_of_le {r : ℝ} (h : r ≤ 1 / 6) : joinProfile r = 0 := by
  rw [joinProfile, Profile.clamp_lo _ (by linarith), mul_zero]

/-- Outside the annulus there is a full turn. -/
theorem joinProfile_of_ge {r : ℝ} (h : 1 / 4 ≤ r) : joinProfile r = 2 * π := by
  rw [joinProfile, Profile.clamp_hi _ (by linarith), mul_one]

/-- The twist of the plane about the circle of radius `1/6` around `1/3`. -/
def joinTurn : ℂ ≃ₜ ℂ where
  toFun := rotAbout ((1 / 3 : ℝ) : ℂ) joinProfile
  invFun := rotAbout ((1 / 3 : ℝ) : ℂ) (-joinProfile)
  left_inv := Twists.T_neg _ _
  right_inv := Twists.T_neg' _ _
  continuous_toFun := Twists.T_cont1 _ _ continuous_joinProfile
  continuous_invFun := Twists.T_cont1 _ _ continuous_joinProfile.neg

/-- Outside the annulus points are fixed. -/
theorem joinTurn_eq_self {z : ℂ} (h : ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 6 ∨
    1 / 4 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖) : joinTurn z = z := by
  refine Profile.rot_one _ _ _ ?_
  rcases h with h | h
  · rw [joinProfile_of_le h, Circle.exp_zero]
  · rw [joinProfile_of_ge h, Circle.exp_two_pi]

/-- The annulus lies in the disc filled by the two pairs of pants. -/
theorem mem_pantsRegion_of_norm {z : ℂ} (h : 1 / 6 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖)
    (h' : ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 4) : z ∈ pantsRegion := by
  have key : ∀ c d : ℝ, ‖z - (d : ℂ)‖ ≤ ‖z - (c : ℂ)‖ + |c - d| := fun c d => by
    have := norm_sub_le_norm_sub_add_norm_sub z (c : ℂ) d
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  refine (pantsPlane_mem_iff z).2 ⟨?_, ?_, ?_, ?_⟩
  · have := key (1 / 3) 0
    rw [abs_of_pos (by norm_num), Complex.ofReal_zero, sub_zero] at this
    linarith
  · have := norm_sub_le_norm_sub_add_norm_sub ((1 / 3 : ℝ) : ℂ) z ((-1 / 3 : ℝ) : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
      norm_sub_rev _ z] at this
    linarith
  · have := key (5 / 18) (1 / 3)
    rw [abs_of_neg (by norm_num)] at this
    linarith
  · have := key (7 / 18) (1 / 3)
    rw [abs_of_pos (by norm_num)] at this
    linarith

/-- The twist preserves the disc filled by the two pairs of pants. -/
theorem joinTurn_mem_iff (z : ℂ) : z ∈ pantsRegion ↔ joinTurn z ∈ pantsRegion := by
  by_cases h : ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 6 ∨ 1 / 4 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖
  · rw [joinTurn_eq_self h]
  · rw [not_or, not_le, not_le] at h
    have e : ‖joinTurn z - ((1 / 3 : ℝ) : ℂ)‖ = ‖z - ((1 / 3 : ℝ) : ℂ)‖ := Twists.T_norm _ _ _
    exact iff_of_true (mem_pantsRegion_of_norm h.1.le h.2.le)
      (mem_pantsRegion_of_norm (e ▸ h.1.le) (e ▸ h.2.le))

variable {P : StdS 3} {ρ : Auto P} (W : StdS 4)

/-- The twist of the sphere with four holes, as a homeomorphism. -/
def joinHomeo : W.Q.carrier ≃ₜ W.Q.carrier :=
  (regionChart W).trans ((joinTurn.subtype joinTurn_mem_iff).trans (regionChart W).symm)

/-- In the chart, the twist is that of the plane. -/
theorem regionChart_joinHomeo (x : W.Q.carrier) :
    (regionChart W (joinHomeo W x) : ℂ) = joinTurn (regionChart W x) := by
  simp [joinHomeo]

/-- Points outside the annulus are fixed. -/
theorem joinHomeo_eq_self {x : W.Q.carrier} (h : seamDist W x ≤ 1 / 6 ∨ 1 / 4 ≤ seamDist W x) :
    joinHomeo W x = x :=
  (regionChart W).injective (Subtype.ext ((regionChart_joinHomeo W x).trans (joinTurn_eq_self h)))

/-- The points of the second pair of pants are fixed. -/
theorem joinHomeo_pantsGlue_inr (y : P.Q.carrier) :
    joinHomeo W (pantsGlue P ρ W (.inr y)) = pantsGlue P ρ W (.inr y) :=
  joinHomeo_eq_self W (.inl (seamDist_inr_le W y))

/-- The outer circles of the first pair of pants are away from the annulus. -/
theorem le_seamDist_inl_param (hρ : IsRot P ρ) {j : Fin 3} (hj : j ≠ 0) (t : stdPLCircle) :
    1 / 4 ≤ seamDist W (pantsGlue P ρ W (.inl (P.Q.param (P.Q.numbering j) t))) := by
  obtain ⟨e0, e1, -⟩ := straightParam_three (circ t : ℂ)
  have hw := norm_I_mul_conj (circ t)
  rw [seamDist, regionChart_pantsGlue, pantsPoint_inl_param P hρ]
  fin_cases j
  · exact absurd rfl hj
  · change _ ≤ ‖straightParam 3 0 (circ t) - _‖
    have h := norm_sub_norm_le (I * (circ t : ℂ)) ((1 / 3 : ℝ) : ℂ)
    rw [norm_mul, Complex.norm_I, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)] at h
    rw [e0]
    linarith
  · change _ ≤ ‖straightParam 3 1 (circ t) - _‖
    have h := norm_sub_norm_le ((-2 / 3 : ℝ) : ℂ)
      (-(((1 / 6 : ℝ) : ℂ) * (I * (starRingEnd ℂ) (circ t : ℂ))))
    rw [norm_neg, norm_mul, hw, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_neg (by norm_num), abs_of_pos (by norm_num)] at h
    rw [e1, show ((-1 / 3 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) * (I * (starRingEnd ℂ) (circ t : ℂ)) -
      ((1 / 3 : ℝ) : ℂ) = ((-2 / 3 : ℝ) : ℂ) -
        -(((1 / 6 : ℝ) : ℂ) * (I * (starRingEnd ℂ) (circ t : ℂ))) by push_cast; ring]
    linarith

/-- The outer circles are fixed. -/
theorem joinHomeo_param (hρ : IsRot P ρ) (i : W.Q.boundaryIndex) (t : stdPLCircle) :
    joinHomeo W (W.Q.param i t) = W.Q.param i t := by
  obtain ⟨k, rfl⟩ := W.Q.numbering.surjective i
  obtain ⟨k, h1, h2, rfl⟩ := TwoPants.exists_pantsOuterCircle_eq k
  rw [← pantsGlue_param P W hρ k h1 h2]
  rcases k with j | j
  · exact joinHomeo_eq_self W (.inr (le_seamDist_inl_param W hρ (fun h => h1 (h ▸ rfl)) t))
  · exact joinHomeo_eq_self W (.inl (seamDist_inr_le (P := P) (ρ := ρ) W _))

/-- **The Dehn twist about the joining circle.** -/
def joinTwist (hρ : IsRot P ρ) : Auto W where
  toHomeomorph := joinHomeo W
  map_param i := ⟨i, joinHomeo_param W hρ i⟩
  isOrientationPreserving := by
    refine clauseOP Shrink_h _ _ _ (joinHomeo W).injective
      (chartClause_of_collar W W _ (joinHomeo W).injective 2 2 fun x θ s hs h => ?_)
    have hmem : Pol 3 1 θ s ∈ modelSurface 3 :=
      ((Raw.ModelCover_h 3 three_pos).1 _).2 (.inr (.inr ⟨1, θ, s, hs, rfl⟩))
    have e := chart_pantsGlue_inr (ρ := ρ) P W (y := P.Q.chart.symm ⟨_, hmem⟩) (θ := θ) hs (by simp)
    obtain rfl := W.Q.chart.injective (Subtype.ext (e.trans h.symm))
    exact (congrArg (fun z => (W.Q.chart z : ℂ)) (joinHomeo_pantsGlue_inr W _)).trans h
  map_form x y := by
    rw [W.Q.form_eq_zero]
    rfl

/-- **The twist adds a full turn** to the argument around a hole inside the joining circle, along
every path that crosses the annulus. -/
theorem logChange_joinTurn {z : unitInterval → ℂ} (hz : Continuous z)
    (hz' : ∀ u, 1 / 6 ≤ ‖z u - ((1 / 3 : ℝ) : ℂ)‖) (h0 : 1 / 4 ≤ ‖z 0 - ((1 / 3 : ℝ) : ℂ)‖)
    (h1 : ‖z 1 - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 6) :
    logChange (fun u => joinTurn (z u) - ((5 / 18 : ℝ) : ℂ)) =
      logChange (fun u => z u - ((5 / 18 : ℝ) : ℂ)) - 2 * π * I := by
  set w : unitInterval → ℂ := fun u => z u - ((1 / 3 : ℝ) : ℂ) with hw
  have hcw : Continuous w := hz.sub continuous_const
  have hw0 : ∀ u, w u ≠ 0 := fun u h => by
    have := hz' u
    rw [show z u - ((1 / 3 : ℝ) : ℂ) = w u from rfl, h, norm_zero] at this
    norm_num at this
  obtain ⟨l, hl, el⟩ := exists_log_interval hcw hw0
  set θ : unitInterval → ℝ := fun u => joinProfile ‖w u‖ with hθ
  have hcθ : Continuous θ := continuous_joinProfile.comp hcw.norm
  have hsmall : ∀ u (c : ℂ), ‖c‖ = 1 → ‖((1 / 18 : ℝ) : ℂ) / (w u * c)‖ < 1 := fun u c hc => by
    rw [norm_div, norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      div_lt_one (norm_pos_iff.2 (hw0 u))]
    exact lt_of_lt_of_le (by norm_num) (hz' u)
  have hexp : ∀ u, ‖Complex.exp (θ u * I)‖ = 1 := fun u => Complex.norm_exp_ofReal_mul_I _
  have e1 : ∀ u, Complex.exp (l u + Complex.log (1 + ((1 / 18 : ℝ) : ℂ) / (w u * 1))) =
      z u - ((5 / 18 : ℝ) : ℂ) := fun u => by
    rw [Complex.exp_add, el, Complex.exp_log
      (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hsmall u 1 norm_one))),
      mul_one, mul_add, mul_one, mul_div_cancel₀ _ (hw0 u), hw]
    push_cast
    ring
  have e2 : ∀ u, Complex.exp (l u + θ u * I +
      Complex.log (1 + ((1 / 18 : ℝ) : ℂ) / (w u * Complex.exp (θ u * I)))) =
      joinTurn (z u) - ((5 / 18 : ℝ) : ℂ) := fun u => by
    have h2 : w u * Complex.exp (θ u * I) ≠ 0 := mul_ne_zero (hw0 u) (Complex.exp_ne_zero _)
    have h3 : joinTurn (z u) = ((1 / 3 : ℝ) : ℂ) + w u * Complex.exp (θ u * I) := by
      rw [← Circle.coe_exp]
      rfl
    rw [Complex.exp_add, Complex.exp_add, el, Complex.exp_log
      (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hsmall u _ (hexp u)))),
      mul_add, mul_one, mul_div_cancel₀ _ h2, h3]
    push_cast
    ring
  have t0 : θ 0 = 2 * π := joinProfile_of_ge h0
  have t1 : θ 1 = 0 := joinProfile_of_le h1
  rw [logChange_eq ?_ e1, logChange_eq ?_ e2, t0, t1]
  · have : Complex.exp ((2 * π : ℝ) * I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [this, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast
    ring
  · exact (hl.add (by fun_prop)).add ((continuous_const.add (continuous_const.div (by fun_prop)
      fun u => mul_ne_zero (hw0 u) (Complex.exp_ne_zero _))).clog fun u =>
        Complex.mem_slitPlane_of_norm_lt_one (hsmall u _ (hexp u)))
  · exact hl.add ((continuous_const.add (continuous_const.div (by fun_prop)
      fun u => mul_ne_zero (hw0 u) one_ne_zero)).clog fun u =>
        Complex.mem_slitPlane_of_norm_lt_one (hsmall u 1 norm_one))

end ComplementaryLemmas

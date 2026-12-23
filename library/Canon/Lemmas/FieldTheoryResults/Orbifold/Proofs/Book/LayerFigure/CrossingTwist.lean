/-
The turning of a crossing in a tetrahedron of a layer.
-/
import Canon.Lemmas.Tangle.Defects
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.SlowLinear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.TwistLegs

/-!
# The turning of a crossing

In a tetrahedron of a layer a diffeomorphism of space, fixed off a compact set inside and radial
outside a small ball, makes the coupon upright on the screen of the pole.  The legs then keep
their directions up and down, but for the two strands where pole and coupon disagree: each turns
once and is the farther one at each height.  All are framed towards the viewer.

## Main definitions

* `FieldTheoryResults.Orbifold.IsCrossingTwist`: such a map.

## Main results

* `FieldTheoryResults.Orbifold.exists_crossingTwist`: it exists for every stagger `K ≥ 1` and every size.
-/

open Set Filter RibbonGraphB DefectTQFT.DualModel
open TangleB (spaceEquiv)
open scoped ContDiff Topology Manifold RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The turning of a crossing**: on the ball of radius `17 / 40` the screen of the pole shows
`lam` times the upright coupon; the map is radial where its values are not small and fixed off a
compact set inside; the legs and their framings are as the word of the crossing needs. -/
structure IsCrossingTwist (above i : Bool) (K r lam : ℝ) (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ R
  det_pos : ∀ x, 0 < (fderiv ℝ R x).det
  support : ∃ C, IsCompact C ∧ C ⊆ openTetrahedron ∧ ∀ x ∉ C, R x = x
  radial : ∀ x, r ≤ ‖R x‖ → ∃ c : ℝ, 0 < c ∧ R x = c • x
  coupon : ∀ x, ‖spaceEquiv x‖ ≤ 17 / 40 →
    poleChart above i K (R x) = lam • couponChart i x
  straight : ∀ j, isBent above i j = false → ∀ t ∈ Icc (0 : ℝ) 1,
    0 < outward (twistCorner i j).1 * (poleScreen above i K (R (leg j t))).2 ∧
      0 < outward (twistCorner i j).1 *
        deriv (fun t => (poleScreen above i K (R (leg j t))).2) t
  bent : ∀ j, isBent above i j = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1, ‖R (leg j t₀)‖ < r ∧
    lam / 4 ≤ outward (twistCorner i j).1 * (poleScreen above i K (R (leg j t₀))).2 ∧
    (∀ t ∈ Ico 0 t₀, 0 < outward (twistCorner i j).1 *
      deriv (fun t => (poleScreen above i K (R (leg j t))).2) t) ∧
    (∀ t ∈ Ioc t₀ 1, outward (twistCorner i j).1 *
      deriv (fun t => (poleScreen above i K (R (leg j t))).2) t < 0) ∧
    deriv (fun t => (poleScreen above i K (R (leg j t))).2) t₀ = 0 ∧
    iteratedDeriv 2 (fun t => (poleScreen above i K (R (leg j t))).2) t₀ ≠ 0 ∧
    ∀ t ∈ Ico 0 t₀, ∀ t' ∈ Ioc t₀ 1,
      (poleScreen above i K (R (leg j t))).2 = (poleScreen above i K (R (leg j t'))).2 →
        outward (twistCorner i j).2 * (poleScreen above i K (R (leg j t))).1 <
          outward (twistCorner i j).2 * (poleScreen above i K (R (leg j t'))).1
  ordered : above = i → ∀ j j', (twistCorner i j).1 = (twistCorner i j').1 →
    (twistCorner i j).2 = false → (twistCorner i j').2 = true →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (poleScreen above i K (R (leg j t))).1 < (poleScreen above i K (R (leg j' t'))).1
  outside : ∀ j j', isBent above i j = true → j' ≠ j →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (poleScreen above i K (R (leg j t))).2 = (poleScreen above i K (R (leg j' t'))).2 →
        outward (twistCorner i j).2 * (poleScreen above i K (R (leg j' t'))).1 <
          outward (twistCorner i j).2 * (poleScreen above i K (R (leg j t))).1
  framed : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
    (poleChart above i K (fderiv ℝ R (leg j t) (legFraming j t))).2 =
        c • (poleChart above i K (fderiv ℝ R (leg j t) (deriv (leg j) t))).2 →
      0 < (poleChart above i K (fderiv ℝ R (leg j t) (legFraming j t))).1 -
        c * (poleChart above i K (fderiv ℝ R (leg j t) (deriv (leg j) t))).1

/-! ### The radius -/

theorem norm_spaceEquiv_sq (x : ℝ × ℝ × ℝ) :
    ‖spaceEquiv x‖ ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The ball of the turning is inside the tetrahedron. -/
theorem mem_openTetrahedron_of_norm {x : ℝ × ℝ × ℝ} (h : ‖spaceEquiv x‖ ≤ 89 / 200) :
    x ∈ openTetrahedron := by
  have h2 : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 < 1 / 5 := by
    rw [← norm_spaceEquiv_sq]
    nlinarith [norm_nonneg (spaceEquiv x)]
  intro k
  fin_cases k <;> simp [bary] <;>
    nlinarith [sq_nonneg (2 * x.1 + x.2.2), sq_nonneg (2 * x.1 - x.2.2),
      sq_nonneg (2 * x.2.1 + x.2.2), sq_nonneg (2 * x.2.1 - x.2.2), sq_nonneg (x.1 - 2 * x.2.2),
      sq_nonneg (x.1 + 2 * x.2.2), sq_nonneg (x.2.1 - 2 * x.2.2),
      sq_nonneg (x.2.1 + 2 * x.2.2), sq_nonneg x.1, sq_nonneg x.2.1]

/-- The length of a direction of a leg. -/
theorem norm_rayDir (j : Fin 4) : ‖spaceEquiv (rayDir j)‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg (spaceEquiv (rayDir j))), norm_spaceEquiv_sq]
  congr 1
  fin_cases j <;> simp [rayDir, isUpper, side] <;> norm_num

/-- Up to `3 / 10` the legs are in the ball where the map is linear. -/
theorem norm_leg_lt (j : Fin 4) {t : ℝ} (ht : 0 ≤ t) (h : legDistance t ≤ 3 / 10) :
    ‖spaceEquiv (leg j t)‖ < 17 / 40 := by
  have hd : |height j t| = legDistance t := abs_height ht
  rcases le_total (legDistance t) (1 / 4) with h' | h'
  · have hr : radius (height j t) ≤ 1 / 4 :=
      (tenth_le_radius _).2.trans (max_le (by norm_num) (hd.le.trans h'))
    have hside : side j * side j = 1 := by fin_cases j <;> simp [side]
    have hn : ‖spaceEquiv (leg j t)‖ ^ 2 ≤ 1 / 8 := by
      rw [norm_spaceEquiv_sq]
      have e : (leg j t).1 ^ 2 + (leg j t).2.1 ^ 2 + (leg j t).2.2 ^ 2 =
          radius (height j t) ^ 2 + height j t ^ 2 := by
        simp only [leg, turn]
        linear_combination radius (height j t) ^ 2 * hside +
          (side j * radius (height j t)) ^ 2 * Real.sin_sq_add_cos_sq (angle (height j t))
      rw [e, ← sq_abs (height j t), hd]
      nlinarith [radius_pos (height j t), le_legDistance ht]
    nlinarith [norm_nonneg (spaceEquiv (leg j t))]
  · have e : leg j t = legDistance t • rayDir j := leg_eq_ray j ht h'
    rw [e, map_smul, norm_smul, norm_rayDir, Real.norm_of_nonneg (by linarith)]
    have h2 : Real.sqrt 2 < 17 / 12 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]

/-- The profile at a point of a leg. -/
theorem twistProfile_leg (j : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    twistProfile ‖spaceEquiv (leg j t)‖ = legProfile (legDistance t) := by
  rcases le_or_gt (legDistance t) (3 / 10) with h | h
  · rw [twistProfile_of_le (norm_leg_lt j ht h).le, legProfile_of_le h]
  · have e : leg j t = legDistance t • rayDir j := leg_eq_ray j ht (by linarith)
    rw [e, map_smul, norm_smul, norm_rayDir, Real.norm_of_nonneg (by linarith), mul_comm]
    rfl

/-! ### The turning -/

/-- The turning at a value of the profile. -/
def twistTurn (above i : Bool) (K σ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  twistMap above i K (twistStage σ)

variable {above i : Bool} {K L : ℝ}

theorem twistMap_eq_add (τ : ℝ) : twistMap above i K τ = twistMap above i K 0 +
    τ • (twistMap above i K 1 - twistMap above i K 0) := by
  refine ContinuousLinearMap.ext fun p => (poleChart above i K).injective ?_
  simp only [add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub, poleChart_twistMap]
  module

theorem contDiff_twistTurn : ContDiff ℝ ∞ (twistTurn above i K) := by
  rw [show twistTurn above i K = _ from funext fun σ => twistMap_eq_add (twistStage σ)]
  exact contDiff_const.add (contDiff_twistStage.smul contDiff_const)

theorem deriv_twistTurn_apply (σ : ℝ) (p : ℝ × ℝ × ℝ) :
    poleChart above i K (deriv (twistTurn above i K) σ p) =
      deriv twistStage σ • (poleChart above i K p - couponChart i p) := by
  have h : HasDerivAt (twistTurn above i K)
      (deriv twistStage σ • (twistMap above i K 1 - twistMap above i K 0)) σ := by
    rw [show twistTurn above i K = _ from funext fun σ => twistMap_eq_add (twistStage σ)]
    exact (((contDiff_twistStage.differentiable (by simp) σ).hasDerivAt).smul_const _).const_add _
  rw [h.deriv]
  simp [poleChart_twistMap]

theorem poleChart_twistTurn (σ : ℝ) (p : ℝ × ℝ × ℝ) :
    poleChart above i K (twistTurn above i K σ p) =
      (1 - twistStage σ) • couponChart i p + twistStage σ • poleChart above i K p :=
  poleChart_twistMap above i K _ p

/-- The map: the turning spread slowly along the radius. -/
def twistFun (above i : Bool) (K L : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  slowLinear (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) twistProfile
    (twistTurn above i K) L

theorem twistFun_apply (x : ℝ × ℝ × ℝ) : twistFun above i K L x =
    Real.exp (L * (twistProfile ‖spaceEquiv x‖ - 1)) •
      twistTurn above i K (twistProfile ‖spaceEquiv x‖) x :=
  rfl

/-- Where the profile has passed one half the map is radial. -/
theorem twistFun_radial {x : ℝ × ℝ × ℝ} (h : 1 / 2 ≤ twistProfile ‖spaceEquiv x‖) :
    twistFun above i K L x = Real.exp (L * (twistProfile ‖spaceEquiv x‖ - 1)) • x := by
  rw [twistFun_apply, twistTurn, twistStage_of_ge h, twistMap_one, ContinuousLinearMap.id_apply]

/-- The map is fixed off the ball of the turning. -/
theorem twistFun_of_le {x : ℝ × ℝ × ℝ} (h : 89 / 200 ≤ ‖spaceEquiv x‖) :
    twistFun above i K L x = x := by
  rw [twistFun_radial (by rw [twistProfile_of_ge h]; norm_num), twistProfile_of_ge h]
  simp

theorem twistTurn_zero : twistTurn above i K 0 = twistMap above i K 0 := by
  rw [twistTurn, twistStage_of_le le_rfl]

theorem poleChart_twistFun_of_le {x : ℝ × ℝ × ℝ} (h : ‖spaceEquiv x‖ ≤ 17 / 40) :
    poleChart above i K (twistFun above i K L x) = Real.exp (-L) • couponChart i x := by
  rw [twistFun_apply, twistProfile_of_le h, map_smul, twistTurn_zero, poleChart_twistMap]
  simp

/-- The sign of a corner across. -/
theorem outward_corner_snd (i : Bool) (j : Fin 4) :
    outward (twistCorner i j).2 = outward i * side j := by
  rw [twistCorner, outward_beq, side_eq_outward]

/-- The sign of a corner up. -/
theorem outward_corner_fst (i : Bool) (j : Fin 4) :
    outward (twistCorner i j).1 = outward i * outward (isUpper j) := by
  rw [twistCorner, outward_beq]

/-- **A leg on the turned screen.** -/
theorem poleScreen_twistFun_leg (j : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    (poleScreen above i K (twistFun above i K L (leg j t))).1 =
        outward (twistCorner i j).2 * (Real.exp (L * (legProfile (legDistance t) - 1)) *
          legAcross above i K j (legDistance t)) ∧
      (poleScreen above i K (twistFun above i K L (leg j t))).2 =
        outward (twistCorner i j).1 * (Real.exp (L * (legProfile (legDistance t) - 1)) *
          legHeight above i K j (legDistance t)) := by
  obtain ⟨hu, hz⟩ := leg_screen j t
  have hsq : ∀ x : Bool, outward x * outward x = 1 := fun x => by cases x <;> simp [outward]
  have key : (poleChart above i K (twistTurn above i K (legProfile (legDistance t)) (leg j t))).2 =
      (outward (twistCorner i j).2 * legAcross above i K j (legDistance t),
        outward (twistCorner i j).1 * legHeight above i K j (legDistance t)) := by
    rw [twistTurn, poleChart_twistMap, ← show legStage (legDistance t) =
      twistStage (legProfile (legDistance t)) from rfl]
    simp only [Prod.snd_add, Prod.smul_snd, couponChart_apply, poleChart_apply, hu, hz]
    rcases le_or_gt (legDistance t) (3 / 10) with h | h
    · rw [legStage_of_le h, legAcross_of_le j h, legHeight_of_le j h, zero_smul, add_zero,
        sub_zero, one_smul, outward_corner_snd, outward_corner_fst]
      refine Prod.ext ?_ ?_ <;> ring
    · have e : leg j t = legDistance t • rayDir j := leg_eq_ray j ht (by linarith)
      have hs : poleScreen above i K (leg j t) =
          legDistance t • poleScreen above i K (rayDir j) := by
        rw [e]
        refine Prod.ext ?_ ?_ <;> simp [poleScreen] <;> ring
      simp only [hs, legAcross, legHeight, legEnd,
        (legSpread_spec (isUpper j) (show (1 / 20 : ℝ) ≤ legDistance t by linarith)).2.2
          (by linarith)]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.smul_mk, smul_eq_mul]
      · linear_combination (-(1 - legStage (legDistance t)) * legDistance t) *
          outward_corner_snd i j - legStage (legDistance t) * legDistance t *
          (poleScreen above i K (rayDir j)).1 * hsq (twistCorner i j).2
      · linear_combination (-(1 - legStage (legDistance t)) * legDistance t) *
          outward_corner_fst i j - legStage (legDistance t) * legDistance t *
          (poleScreen above i K (rayDir j)).2 * hsq (twistCorner i j).1
  rw [twistFun_apply, twistProfile_leg j ht]
  have e : poleScreen above i K (Real.exp (L * (legProfile (legDistance t) - 1)) •
      twistTurn above i K (legProfile (legDistance t)) (leg j t)) =
      Real.exp (L * (legProfile (legDistance t) - 1)) •
        (outward (twistCorner i j).2 * legAcross above i K j (legDistance t),
          outward (twistCorner i j).1 * legHeight above i K j (legDistance t)) := by
    rw [← key, show poleScreen above i K _ = (poleChart above i K _).2 from rfl, map_smul,
      Prod.smul_snd]
  rw [e]
  constructor <;> simp only [Prod.smul_mk, smul_eq_mul] <;> ring

/-! ### Heights along a leg -/

theorem hasDerivAt_shrunk {p Y : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hY : ContDiff ℝ ∞ Y) (L x : ℝ) :
    HasDerivAt (fun x => Real.exp (L * (p x - 1)) * Y x)
      (Real.exp (L * (p x - 1)) * (deriv Y x + L * (deriv p x * Y x))) x := by
  have h := ((((hp.differentiable (by simp) x).hasDerivAt).sub_const 1).const_mul L).exp.mul
    (hY.differentiable (by simp) x).hasDerivAt
  exact h.congr_deriv (by ring)

theorem hasDerivAt_legDistance (t : ℝ) : HasDerivAt legDistance (17 / 60) t :=
  (((hasDerivAt_id' t).const_mul (17 / 60 : ℝ)).const_add (1 / 20)).congr_deriv (mul_one _)

theorem contDiff_screen_leg (hL : ContDiff ℝ ∞ (twistFun above i K L)) (j : Fin 4) :
    ContDiff ℝ ∞ fun t => (poleScreen above i K (twistFun above i K L (leg j t))).2 :=
  contDiff_snd.comp (contDiff_snd.comp
    ((poleChart above i K).contDiff.comp (hL.comp (contDiff_leg j))))

/-- The height of a leg on the turned screen grows at the shrunk rate. -/
theorem deriv_screen_leg (hL : ContDiff ℝ ∞ (twistFun above i K L)) (j : Fin 4) {t : ℝ}
    (ht : 0 ≤ t) : deriv (fun t => (poleScreen above i K (twistFun above i K L (leg j t))).2) t =
      outward (twistCorner i j).1 * (17 / 60 * (Real.exp (L * (legProfile (legDistance t) - 1)) *
        (deriv (legHeight above i K j) (legDistance t) +
          L * (deriv legProfile (legDistance t) *
            legHeight above i K j (legDistance t))))) := by
  have hd := ((contDiff_screen_leg hL j).differentiable (by simp) t).hasDerivAt
  have h := ((((hasDerivAt_shrunk contDiff_legProfile (contDiff_legHeight above i K j) L
    (legDistance t)).comp t (hasDerivAt_legDistance t)).const_mul
      (outward (twistCorner i j).1)).hasDerivWithinAt (s := Ici t)).congr
    (fun u hu => (poleScreen_twistFun_leg j (ht.trans hu)).2) (poleScreen_twistFun_leg j ht).2
  rw [(uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivWithinAt h]
  ring

/-! ### The map -/

/-- The weight of the framing of a leg along its direction. -/
def frameRatio (j : Fin 4) : ℝ :=
  ⟪spaceEquiv (rayDir j), spaceEquiv (faceFraming j)⟫ / ‖spaceEquiv (rayDir j)‖ ^ 2

/-- **The framings stay towards the viewer** for a large rate. -/
theorem eventually_framed (hK : 1 ≤ K) (j : Fin 4) :
    ∀ᶠ L in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      (poleChart above i K (fderiv ℝ (twistFun above i K L) (leg j t) (legFraming j t))).2 =
          c • (poleChart above i K (fderiv ℝ (twistFun above i K L) (leg j t)
            (deriv (leg j) t))).2 →
        0 < (poleChart above i K (fderiv ℝ (twistFun above i K L) (leg j t) (legFraming j t))).1 -
          c * (poleChart above i K (fderiv ℝ (twistFun above i K L) (leg j t)
            (deriv (leg j) t))).1 := by
  set sυ := side j * outward (isUpper j) with hsυ
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (poleChart above i K (twistTurn above i K q.1
    (q.2 • faceFraming j - sυ • rayDir j))).2 with hA
  set B : ℝ × ℝ → ℝ × ℝ := fun q => (q.2 * frameRatio j - sυ) •
    (poleChart above i K (deriv (twistTurn above i K) q.1 (rayDir j))).2 with hB
  have hN := contDiff_twistTurn (above := above) (i := i) (K := K)
  have hcN : Continuous (twistTurn above i K) := hN.continuous
  have hcN' : Continuous (deriv (twistTurn above i K)) :=
    (contDiff_infty_iff_deriv.1 hN).2.continuous
  have hcA : Continuous A := continuous_snd.comp ((poleChart above i K).continuous.comp
    ((hcN.comp continuous_fst).clm_apply (by fun_prop)))
  have hcB : Continuous B := ((continuous_snd.mul continuous_const).sub continuous_const).smul
    (continuous_snd.comp ((poleChart above i K).continuous.comp
      ((hcN'.comp continuous_fst).clm_apply continuous_const)))
  filter_upwards [eventually_add_smul_ne_zero ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))) hcA.continuousOn hcB.continuousOn
    (fun q hq => framePath_ne_zero above i hK j (twistStage_mem q.1) hq.2),
    eventually_gt_atTop (0 : ℝ)] with L hne hL t ht c hc
  rcases le_or_gt (legDistance t) (3 / 10) with h | h
  · -- in the ball where the map is linear
    have hn := norm_leg_lt j ht.1 h
    have hd : fderiv ℝ (twistFun above i K L) (leg j t) =
        Real.exp (-L) • twistMap above i K 0 := by
      refine HasFDerivAt.fderiv ?_
      refine ((Real.exp (-L) • twistMap above i K 0).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [(spaceEquiv.continuous.norm.tendsto (leg j t)).eventually
        (Iio_mem_nhds hn)] with y hy
      rw [twistFun_apply, twistProfile_of_le (le_of_lt hy), twistTurn_zero]
      simp
    simp only [hd, smul_apply, map_smul, poleChart_twistMap, sub_zero, one_smul, zero_smul,
      add_zero, smul_eq_mul, couponChart_apply, Prod.smul_mk,
      Prod.mk.injEq] at hc ⊢
    have hE := Real.exp_pos (-L)
    have hi : outward i ≠ 0 := by cases i <;> simp [outward]
    have := leg_framed j (c := c) ht.1
      (mul_left_cancel₀ (mul_ne_zero hE.ne' hi) (by linear_combination hc.1))
      (mul_left_cancel₀ (mul_ne_zero hE.ne' hi) (by linear_combination hc.2))
    have := mul_pos hE this
    linear_combination this
  -- beyond, on the ray
  set ζ := legDistance t with hζ
  have ht₀ : 0 < t := by
    by_contra h'
    simp only [hζ, legDistance] at h
    linarith
  have hray : leg j t = ζ • rayDir j := leg_eq_ray j ht.1 (by linarith)
  have hder : deriv (leg j) t = (17 / 60 : ℝ) • rayDir j := by
    have hev : leg j =ᶠ[𝓝 t] fun u => legDistance u • rayDir j := by
      filter_upwards [eventually_gt_nhds ht₀,
        (hasDerivAt_legDistance t).continuousAt.eventually (eventually_gt_nhds
          (show 1 / 4 < legDistance t by linarith))] with u hu hu'
      exact leg_eq_ray j hu.le hu'.le
    rw [hev.deriv_eq]
    exact ((hasDerivAt_legDistance t).smul_const _).deriv
  have hfr : legFraming j t = faceFraming j := by
    rw [legFraming, blend_eq_one (by rw [abs_height ht.1]; exact h.le)]
    simp [faceFraming]
  set e : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with he
  have hnorm : ‖e (leg j t)‖ = ζ * Real.sqrt 2 := by
    rw [hray, map_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact congrArg _ (norm_rayDir j)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hne0 : e (leg j t) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; positivity)
  set σ := twistProfile ‖e (leg j t)‖ with hσ
  set γ := deriv twistProfile ‖e (leg j t)‖ * ‖e (leg j t)‖ with hγdef
  have hγ : 0 ≤ γ := mul_nonneg monotone_twistProfile.deriv_nonneg (norm_nonneg _)
  -- the differential at the framing and at the direction
  set E := Real.exp (L * (σ - 1)) with hEdef
  have hd : ∀ w, fderiv ℝ (twistFun above i K L) (leg j t) w = E •
      (twistTurn above i K σ w + (deriv twistProfile ‖e (leg j t)‖ / ‖e (leg j t)‖ *
        ⟪e (leg j t), e w⟫) • (L • twistTurn above i K σ (leg j t) +
          deriv (twistTurn above i K) σ (leg j t))) := fun w => by
    rw [twistFun, (hasFDerivAt_slowLinear (hN.differentiable (by simp))
      (hasFDerivAt_profile_norm (contDiff_twistProfile.differentiable (by simp)) hne0)).fderiv]
    rfl
  have hw : ∀ w, fderiv ℝ (twistFun above i K L) (leg j t) w = E •
      (twistTurn above i K σ w +
        (γ * (⟪e (rayDir j), e w⟫ / ‖e (rayDir j)‖ ^ 2)) •
          (L • twistTurn above i K σ (rayDir j) +
            deriv (twistTurn above i K) σ (rayDir j))) := fun w => by
    have hn' : ‖e (rayDir j)‖ = Real.sqrt 2 := norm_rayDir j
    have hcoef : deriv twistProfile ‖e (leg j t)‖ / ‖e (leg j t)‖ *
        (ζ * ⟪e (rayDir j), e w⟫) * ζ =
          γ * (⟪e (rayDir j), e w⟫ / ‖e (rayDir j)‖ ^ 2) := by
      have hζ0 : ζ ≠ 0 := by linarith
      rw [hγdef, hn', hnorm]
      field_simp
    have hx : ∀ F : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, F (leg j t) = ζ • F (rayDir j) := fun F => by
      rw [hray, map_smul]
    have hin : ⟪e (leg j t), e w⟫ = ζ * ⟪e (rayDir j), e w⟫ := by
      rw [hray, map_smul, real_inner_smul_left]
    rw [hd, ← hcoef, hin, hx (twistTurn above i K σ), hx (deriv (twistTurn above i K) σ)]
    simp only [smul_add, smul_smul]
    module
  have hv : fderiv ℝ (twistFun above i K L) (leg j t) (rayDir j) = E •
      ((1 + γ * L) • twistTurn above i K σ (rayDir j) +
        γ • deriv (twistTurn above i K) σ (rayDir j)) := by
    have hne' : ‖e (rayDir j)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((norm_rayDir j).trans_ne hs2.ne')
    rw [hw, real_inner_self_eq_norm_sq, div_self hne']
    module
  have hf : fderiv ℝ (twistFun above i K L) (leg j t) (faceFraming j) = E •
      (twistTurn above i K σ (faceFraming j) + (γ * frameRatio j) •
        (L • twistTurn above i K σ (rayDir j) + deriv (twistTurn above i K) σ (rayDir j))) :=
    hw _
  rw [hfr, hder, map_smul] at hc ⊢
  rw [hf, hv] at hc ⊢
  set c' := c * (17 / 60 : ℝ) with hc'
  have hDf : (faceFraming j).1 - (faceFraming j).2.1 = 1 := by
    fin_cases j <;> simp [faceFraming, vertex, firstVertex, lastVertex] <;> norm_num
  have hDv : (rayDir j).1 - (rayDir j).2.1 = sυ := by
    rw [hsυ]
    fin_cases j <;> simp [rayDir, isUpper, side, outward]
  simp only [map_add, map_smul, poleChart_twistTurn, deriv_twistTurn_apply] at hc ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul, poleChart_apply, couponChart_apply, hDf, hDv, sub_self, mul_zero,
    add_zero] at hc ⊢
  set τ := twistStage σ
  set κ := c' * (1 + γ * L) - γ * frameRatio j * L with hκ
  by_contra hle
  have hEpos : 0 < E := Real.exp_pos _
  have hκs : 1 ≤ κ * sυ := by
    have h1 : E * (1 - κ * sυ) ≤ 0 := by
      rw [not_lt] at hle
      rw [hκ, hc']
      linear_combination hle
    nlinarith
  have hsq : sυ * sυ = 1 := by
    rw [hsυ]
    fin_cases j <;> simp [isUpper, side, outward]
  have h1γ : 0 < 1 + γ * L := by positivity
  set ρ := 1 / (κ * sυ) with hρ
  have hρm : ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [hρ, div_le_one (by linarith)]; linarith⟩
  have hρκ : ρ * κ = sυ := by
    rw [hρ, one_div, inv_mul_eq_iff_eq_mul₀ (by linarith), mul_assoc, hsq, mul_one]
  have hεm : γ / (1 + γ * L) ∈ Icc (0 : ℝ) (1 / L) :=
    ⟨div_nonneg hγ h1γ.le, by rw [div_le_div_iff₀ h1γ hL]; linarith⟩
  refine hne (σ, ρ) ⟨twistProfile_mem _, hρm⟩ _ hεm ?_
  simp only [hA, hB, map_sub, map_smul, poleChart_twistTurn, deriv_twistTurn_apply]
  simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, poleChart_apply, couponChart_apply]
  refine smul_right_injective (ℝ × ℝ) (mul_pos hEpos h1γ).ne' ?_
  simp only [smul_zero]
  rw [← hρκ, hκ, hc']
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (ρ * (1 + γ * L)) • hc

/-- **The turning exists**, for every stagger at least one and every size. -/
theorem exists_crossingTwist (above i : Bool) {K : ℝ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 < r) :
    ∃ lam, 0 < lam ∧ ∃ R : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ,
      IsCrossingTwist above i K r lam R := by
  obtain ⟨C, hC⟩ := exists_slowLinear
    (e := (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    contDiff_twistTurn (fun σ _ => twistMap_det_pos above i hK (twistStage_mem σ))
    spaceEquiv.injective contDiff_twistProfile monotone_twistProfile (r₁ := 17 / 40)
    (r₂ := 89 / 200) (by norm_num) (fun _ => twistProfile_of_le) (fun _ => twistProfile_of_ge)
  -- the turned part is small
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (89 / 200)).image
      spaceEquiv.symm.continuous)).exists_bound_of_continuousOn
    (f := fun q : ℝ × (ℝ × ℝ × ℝ) => twistTurn above i K q.1 q.2)
    (((contDiff_twistTurn.continuous.comp continuous_fst).clm_apply
      continuous_snd).continuousOn)
  have hsmall : ∀ᶠ L in atTop, Real.exp (-(L / 2)) * max M 1 < r := by
    have h : Tendsto (fun L : ℝ => Real.exp (-(L / 2)) * max M 1) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))).mul_const (max M 1)
    exact h.eventually_lt_const hr
  have h₁ : ∀ j, ∀ᶠ L in atTop, isBent above i j = false → ∀ ζ ∈ Icc (1 / 20 : ℝ) (1 / 3),
      0 < deriv (legHeight above i K j) ζ + L * (deriv legProfile ζ * legHeight above i K j ζ) :=
    fun j => eventually_imp_distrib_left.2 (eventually_straight hK)
  have h₂ : ∀ j, ∀ᶠ L in atTop, isBent above i j = true → _ :=
    fun j => eventually_imp_distrib_left.2 (eventually_bent (above := above) (i := i) hK (j := j))
  have h₃ : ∀ q : Fin 4 × Fin 4, ∀ᶠ L in atTop, isBent above i q.1 = true ∧ q.2 ≠ q.1 → _ :=
    fun q => eventually_imp_distrib_left.2
      fun h => eventually_outside (above := above) (i := i) hK h.1 h.2
  obtain ⟨L, hLC, hL0, hLr, hs, hb, ho, hf⟩ := ((eventually_ge_atTop C).and
    ((eventually_ge_atTop (0 : ℝ)).and (hsmall.and ((eventually_all.2 h₁).and
      ((eventually_all.2 h₂).and ((eventually_all.2 h₃).and (eventually_all.2
        fun j => eventually_framed (above := above) (i := i) hK j))))))).exists
  obtain ⟨R, hR, hdet⟩ := hC L hLC
  have hR' : (⇑R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = twistFun above i K L := hR
  have hcd : ContDiff ℝ ∞ (twistFun above i K L) := hR' ▸ R.contMDiff.contDiff
  have hball : ∀ x, twistProfile ‖spaceEquiv x‖ < 1 →
      x ∈ spaceEquiv.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (89 / 200) :=
    fun x hx => ⟨spaceEquiv x, by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun h => hx.ne (twistProfile_of_ge h.le), by simp⟩
  have hnorm : ∀ x, twistProfile ‖spaceEquiv x‖ < 1 / 2 → ‖twistFun above i K L x‖ < r := by
    intro x hx
    rw [twistFun_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine lt_of_le_of_lt (mul_le_mul (Real.exp_le_exp.2 ?_)
      ((hM (_, x) ⟨twistProfile_mem _, hball x (by linarith)⟩).trans (le_max_left M 1))
      (norm_nonneg _) (Real.exp_pos _).le) hLr
    nlinarith
  have hdist : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → legDistance t ∈ Icc (1 / 20 : ℝ) (1 / 3) :=
    fun {t} ht => by simp only [legDistance, mem_Icc]; constructor <;> linarith [ht.1, ht.2]
  have hE : ∀ ζ, 0 < Real.exp (L * (legProfile ζ - 1)) := fun ζ => Real.exp_pos _
  have hsq : ∀ x : Bool, ∀ y : ℝ, outward x * (outward x * y) = y := fun x y => by
    cases x <;> simp [outward]
  have hsplit : ∀ ζ, Real.exp (L * (legProfile ζ - 1)) =
      Real.exp (-L) * Real.exp (L * legProfile ζ) := fun ζ => by
    rw [← Real.exp_add]
    ring_nf
  refine ⟨Real.exp (-L), Real.exp_pos _, R, hR'.symm ▸ ?_⟩
  refine ⟨hcd, hdet, ⟨_, (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (89 / 200)).image
    spaceEquiv.symm.continuous, ?_, fun x hx => ?_⟩, fun x hx => ?_,
    fun x hx => poleChart_twistFun_of_le hx, fun j hj t ht => ?_, fun j hj => ?_, ?_, ?_,
    fun j => hf j⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_openTetrahedron_of_norm (by simpa using hy)
  · refine twistFun_of_le (le_of_not_gt fun h => hx ⟨spaceEquiv x, ?_, by simp⟩)
    rw [mem_closedBall_zero_iff]
    exact h.le
  · exact ⟨_, Real.exp_pos _, twistFun_radial (not_lt.1 fun h => (hnorm x h).not_ge hx)⟩
  · have hζ := hdist ht
    constructor
    · rw [(poleScreen_twistFun_leg j ht.1).2, hsq]
      exact mul_pos (hE _) (legHeight_pos hK hj (by linarith [hζ.1]))
    · rw [deriv_screen_leg hcd j ht.1, hsq]
      exact mul_pos (by norm_num) (mul_pos (hE _) (hs j hj _ hζ))
  · obtain ⟨T, hT, hTp, hup, hdown, hT0, hT2, hfar⟩ := hb j hj
    set t₀ := (T - 1 / 20) * (60 / 17) with ht₀def
    have hTt : legDistance t₀ = T := by
      simp only [legDistance, ht₀def]
      ring
    have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by
      rw [ht₀def]
      constructor <;> linarith [hT.1, hT.2]
    have hlt : ∀ {t}, legDistance t < T ↔ t < t₀ := fun {t} => by
      rw [← hTt]
      simp only [legDistance]
      constructor <;> intro h <;> linarith
    have hgt : ∀ {t}, T < legDistance t ↔ t₀ < t := fun {t} => by
      rw [← hTt]
      simp only [legDistance]
      constructor <;> intro h <;> linarith
    refine ⟨t₀, ht₀, hnorm _ ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_,
      fun t ht t' ht' e => ?_⟩
    · rw [twistProfile_leg j ht₀.1.le, hTt]
      exact hTp
    · rw [(poleScreen_twistFun_leg j ht₀.1.le).2, hsq, hTt]
      have hd := fun ζ => hasDerivAt_shrunk contDiff_legProfile
        (contDiff_legHeight above i K j) L ζ
      have hm : StrictMonoOn (fun ζ => Real.exp (L * (legProfile ζ - 1)) *
          legHeight above i K j ζ) (Icc (1 / 4) T) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun ζ _ => (hd ζ).continuousAt.continuousWithinAt) fun ζ hζ => by
            rw [interior_Icc] at hζ
            rw [(hd ζ).deriv]
            exact mul_pos (hE _) (hup ζ ⟨by linarith [hζ.1], hζ.2⟩)
      refine le_of_eq_of_le ?_ (hm.monotoneOn (left_mem_Icc.2 (by linarith [hT.1]))
        (right_mem_Icc.2 (by linarith [hT.1])) (by linarith [hT.1]))
      simp only [legHeight_of_le j (show (1 / 4 : ℝ) ≤ 3 / 10 by norm_num),
        legProfile_of_le (show (1 / 4 : ℝ) ≤ 3 / 10 by norm_num)]
      ring_nf
    · rw [deriv_screen_leg hcd j ht.1, hsq]
      exact mul_pos (by norm_num) (mul_pos (hE _)
        (hup _ ⟨le_legDistance ht.1, hlt.2 ht.2⟩))
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht.1.le, ht.2⟩
      rw [deriv_screen_leg hcd j ht'.1, hsq]
      exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (hE _)
        (hdown _ ⟨hgt.2 ht.1, (hdist ht').2⟩))
    · rw [deriv_screen_leg hcd j ht₀.1.le, hTt, hT0]
      simp
    · have hev : deriv (fun t => (poleScreen above i K (twistFun above i K L (leg j t))).2)
          =ᶠ[𝓝 t₀] fun t => outward (twistCorner i j).1 * (17 / 60 *
            (Real.exp (L * (legProfile (legDistance t) - 1)) *
            (deriv (legHeight above i K j) (legDistance t) + L * (deriv legProfile (legDistance t) *
              legHeight above i K j (legDistance t))))) := by
        filter_upwards [eventually_gt_nhds ht₀.1] with t ht using deriv_screen_leg hcd j ht.le
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
      have hG : HasDerivAt (fun ζ => deriv (legHeight above i K j) ζ +
          L * (deriv legProfile ζ * legHeight above i K j ζ)) _ T :=
        (((contDiff_infty_iff_deriv.1 (contDiff_legHeight above i K j)).2.add
          (contDiff_const.mul ((contDiff_infty_iff_deriv.1 contDiff_legProfile).2.mul
            (contDiff_legHeight above i K j)))).differentiable (by simp) T).hasDerivAt
      have hX : HasDerivAt (fun ζ => Real.exp (L * (legProfile ζ - 1)) *
          (deriv (legHeight above i K j) ζ +
            L * (deriv legProfile ζ * legHeight above i K j ζ))) _ T :=
        (((((contDiff_legProfile.differentiable (by simp) T).hasDerivAt).sub_const 1).const_mul
          L).exp).mul hG
      rw [← hTt] at hX
      have hY := ((hX.comp t₀ (hasDerivAt_legDistance t₀)).const_mul (17 / 60 : ℝ)).const_mul
        (outward (twistCorner i j).1)
      simp only [Function.comp_def] at hY
      rw [hY.deriv]
      rw [hTt, hT0, mul_zero, zero_add]
      refine mul_ne_zero (by cases (twistCorner i j).1 <;> simp [outward])
        (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (hE T).ne' hT2.ne) (by norm_num)))
    · have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2.le⟩
      have ht2 : t' ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht'.1.le, ht'.2⟩
      rw [(poleScreen_twistFun_leg j ht1.1).2, (poleScreen_twistFun_leg j ht2.1).2] at e
      rw [(poleScreen_twistFun_leg j ht1.1).1, (poleScreen_twistFun_leg j ht2.1).1, hsq, hsq,
        hsplit, hsplit, mul_assoc, mul_assoc]
      refine mul_lt_mul_of_pos_left (hfar _ ⟨le_legDistance ht1.1, hlt.2 ht.2⟩ _
        ⟨hgt.2 ht'.1, (hdist ht2).2⟩ ?_) (Real.exp_pos _)
      have e' := mul_left_cancel₀ (by cases (twistCorner i j).1 <;> simp [outward]) e
      rw [hsplit, hsplit, mul_assoc, mul_assoc] at e'
      exact mul_left_cancel₀ (Real.exp_pos _).ne' e'
  · intro hai j j' hT hj hj' t ht t' ht'
    rw [(poleScreen_twistFun_leg j ht.1).1, (poleScreen_twistFun_leg j' ht'.1).1, hj, hj']
    have hnn : ∀ k, 0 ≤ (legEnd above i K k).1 := fun k => by
      cases hk : isStrand above i k
      · rw [((legEnd_cases above i hK k).1 hk).1, hai]
        simp [outward]
      · rw [((legEnd_cases above i hK k).2 hk).1]
    have hacross : ∀ k, ∀ {ζ : ℝ}, 1 / 20 ≤ ζ → 0 ≤ legAcross above i K k ζ ∧
        (0 < (legEnd above i K k).1 → 0 < legAcross above i K k ζ) := fun k {ζ} hζ => by
      obtain ⟨h₀, h₁⟩ := twistStage_mem (legProfile ζ)
      have hs := (legSpread_spec (isUpper k) hζ).1
      simp only [legAcross, show legStage ζ = twistStage (legProfile ζ) from rfl]
      refine ⟨add_nonneg (mul_nonneg (by linarith) hs.le)
        (mul_nonneg h₀ (mul_nonneg (by linarith) (hnn k))), fun hp => ?_⟩
      rcases h₀.eq_or_lt with h | h
      · rw [← h]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hs.le)
          (mul_pos h (mul_pos (by linarith) hp))
    have hone : isStrand above i j = false ∨ isStrand above i j' = false := by
      simp only [isStrand, hT, hj, hj']
      cases above <;> cases (twistCorner i j').1 <;> simp
    have hpos : 0 < legAcross above i K j (legDistance t) ∨
        0 < legAcross above i K j' (legDistance t') := by
      rcases hone with h | h
      · refine Or.inl ((hacross j (hdist ht).1).2 ?_)
        rw [((legEnd_cases above i hK j).1 h).1, hai]
        simp [outward]
      · refine Or.inr ((hacross j' (hdist ht').1).2 ?_)
        rw [((legEnd_cases above i hK j').1 h).1, hai]
        simp [outward]
    have a₁ := mul_nonneg (hE (legDistance t)).le (hacross j (hdist ht).1).1
    have a₂ := mul_nonneg (hE (legDistance t')).le (hacross j' (hdist ht').1).1
    simp only [outward, Bool.false_eq_true, if_false, if_true]
    rcases hpos with h | h
    · linarith [mul_pos (hE (legDistance t)) h]
    · linarith [mul_pos (hE (legDistance t')) h]
  · intro j j' hj hne t ht t' ht' e
    rw [(poleScreen_twistFun_leg j ht.1).2, (poleScreen_twistFun_leg j' ht'.1).2] at e
    rw [(poleScreen_twistFun_leg j ht.1).1, (poleScreen_twistFun_leg j' ht'.1).1, hsq, hsplit,
      hsplit]
    have h := ho (j, j') ⟨hj, hne⟩ _ (hdist ht) _ (hdist ht') (by
      rw [hsplit, hsplit] at e
      refine mul_left_cancel₀ (Real.exp_pos (-L)).ne' ?_
      linear_combination e)
    nlinarith [mul_lt_mul_of_pos_left h (Real.exp_pos (-L))]

end FieldTheoryResults.Orbifold

end

/-
The gauge of a half ball with vertical sides at the equator, and the reversal of its radius.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# A gauge of the half space with vertical level sets near the boundary

The gauge `q` of `ℝ² × ℝ` is homogeneous of degree one, comparable with the norm and equal to the
norm of the horizontal part where the height is small compared with it. Reversal of the radius
with respect to `q`, `v ↦ ((1 - q v) / q v) v`, is a smooth involution of the punctured unit ball
of `q`; it restricts to the half space, keeps the vertical lines near the boundary, and reverses
orientation.

## Main definitions

* `Canon.BoundaryJoin.gauge`, `Canon.BoundaryJoin.flip`;
* `Canon.BoundaryJoin.flipHalf`: the reversal of the radius in the half space.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed half space, as the product of the plane and the half line. -/
abbrev Half : Type := Plane × EuclideanHalfSpace 1

/-- The squared euclidean length in `ℝ² × ℝ`. -/
def sqLen (v : Plane × ℝ) : ℝ := ‖v.1‖ ^ 2 + v.2 ^ 2

/-- The squared length of a non-zero vector is positive. -/
theorem sqLen_pos {v : Plane × ℝ} (hv : v ≠ 0) : 0 < sqLen v := by
  rcases eq_or_ne v.1 0 with h | h
  · have : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    have := sq_pos_of_ne_zero this
    rw [sqLen, h, norm_zero]
    linarith
  · have := sq_pos_of_pos (norm_pos_iff.2 h)
    rw [sqLen]
    linarith [sq_nonneg v.2]

/-- The gauge: `√(‖h‖² + T t²)`, where `T` rises from `0` to `1` with the squared sine of the
latitude. -/
def gauge (v : Plane × ℝ) : ℝ :=
  √(‖v.1‖ ^ 2 + Real.smoothTransition (10 * (v.2 ^ 2 / sqLen v) - 2) * v.2 ^ 2)

/-- The gauge is non-negative. -/
theorem gauge_nonneg (v : Plane × ℝ) : 0 ≤ gauge v := Real.sqrt_nonneg _

/-- The gauge vanishes at the origin. -/
@[simp] theorem gauge_zero : gauge 0 = 0 := by simp [gauge]

/-- The gauge is at most the length. -/
theorem gauge_le (v : Plane × ℝ) : gauge v ≤ √(sqLen v) :=
  Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _)
    (Real.smoothTransition.le_one _)))

/-- Where the height is at most half the horizontal length the gauge is the horizontal length. -/
theorem gauge_of_flat {v : Plane × ℝ} (h : |v.2| ≤ ‖v.1‖ / 2) : gauge v = ‖v.1‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hs := sqLen_pos hv
  have h2 : v.2 ^ 2 ≤ ‖v.1‖ ^ 2 / 4 := by
    have := mul_self_le_mul_self (abs_nonneg v.2) h
    rw [abs_mul_abs_self] at this
    nlinarith
  have h3 : 10 * (v.2 ^ 2 / sqLen v) - 2 ≤ 0 := by
    rw [sub_nonpos, ← mul_div_assoc, div_le_iff₀ hs, sqLen]
    nlinarith
  rw [gauge, Real.smoothTransition.zero_of_nonpos h3, zero_mul, add_zero,
    Real.sqrt_sq (norm_nonneg _)]

/-- Where the horizontal part is small compared with the height the gauge is the length. -/
theorem gauge_of_steep {v : Plane × ℝ} (h : ‖v.1‖ ≤ |v.2|) : gauge v = √(sqLen v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [sqLen]
  have hs := sqLen_pos hv
  have h2 : ‖v.1‖ ^ 2 ≤ v.2 ^ 2 := by
    rw [← sq_abs v.2]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : 1 ≤ 10 * (v.2 ^ 2 / sqLen v) - 2 := by
    rw [le_sub_iff_add_le, ← mul_div_assoc, le_div_iff₀ hs, sqLen]
    nlinarith
  rw [gauge, Real.smoothTransition.one_of_one_le h3, one_mul, sqLen]

/-- The gauge is at least a quarter of the length. -/
theorem sqrt_sqLen_le (v : Plane × ℝ) : √(sqLen v) ≤ 4 * gauge v := by
  rcases le_or_gt ‖v.1‖ |v.2| with h | h
  · rw [gauge_of_steep h]
    linarith [Real.sqrt_nonneg (sqLen v)]
  · have hn : ‖v.1‖ ≤ gauge v :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
        (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)))
    have h2 : v.2 ^ 2 ≤ ‖v.1‖ ^ 2 := by
      rw [← sq_abs v.2]
      exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
    refine (Real.sqrt_le_iff.2 ⟨by linarith [norm_nonneg v.1], ?_⟩ : √(sqLen v) ≤ 4 * gauge v)
    rw [sqLen]
    nlinarith [norm_nonneg v.1]

/-- The gauge is positive away from the origin. -/
theorem gauge_pos {v : Plane × ℝ} (hv : v ≠ 0) : 0 < gauge v := by
  linarith [sqrt_sqLen_le v, Real.sqrt_pos.2 (sqLen_pos hv)]

/-- The gauge is positively homogeneous. -/
theorem gauge_smul {c : ℝ} (hc : 0 ≤ c) (v : Plane × ℝ) : gauge (c • v) = c * gauge v := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hr : (c • v).2 ^ 2 / sqLen (c • v) = v.2 ^ 2 / sqLen v := by
    simp only [sqLen, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc.le,
      smul_eq_mul, mul_pow, ← mul_add]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  rw [gauge, hr, gauge, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc.le,
    smul_eq_mul, mul_pow, mul_pow, mul_left_comm _ (c ^ 2), ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- The gauge does not see the sign of the height. -/
theorem gauge_reflect (v : Plane × ℝ) : gauge (v.1, -v.2) = gauge v := by
  simp [gauge, sqLen]

/-- The gauge is smooth away from the origin. -/
theorem contDiffAt_gauge {v : Plane × ℝ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ gauge v := by
  have hn : ContDiff ℝ ∞ fun w : Plane × ℝ => ‖w.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  have ht : ContDiff ℝ ∞ fun w : Plane × ℝ => w.2 ^ 2 := contDiff_snd.pow 2
  have hq := gauge_pos hv
  refine ContDiffAt.sqrt ?_ (Real.sqrt_pos.1 hq).ne'
  exact hn.contDiffAt.add ((Real.smoothTransition.contDiff.contDiffAt.comp v
    ((contDiffAt_const.mul (ht.contDiffAt.div (hn.add ht).contDiffAt
      (sqLen_pos hv).ne')).sub contDiffAt_const)).mul ht.contDiffAt)

/-- The gauge is continuous everywhere. -/
theorem continuous_gauge : Continuous gauge := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · have hc : Tendsto (fun w : Plane × ℝ => √(sqLen w)) (𝓝 0) (𝓝 0) :=
      (Real.continuous_sqrt.comp ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2) :
        Continuous sqLen)).tendsto' _ _ (by simp)
    rw [ContinuousAt, gauge_zero]
    exact squeeze_zero gauge_nonneg gauge_le hc
  · exact (contDiffAt_gauge hv).continuousAt

/-- The punctured unit ball of the gauge. -/
def puncturedGaugeBall : Set (Plane × ℝ) := {v | v ≠ 0 ∧ gauge v < 1}

/-- The punctured unit ball of the gauge is open. -/
theorem isOpen_puncturedGaugeBall : IsOpen puncturedGaugeBall :=
  isOpen_ne.inter (isOpen_lt continuous_gauge continuous_const)

/-- Reversal of the radius with respect to the gauge. -/
def flip (v : Plane × ℝ) : Plane × ℝ := ((1 - gauge v) / gauge v) • v

/-- The factor by which the reversal of the radius scales is positive on the punctured ball. -/
theorem flip_factor_pos {v : Plane × ℝ} (hv : v ∈ puncturedGaugeBall) :
    0 < (1 - gauge v) / gauge v :=
  div_pos (sub_pos.2 hv.2) (gauge_pos hv.1)

/-- The radius `r` becomes `1 - r`. -/
theorem gauge_flip {v : Plane × ℝ} (hv : v ∈ puncturedGaugeBall) :
    gauge (flip v) = 1 - gauge v := by
  rw [flip, gauge_smul (flip_factor_pos hv).le, div_mul_cancel₀ _ (gauge_pos hv.1).ne']

/-- The reversal of the radius maps the punctured ball into itself. -/
theorem flip_mem {v : Plane × ℝ} (hv : v ∈ puncturedGaugeBall) :
    flip v ∈ puncturedGaugeBall := by
  refine ⟨fun h => ?_, by rw [gauge_flip hv]; linarith [gauge_pos hv.1]⟩
  have := gauge_flip hv
  rw [h, gauge_zero] at this
  linarith [hv.2]

/-- The reversal of the radius is an involution of the punctured ball. -/
theorem flip_flip {v : Plane × ℝ} (hv : v ∈ puncturedGaugeBall) : flip (flip v) = v := by
  have h1 := gauge_pos hv.1
  have h2 : 1 - gauge v ≠ 0 := (sub_pos.2 hv.2).ne'
  conv_lhs => rw [flip, gauge_flip hv, flip, smul_smul, sub_sub_cancel]
  rw [div_mul_div_cancel₀ h2, div_self h1.ne', one_smul]

/-- The reversal of the radius is smooth on the punctured ball. -/
theorem contDiffOn_flip : ContDiffOn ℝ ∞ flip puncturedGaugeBall := fun _ hv =>
  (((contDiffAt_const.sub (contDiffAt_gauge hv.1)).div (contDiffAt_gauge hv.1)
    (gauge_pos hv.1).ne').smul contDiffAt_id).contDiffWithinAt

/-! ### The half space -/

/-- A point of the half space in `ℝ² × ℝ`. -/
def toSpace (p : Half) : Plane × ℝ := (p.1, halfLineCoord p.2)

/-- The inclusion of the half space in space is injective. -/
theorem toSpace_injective : Injective toSpace := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext h₁ (halfLineCoord_injective h₂)

/-- Only the origin of the half space goes to the origin of space. -/
theorem toSpace_eq_zero {p : Half} : toSpace p = 0 ↔ p = 0 :=
  toSpace_injective.eq_iff' (Prod.ext rfl halfLineCoord_zero)

/-- The inclusion of the half space in space is smooth. -/
theorem contMDiff_toSpace :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, Plane × ℝ) ∞ toSpace :=
  contMDiff_fst.prodMk_space (contMDiff_halfLineCoord.comp contMDiff_snd)

/-- The inclusion of the half space in space is continuous. -/
theorem continuous_toSpace : Continuous toSpace :=
  continuous_fst.prodMk (continuous_halfLineCoord.comp continuous_snd)

/-- The punctured unit half ball of the gauge. -/
def puncturedHalfBall : Set Half := toSpace ⁻¹' puncturedGaugeBall

/-- The punctured half ball is open. -/
theorem isOpen_puncturedHalfBall : IsOpen puncturedHalfBall :=
  isOpen_puncturedGaugeBall.preimage continuous_toSpace

/-- Reversal of the radius in the half space. -/
def flipHalf (p : Half) : Half := ((flip (toSpace p)).1, halfLineMk (flip (toSpace p)).2)

/-- The reversal of the radius keeps the height non-negative on the half ball. -/
theorem snd_flip_nonneg {p : Half} (hp : p ∈ puncturedHalfBall) : 0 ≤ (flip (toSpace p)).2 :=
  mul_nonneg (flip_factor_pos hp).le (halfLineCoord_nonneg _)

/-- The reversal in the half space is the restriction of the one in space. -/
theorem toSpace_flipHalf {p : Half} (hp : p ∈ puncturedHalfBall) :
    toSpace (flipHalf p) = flip (toSpace p) :=
  Prod.ext rfl (max_eq_left (snd_flip_nonneg hp))

/-- The reversal maps the punctured half ball into itself. -/
theorem flipHalf_mem {p : Half} (hp : p ∈ puncturedHalfBall) :
    flipHalf p ∈ puncturedHalfBall := by
  show toSpace (flipHalf p) ∈ puncturedGaugeBall
  rw [toSpace_flipHalf hp]
  exact flip_mem hp

/-- The reversal is an involution of the punctured half ball. -/
theorem flipHalf_flipHalf {p : Half} (hp : p ∈ puncturedHalfBall) :
    flipHalf (flipHalf p) = p :=
  toSpace_injective (by rw [toSpace_flipHalf (flipHalf_mem hp), toSpace_flipHalf hp, flip_flip hp])

/-- The reversal is smooth on the punctured half ball. -/
theorem contMDiffOn_flipHalf :
    ContMDiffOn ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ flipHalf puncturedHalfBall := by
  have h : ContMDiffOn ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, Plane × ℝ) ∞ (flip ∘ toSpace) puncturedHalfBall :=
    contDiffOn_flip.contMDiffOn.comp contMDiff_toSpace.contMDiffOn subset_rfl
  exact ((contDiff_fst.contMDiff).comp_contMDiffOn h).prodMk
    (contMDiffOn_halfLineMk.comp ((contDiff_snd.contMDiff).comp_contMDiffOn h)
      fun p hp => snd_flip_nonneg hp)

/-- Reversal of the radius as a partial diffeomorphism. -/
def flipHalfDiffeo : PartialDiffeomorph ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) Half Half ∞ where
  toFun := flipHalf
  invFun := flipHalf
  source := puncturedHalfBall
  target := puncturedHalfBall
  map_source' _ := flipHalf_mem
  map_target' _ := flipHalf_mem
  left_inv' _ := flipHalf_flipHalf
  right_inv' _ := flipHalf_flipHalf
  open_source := isOpen_puncturedHalfBall
  open_target := isOpen_puncturedHalfBall
  contMDiffOn_toFun := contMDiffOn_flipHalf
  contMDiffOn_invFun := contMDiffOn_flipHalf

/-- The reversal is a local diffeomorphism at each point of the punctured half ball. -/
theorem isLocalDiffeomorphAt_flipHalf {p : Half} (hp : p ∈ puncturedHalfBall) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ flipHalf p :=
  ⟨flipHalfDiffeo, hp, fun _ _ => rfl⟩

/-- The orientation of the half space. -/
def halfOrientation : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) Half :=
  (standardOrientation 2).prod (ManifoldOrientation.halfSpace 1)

/-- The punctured half ball is connected. -/
theorem isPreconnected_puncturedHalfBall : IsPreconnected puncturedHalfBall := by
  set c : Half := (0, halfLineMk (1 / 2))
  have hc : c ∈ puncturedHalfBall := by
    have hs : toSpace c = (0, 1 / 2) := Prod.ext rfl (max_eq_left (by norm_num))
    show toSpace c ∈ puncturedGaugeBall
    have hg : gauge ((0 : Plane), (1 / 2 : ℝ)) = 1 / 2 := by
      rw [gauge_of_steep (by simp), sqLen]
      simp
    exact hs ▸ ⟨fun h => by simpa using congrArg Prod.snd h, by rw [hg]; norm_num⟩
  -- the ball is the image of the vectors of positive radius less than one and the directions
  set S : Set (Plane × ℝ) := {v | gauge v = 1 ∧ 0 ≤ v.2}
  have hS : IsPreconnected S := by
    have hC : IsPreconnected {v : Plane × ℝ | 0 ≤ v.2 ∧ v ≠ 0} := by
      refine isPreconnected_of_forall ((0 : Plane), (1 : ℝ)) fun v hv => ?_
      refine ⟨segment ℝ ((0 : Plane), (1 : ℝ)) v, ?_, left_mem_segment _ _ _,
        right_mem_segment _ _ _, (convex_segment _ _).isPreconnected⟩
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨add_nonneg (mul_nonneg ha zero_le_one) (mul_nonneg hb hv.1), fun h => ?_⟩
      have h₂ := congrArg Prod.snd h
      have h₁ := congrArg Prod.fst h
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, Prod.snd_zero] at h₂
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, Prod.fst_zero,
        smul_eq_zero] at h₁
      have ha0 : a = 0 := by nlinarith [hv.1]
      subst ha0
      rcases h₁ with h₁ | h₁
      · linarith
      · exact hv.2 (Prod.ext h₁ (by simp only [zero_add] at hab h₂; subst hab; simpa using h₂))
    have e : S = (fun v => (gauge v)⁻¹ • v) '' {v : Plane × ℝ | 0 ≤ v.2 ∧ v ≠ 0} := by
      ext v
      constructor
      · rintro ⟨hv, hv'⟩
        exact ⟨v, ⟨hv', fun h => by rw [h, gauge_zero] at hv; exact zero_ne_one hv⟩,
          by simp [hv]⟩
      · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
        exact ⟨by rw [gauge_smul (inv_nonneg.2 (gauge_nonneg w)),
            inv_mul_cancel₀ (gauge_pos hw0).ne'],
          mul_nonneg (inv_nonneg.2 (gauge_nonneg w)) hw⟩
    rw [e]
    exact hC.image _ ((continuous_gauge.continuousOn.inv₀ fun _ hv => (gauge_pos hv.2).ne').smul
      continuousOn_id)
  have e : puncturedHalfBall = (fun z : ℝ × (Plane × ℝ) =>
      ((z.1 • z.2).1, halfLineMk (z.1 • z.2).2)) '' (Ioo 0 1 ×ˢ S) := by
    ext p
    constructor
    · intro hp
      have h := gauge_pos hp.1
      refine ⟨(gauge (toSpace p), (gauge (toSpace p))⁻¹ • toSpace p), ⟨⟨h, hp.2⟩,
        by rw [gauge_smul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne'],
        mul_nonneg (inv_nonneg.2 h.le) (halfLineCoord_nonneg _)⟩, ?_⟩
      simp only [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
      exact Prod.ext rfl (halfLineMk_coord _)
    · rintro ⟨⟨r, v⟩, ⟨hr, hv, hv'⟩, rfl⟩
      have hs : toSpace ((r • v).1, halfLineMk (r • v).2) = r • v :=
        Prod.ext rfl (max_eq_left (mul_nonneg hr.1.le hv'))
      show toSpace _ ∈ puncturedGaugeBall
      rw [hs]
      refine ⟨fun h => ?_, by rw [gauge_smul hr.1.le, hv, mul_one]; exact hr.2⟩
      rcases smul_eq_zero.1 h with h | h
      · exact hr.1.ne' h
      · rw [h, gauge_zero] at hv
        exact zero_ne_one hv
  rw [e]
  exact (isPreconnected_Ioo.prod hS).image _ (Continuous.continuousOn
    ((continuous_fst.comp (continuous_fst.smul continuous_snd)).prodMk
      (continuous_halfLineMk.comp (continuous_snd.comp (continuous_fst.smul continuous_snd)))))

/-- Reversal of the radius in the half space reverses orientation. -/
theorem preservesOrientationAt_flipHalf {p : Half} (hp : p ∈ puncturedHalfBall) :
    PreservesOrientationAt halfOrientation (-halfOrientation) flipHalf p := by
  set c : Half := (0, halfLineMk (1 / 2))
  have hs : toSpace c = (0, 1 / 2) := Prod.ext rfl (max_eq_left (by norm_num))
  have hne : ((0 : Plane), (1 / 2 : ℝ)) ≠ 0 := fun h => by simpa using congrArg Prod.snd h
  have hg : gauge ((0 : Plane), (1 / 2 : ℝ)) = 1 / 2 := by
    rw [gauge_of_steep (by simp), sqLen]
    simp
  have hc : c ∈ puncturedHalfBall := show toSpace c ∈ puncturedGaugeBall from
    hs ▸ ⟨hne, by rw [hg]; norm_num⟩
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_puncturedHalfBall
    (fun q hq => (isLocalDiffeomorphAt_flipHalf hq).contMDiffAt.of_le (by simp))
    (fun q hq => bijective_differential (isLocalDiffeomorphAt_flipHalf hq) (by simp)) hc ?_ hp
  -- the differential at the centre
  set o := (standardOrientation 2).prod ManifoldOrientation.real
  have hto : ∀ q : Half, PreservesOrientationAt halfOrientation o toSpace q := fun q =>
    ((isOrientationPreserving_id _).prodMap isOrientationPreserving_halfLineCoord
      mdifferentiable_id (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))) q
  have hd : ∀ q, MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) toSpace q := fun q =>
    (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd) :
      ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞ toSpace).mdifferentiableAt (by simp)
  have hgr : HasFDerivAt gauge
      (ContinuousLinearMap.snd ℝ Plane ℝ) ((0 : Plane), (1 / 2 : ℝ)) := by
    have he : gauge =ᶠ[𝓝 ((0 : Plane), (1 / 2 : ℝ))] fun v => √(sqLen v) := by
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_snd.abs).mem_nhds
        (by simp : ‖((0 : Plane), (1 / 2 : ℝ)).1‖ < |((0 : Plane), (1 / 2 : ℝ)).2|)] with v hv
      exact gauge_of_steep (le_of_lt hv)
    have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : Plane), (1 / 2 : ℝ)))).norm_sq).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : Plane), (1 / 2 : ℝ)))).pow 2)
    refine HasFDerivAt.congr_of_eventuallyEq ?_ he
    refine (h₁.sqrt (by norm_num)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    simp
  have hg' : gauge ((0 : Plane), (2 : ℝ)⁻¹) = 2⁻¹ := by rw [← one_div]; exact hg
  have hfl : HasFDerivAt flip ((ContinuousLinearMap.id ℝ Plane).prodMap
      (-ContinuousLinearMap.id ℝ ℝ)) ((0 : Plane), (1 / 2 : ℝ)) := by
    have hq : gauge ((0 : Plane), (1 / 2 : ℝ)) ≠ 0 := by rw [hg]; norm_num
    refine (((hgr.const_sub 1).mul ((hasDerivAt_inv hq).comp_hasFDerivAt _ hgr)).smul
      (hasFDerivAt_id _)).congr_fderiv ?_
    rw [hg]
    refine ContinuousLinearMap.ext fun z => Prod.ext ?_ ?_ <;> simp [hg'] <;> norm_num
    ring
  have hsm : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (flip : Plane × ℝ → Plane × ℝ) (0, 1 / 2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hfl.differentiableAt.mdifferentiableAt
  have hflo : PreservesOrientationAt o (-o) flip ((0 : Plane), (1 / 2 : ℝ)) := by
    have hm : IsOrientationPreserving o (-o) (Prod.map id fun t : ℝ => 1 - t) := by
      show IsOrientationPreserving _ (-((standardOrientation 2).prod ManifoldOrientation.real)) _
      rw [ManifoldOrientation.neg_prod_right]
      exact (isOrientationPreserving_id _).prodMap
        (fun t => preservesOrientationAt_line_of_deriv_neg (by simp))
        mdifferentiable_id ((differentiable_id.const_sub 1).mdifferentiable)
    have h := hm ((0 : Plane), (1 / 2 : ℝ))
    have hv : flip ((0 : Plane), (1 / 2 : ℝ)) = (0, 1 - 1 / 2) := by
      simp [flip, hg']
    have hD : differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
          (Prod.map id fun t : ℝ => 1 - t) ((0 : Plane), (1 / 2 : ℝ)) =
        differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) flip ((0 : Plane), (1 / 2 : ℝ)) := by
      unfold differential
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv,
        mfderiv_eq_fderiv, hfl.fderiv]
      exact ((hasFDerivAt_id (0 : Plane)).prodMap ((0 : Plane), (1 / 2 : ℝ))
        ((hasFDerivAt_id (1 / 2 : ℝ)).const_sub 1)).fderiv
    show PreservesOrientation _ _ _
    rw [← hD, hv]
    exact h
  refine PreservesOrientationAt.of_comp_left (g := toSpace) (o'' := -o)
    (preservesOrientationAt_neg_neg_iff.2 (hto _)) ?_ (hd _)
    ((isLocalDiffeomorphAt_flipHalf hc).mdifferentiableAt (by simp))
  refine PreservesOrientationAt.congr ((hs.symm ▸ hflo :
    PreservesOrientationAt o (-o) flip (toSpace c)).comp (hto c) (hs.symm ▸ hsm) (hd c)) ?_
  filter_upwards [isOpen_puncturedHalfBall.mem_nhds hc] with q hq
  exact toSpace_flipHalf hq

end Canon.BoundaryJoin

end

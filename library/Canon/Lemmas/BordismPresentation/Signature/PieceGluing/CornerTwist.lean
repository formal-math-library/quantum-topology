/-
The turn of a corner, undone along the third coordinate.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CornerAngle
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The twist of a corner

A point `(t, p)` of `[0, ∞) × ℂ` keeps its height `t`, and `p` is moved by the corner turn
(`BordismPresentation.Signature.cornerTurn`) where `t ≤ ‖p‖`, by the identity where `‖p‖` is
small against `t`, and in between by a convex combination of the two lifts of angles.  This is a
homeomorphism, and a diffeomorphism away from the origin.

## Main definitions

* `BordismPresentation.Signature.twistPlane t p`: the twist.
* `BordismPresentation.Signature.cornerTwist Y`: the twist on `[0, ∞) × (ℝ × (ℝ × Y))`, with the
  coordinates `(t, (w, (u, y))) ↦ (t, (u', (v', y)))`, `p = u + i w`, `p' = u' + i v'`, so that the
  two real coordinates are exchanged as well.

## Main results

* `twistPlane_of_le`, `twistPlane_turn_nonneg_iff`: its values at small height.
* `isLocalDiffeomorphAt_cornerTwist`: it is a local diffeomorphism off the corner.
-/

open Set Function Filter Topology Real
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

/-! ### The lifts -/

/-- The convex combination of the corner angle and the identity. -/
def twistLift (a θ : ℝ) : ℝ := (1 - a) * cornerAngle θ + a * θ

/-- The combination is a lift of a map of angles. -/
theorem isAngleLift_twistLift (a : ℝ) : IsAngleLift (twistLift a) :=
  isAngleLift_cornerAngle.blend (n := id) (fun _ => rfl) a

/-- The combination has positive derivative. -/
theorem deriv_twistLift_pos {a : ℝ} (ha : a ∈ Icc 0 1) (θ : ℝ) : 0 < deriv (twistLift a) θ := by
  have h : HasDerivAt (twistLift a) ((1 - a) * deriv cornerAngle θ + a * 1) θ :=
    ((contDiff_cornerAngle.differentiable (by simp) θ).hasDerivAt.const_mul (1 - a)).add
      ((hasDerivAt_id θ).const_mul a)
  rw [h.deriv]
  rcases ha.2.eq_or_lt with rfl | h1
  · simp
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (deriv_cornerAngle_pos θ))
      (by linarith [ha.1])

/-- The combination takes every value. -/
theorem surjective_twistLift (a : ℝ) : Surjective (twistLift a) := fun s => by
  have hf : ∀ j : ℤ, twistLift a (j * (2 * π)) = j * (2 * π) := fun j => by
    have h := (isAngleLift_twistLift a).add_int_mul 0 j
    rw [zero_add] at h
    rw [h, twistLift, cornerAngle_of_nonpos (θ := 0) (by linarith [pi_pos]) (by positivity)]
    ring
  have h1 : (⌊s / (2 * π)⌋ : ℝ) * (2 * π) ≤ s :=
    (le_div_iff₀ two_pi_pos).1 (Int.floor_le _)
  have h2 : s < ((⌊s / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    exact (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one _)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (h1.trans h2.le)
    (((continuous_const.mul contDiff_cornerAngle.continuous).add
      (continuous_const.mul continuous_id)).continuousOn (s := Icc _ _))
    (show s ∈ Icc (twistLift a _) (twistLift a _) by rw [hf, hf]; exact ⟨h1, h2.le⟩)
  exact ⟨t, ht⟩

/-! ### The weight -/

/-- The weight: `0` where `t² ≤ ‖p‖²` and `1` where `3 ‖p‖² ≤ t²`, away from the origin. -/
def twistWeight (x : ℝ × ℂ) : ℝ :=
  Real.smoothTransition (4 * (x.1 ^ 2 / (x.1 ^ 2 + ‖x.2‖ ^ 2)) - 2)

/-- The weight lies in `[0, 1]`. -/
theorem twistWeight_mem (x : ℝ × ℂ) : twistWeight x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Away from the origin the denominator of the weight is positive. -/
theorem twist_denom_pos {x : ℝ × ℂ} (hx : x ≠ 0) : 0 < x.1 ^ 2 + ‖x.2‖ ^ 2 := by
  rcases eq_or_ne x.2 0 with h | h
  · have : x.1 ≠ 0 := fun h1 => hx (Prod.ext h1 h)
    positivity
  · positivity

/-- The weight vanishes where the height is at most the distance from the axis. -/
theorem twistWeight_of_le {x : ℝ × ℂ} (h : |x.1| ≤ ‖x.2‖) : twistWeight x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hsq : x.1 ^ 2 ≤ ‖x.2‖ ^ 2 := sq_le_sq.2 (by rwa [abs_norm])
  have : x.1 ^ 2 / (x.1 ^ 2 + ‖x.2‖ ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (twist_denom_pos hx)]
    linarith
  linarith

/-- The weight is `1` near the axis. -/
theorem twistWeight_of_ge {x : ℝ × ℂ} (h0 : x.1 ≠ 0) (h : 2 * ‖x.2‖ ≤ |x.1|) :
    twistWeight x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : (2 * ‖x.2‖) ^ 2 ≤ x.1 ^ 2 := sq_le_sq.2 (by rwa [abs_mul, abs_two, abs_norm])
  have : 3 / 4 ≤ x.1 ^ 2 / (x.1 ^ 2 + ‖x.2‖ ^ 2) := by
    rw [le_div_iff₀ (twist_denom_pos fun h1 => h0 (congrArg Prod.fst h1))]
    nlinarith
  linarith

/-- The weight is smooth away from the origin. -/
theorem contDiffAt_twistWeight {x : ℝ × ℂ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ twistWeight x := by
  have hq : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => ‖y.2‖ ^ 2) x := (contDiff_snd.norm_sq ℝ).contDiffAt
  exact Real.smoothTransition.contDiff.contDiffAt.comp x
    (((contDiffAt_const.mul ((contDiffAt_fst.pow 2).div ((contDiffAt_fst.pow 2).add hq)
      (twist_denom_pos hx).ne')).sub contDiffAt_const))

/-! ### The twist of the plane -/

/-- The twist of the plane at height `t`. -/
def twistPlane (t : ℝ) (p : ℂ) : ℂ := angleMap (twistLift (twistWeight (t, p))) p

/-- The inverse twist at height `t`. -/
def twistPlaneInv (t : ℝ) (p : ℂ) : ℂ := angleMap (invFun (twistLift (twistWeight (t, p)))) p

/-- The twist keeps the distance from the origin. -/
theorem norm_twistPlane (t : ℝ) (p : ℂ) : ‖twistPlane t p‖ = ‖p‖ := norm_angleMap _ _

/-- The weight only depends on the distance from the axis. -/
theorem twistWeight_congr {t : ℝ} {p q : ℂ} (h : ‖p‖ = ‖q‖) :
    twistWeight (t, p) = twistWeight (t, q) := by
  simp only [twistWeight, h]

/-- The inverse of a combination is a left inverse. -/
theorem invFun_twistLift (x : ℝ × ℂ) (θ : ℝ) :
    invFun (twistLift (twistWeight x)) (twistLift (twistWeight x) θ) = θ :=
  MonotoneInterpolation.invFun_apply (deriv_twistLift_pos (twistWeight_mem x)) θ

/-- The inverse of a combination is a lift of a map of angles. -/
theorem isAngleLift_invFun_twistLift (x : ℝ × ℂ) :
    IsAngleLift (invFun (twistLift (twistWeight x))) :=
  (isAngleLift_twistLift _).of_leftInverse (invFun_twistLift x)
    (surjective_twistLift _)

/-- The inverse twist undoes the twist. -/
theorem twistPlaneInv_twistPlane (t : ℝ) (p : ℂ) : twistPlaneInv t (twistPlane t p) = p := by
  rw [twistPlaneInv, twistWeight_congr (norm_twistPlane t p)]
  exact leftInverse_angleMap (isAngleLift_invFun_twistLift _) (invFun_twistLift _) p

/-- The twist undoes the inverse twist. -/
theorem twistPlane_twistPlaneInv (t : ℝ) (p : ℂ) : twistPlane t (twistPlaneInv t p) = p := by
  rw [twistPlane, twistWeight_congr (show ‖twistPlaneInv t p‖ = ‖p‖ from norm_angleMap _ _)]
  exact leftInverse_angleMap (isAngleLift_twistLift _)
    (fun θ => invFun_eq (surjective_twistLift _ θ)) p

/-- At small height the twist is the corner turn. -/
theorem twistPlane_of_le {t : ℝ} {p : ℂ} (h : |t| ≤ ‖p‖) : twistPlane t p = cornerTurn p := by
  rw [twistPlane, twistWeight_of_le (x := (t, p)) h, cornerTurn]
  congr 1
  funext θ
  simp [twistLift]

/-- Near the axis the twist is the identity. -/
theorem twistPlane_of_ge {t : ℝ} {p : ℂ} (h0 : t ≠ 0) (h : 2 * ‖p‖ ≤ |t|) :
    twistPlane t p = p ∧ twistPlaneInv t p = p := by
  have hw : twistWeight (t, p) = 1 := twistWeight_of_ge (x := (t, p)) h0 h
  have h1 : twistPlane t p = p := angleMap_eq_self (by rw [hw]; simp [twistLift])
  exact ⟨h1, by conv_lhs => rw [← h1, twistPlaneInv_twistPlane]⟩

/-- The twist and its inverse are smooth away from the origin. -/
theorem contDiffAt_twistPlane {x : ℝ × ℂ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => twistPlane y.1 y.2) x ∧
      ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => twistPlaneInv y.1 y.2) x := by
  rcases eq_or_ne x.2 0 with h | h
  · have ht : x.1 ≠ 0 := fun h1 => hx (Prod.ext h1 h)
    have hU : ∀ᶠ y : ℝ × ℂ in 𝓝 x, y.1 ≠ 0 ∧ 2 * ‖y.2‖ < |y.1| :=
      ((isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_lt
        (continuous_snd.norm.const_mul 2) continuous_fst.abs)).mem_nhds
        ⟨ht, show 2 * ‖x.2‖ < |x.1| by rw [h, norm_zero, mul_zero]; exact abs_pos.2 ht⟩
    exact ⟨contDiffAt_snd.congr_of_eventuallyEq
        (hU.mono fun y hy => (twistPlane_of_ge hy.1 hy.2.le).1),
      contDiffAt_snd.congr_of_eventuallyEq
        (hU.mono fun y hy => (twistPlane_of_ge hy.1 hy.2.le).2)⟩
  · have hg : ∀ θ, ContDiffAt ℝ ∞ (uncurry fun y : ℝ × ℂ => twistLift (twistWeight y)) (x, θ) :=
      fun θ => by
        have hw : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => twistWeight q.1) (x, θ) :=
          ContDiffAt.comp (g := twistWeight) (f := fun q : (ℝ × ℂ) × ℝ => q.1) (x, θ)
            (contDiffAt_twistWeight hx) contDiffAt_fst
        have hc : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => cornerAngle q.2) (x, θ) :=
          (contDiff_cornerAngle.comp contDiff_snd).contDiffAt
        exact ((contDiffAt_const.sub hw).mul hc).add (hw.mul contDiffAt_snd)
    refine ⟨contDiffAt_angleMap (m := fun y : ℝ × ℂ => twistLift (twistWeight y))
      (fun _ => isAngleLift_twistLift _) hg contDiffAt_snd h,
      contDiffAt_angleMap (m := fun y : ℝ × ℂ => invFun (twistLift (twistWeight y)))
        isAngleLift_invFun_twistLift (fun s => ?_) contDiffAt_snd h⟩
    obtain ⟨θ, rfl⟩ := surjective_twistLift (twistWeight x) s
    exact contDiffAt_of_left_inverse (g := fun y : ℝ × ℂ => twistLift (twistWeight y)) (hg θ)
      (deriv_twistLift_pos (twistWeight_mem x) θ).ne' invFun_twistLift

/-- The twist and its inverse are continuous. -/
theorem continuous_twistPlane :
    Continuous (fun y : ℝ × ℂ => twistPlane y.1 y.2) ∧
      Continuous (fun y : ℝ × ℂ => twistPlaneInv y.1 y.2) := by
  have hlim : Tendsto (fun y : ℝ × ℂ => y.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have h0 : twistPlane (0 : ℝ × ℂ).1 (0 : ℝ × ℂ).2 = 0 := angleMap_zero _
  have h0' : twistPlaneInv (0 : ℝ × ℂ).1 (0 : ℝ × ℂ).2 = 0 := angleMap_zero _
  constructor <;> refine continuous_iff_continuousAt.2 fun x => ?_ <;>
    rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, h0]
    exact tendsto_angleMap_zero hlim
  · exact (contDiffAt_twistPlane hx).1.continuousAt
  · rw [ContinuousAt, h0']
    exact tendsto_angleMap_zero hlim
  · exact (contDiffAt_twistPlane hx).2.continuousAt

/-- At small height exactly the upper half plane goes to the quadrant. -/
theorem twistPlane_turn_nonneg_iff {t : ℝ} {p : ℂ} (h : |t| ≤ ‖p‖) :
    (0 ≤ (twistPlane t p).re ∧ 0 ≤ (twistPlane t p).im) ↔ 0 ≤ p.im := by
  rw [twistPlane_of_le h]
  constructor
  · intro ⟨h1, h2⟩
    by_contra hp
    rw [not_le] at hp
    rcases le_total 0 p.re with hu | hu
    · rw [cornerTurn_of_re_nonneg hu hp.le] at h2
      linarith
    · rw [cornerTurn_of_re_nonpos hu hp.le] at h1 h2
      have hd := cornerUnfold_snd_nonneg (w := (-p.im, -p.re)) (by linarith) (by linarith)
      set q := cornerUnfold (-p.im, -p.re) with hq
      have e : cornerMap q = (-p.im, -p.re) :=
        cornerMap_cornerUnfold (w := (-p.im, -p.re)) (by linarith) (by linarith)
      rw [cornerMap_of_le_neg (z := q) (by
        rw [abs_of_nonneg hd]
        linarith)] at e
      have e1 : q.2 = -p.im := congrArg Prod.fst e
      linarith
  · intro hp
    have e := cornerTurn_of_im_nonneg hp
    have hn := cornerMap_nonneg (z := (p.re, p.im)) hp
    rw [← e] at hn
    exact hn

/-- In the cone around the first axis, at small height, the twist is linear. -/
theorem twistPlane_linear {t : ℝ} {p : ℂ} (h : |t| ≤ ‖p‖) (hc : 4 * |p.im| ≤ |p.re|) :
    twistPlane t p = if 0 ≤ p.re then p else ⟨p.im, -p.re⟩ := by
  rw [twistPlane_of_le h]
  split_ifs with hu
  · rw [abs_of_nonneg hu] at hc
    rcases le_total p.im 0 with hw | hw
    · exact cornerTurn_of_re_nonneg hu hw
    · have e := cornerTurn_of_im_nonneg hw
      rw [cornerMap_of_le (z := (p.re, p.im)) hc] at e
      exact Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  · rw [not_le] at hu
    rw [abs_of_neg hu] at hc
    rcases le_total p.im 0 with hw | hw
    · rw [cornerTurn_of_re_nonpos hu.le hw,
        cornerUnfold_of_le' (w := (-p.im, -p.re)) (by rw [abs_neg]; exact hc)]
      simp
    · have e := cornerTurn_of_im_nonneg hw
      rw [cornerMap_of_le_neg (z := (p.re, p.im)) (le_neg.1 hc)] at e
      exact Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- A point of the plane depends smoothly on its coordinates. -/
theorem contDiff_complex_mk : ContDiff ℝ ∞ fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ) := by
  rw [show (fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ)) = fun z => Complex.equivRealProdCLM.symm z from
    funext fun z => Complex.ext (by simp) (by simp)]
  exact Complex.equivRealProdCLM.symm.contDiff

/-! ### The twist on products -/

variable (Y : Type) [TopologicalSpace Y]

/-- The twist on `[0, ∞) × (ℝ × (ℝ × Y))`, together with the exchange of the two real coordinates:
`(t, (w, (u, y)))` goes to `(t, (u', (v', y)))`, where `u' + i v'` is the twist of `u + i w` at the
height `t`.  So where the twist is trivial this map is not the identity, but the exchange of `w` and
`u` (`cornerTwist_of_ge`). -/
def cornerTwist : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) ≃ₜ
    EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) where
  toFun q := (q.1, ((twistPlane (halfLineCoord q.1) ⟨q.2.2.1, q.2.1⟩).re,
    ((twistPlane (halfLineCoord q.1) ⟨q.2.2.1, q.2.1⟩).im, q.2.2.2)))
  invFun q := (q.1, ((twistPlaneInv (halfLineCoord q.1) ⟨q.2.1, q.2.2.1⟩).im,
    ((twistPlaneInv (halfLineCoord q.1) ⟨q.2.1, q.2.2.1⟩).re, q.2.2.2)))
  left_inv q := by simp [twistPlaneInv_twistPlane]
  right_inv q := by simp [twistPlane_twistPlaneInv]
  continuous_toFun := by
    have h : Continuous fun q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) =>
        twistPlane (halfLineCoord q.1) ⟨q.2.2.1, q.2.1⟩ :=
      Continuous.comp (g := fun y : ℝ × ℂ => twistPlane y.1 y.2)
        (f := fun q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) =>
          (halfLineCoord q.1, (⟨q.2.2.1, q.2.1⟩ : ℂ)))
        continuous_twistPlane.1 ((Manifold.continuous_halfLineCoord.comp continuous_fst).prodMk
        (contDiff_complex_mk.continuous.comp
          (continuous_snd.snd.fst.prodMk continuous_snd.fst)))
    exact continuous_fst.prodMk ((Complex.continuous_re.comp h).prodMk
      ((Complex.continuous_im.comp h).prodMk continuous_snd.snd.snd))
  continuous_invFun := by
    have h : Continuous fun q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) =>
        twistPlaneInv (halfLineCoord q.1) ⟨q.2.1, q.2.2.1⟩ :=
      Continuous.comp (g := fun y : ℝ × ℂ => twistPlaneInv y.1 y.2)
        (f := fun q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) =>
          (halfLineCoord q.1, (⟨q.2.1, q.2.2.1⟩ : ℂ)))
        continuous_twistPlane.2 ((Manifold.continuous_halfLineCoord.comp continuous_fst).prodMk
        (contDiff_complex_mk.continuous.comp
          (continuous_snd.fst.prodMk continuous_snd.snd.fst)))
    exact continuous_fst.prodMk ((Complex.continuous_im.comp h).prodMk
      ((Complex.continuous_re.comp h).prodMk continuous_snd.snd.snd))

variable {Y}

/-- The value of the twist. -/
theorem cornerTwist_apply (t : EuclideanHalfSpace 1) (w u : ℝ) (y : Y) :
    cornerTwist Y (t, (w, (u, y))) = (t, ((twistPlane (halfLineCoord t) ⟨u, w⟩).re,
      ((twistPlane (halfLineCoord t) ⟨u, w⟩).im, y))) := rfl

/-- Near the axis, where the twist is trivial, only the two real coordinates are exchanged. -/
theorem cornerTwist_of_ge {t : EuclideanHalfSpace 1} {w u : ℝ} (y : Y) (h0 : halfLineCoord t ≠ 0)
    (h : 2 * ‖(⟨u, w⟩ : ℂ)‖ ≤ |halfLineCoord t|) :
    cornerTwist Y (t, (w, (u, y))) = (t, (u, (w, y))) := by
  rw [cornerTwist_apply, (twistPlane_of_ge h0 h).1]

variable {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {K : ModelWithCorners ℝ EY HY} [ChartedSpace HY Y]

/-- Away from the corner the twist is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cornerTwist {q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y))}
    (hq : ¬(halfLineCoord q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod (𝓘(ℝ).prod K)))
      ((𝓡∂ 1).prod (𝓘(ℝ).prod (𝓘(ℝ).prod K))) ∞ (cornerTwist Y) q := by
  set S : Set (EuclideanHalfSpace 1 × (ℝ × (ℝ × Y))) :=
    {q | ((halfLineCoord q.1, (⟨q.2.2.1, q.2.1⟩ : ℂ)) : ℝ × ℂ) ≠ 0}
  set T : Set (EuclideanHalfSpace 1 × (ℝ × (ℝ × Y))) :=
    {q | ((halfLineCoord q.1, (⟨q.2.1, q.2.2.1⟩ : ℂ)) : ℝ × ℂ) ≠ 0}
  have hc := Manifold.contMDiff_halfLineCoord.comp
    (contMDiff_fst (I := 𝓡∂ 1) (J := 𝓘(ℝ).prod (𝓘(ℝ).prod K)) (n := ∞)
      (M := EuclideanHalfSpace 1) (N := ℝ × (ℝ × Y)))
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ).prod (𝓘(ℝ).prod K))) 𝓘(ℝ) ∞
      fun q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) => q.2.1 := contMDiff_fst.comp contMDiff_snd
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ).prod (𝓘(ℝ).prod K))) 𝓘(ℝ) ∞
      fun q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) => q.2.2.1 :=
    contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
  have h3 : ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ).prod (𝓘(ℝ).prod K))) K ∞
      fun q : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) => q.2.2.2 :=
    contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)
  have hL := contDiff_complex_mk
  refine ⟨{
    toPartialEquiv := (cornerTwist Y).toEquiv.toPartialEquivOfImageEq S T ?_
    open_source := isOpen_ne_fun ?_ continuous_const
    open_target := isOpen_ne_fun ?_ continuous_const
    contMDiffOn_toFun := fun p hp => ?_
    contMDiffOn_invFun := fun p hp => ?_ }, ?_, fun _ _ => rfl⟩
  · refine Set.ext fun p => ⟨?_, fun hp => ⟨(cornerTwist Y).symm p, ?_, ?_⟩⟩
    · rintro ⟨r, hr, rfl⟩ h0
      refine hr (Prod.ext (congrArg Prod.fst h0 :) ?_)
      have : twistPlane (halfLineCoord r.1) ⟨r.2.2.1, r.2.1⟩ = 0 := congrArg Prod.snd h0
      rw [← norm_eq_zero, norm_twistPlane, norm_eq_zero] at this
      exact this
    · intro h0
      refine hp (Prod.ext (congrArg Prod.fst h0 :) ?_)
      have : twistPlaneInv (halfLineCoord p.1) ⟨p.2.1, p.2.2.1⟩ = 0 := congrArg Prod.snd h0
      rw [← twistPlane_twistPlaneInv (halfLineCoord p.1) ⟨p.2.1, p.2.2.1⟩, this]
      exact angleMap_zero _
    · exact (cornerTwist Y).apply_symm_apply p
  · exact (hc.continuous).prodMk (hL.continuous.comp (h2.continuous.prodMk h1.continuous))
  · exact (hc.continuous).prodMk (hL.continuous.comp (h1.continuous.prodMk h2.continuous))
  · have hv := ((contDiffAt_twistPlane hp).1.contMDiffAt).comp p
      ((hc.prodMk_space (hL.contMDiff.comp (h2.prodMk_space h1))).contMDiffAt (x := p))
    exact (contMDiff_fst.contMDiffAt.prodMk
      ((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp p hv).prodMk
        ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp p hv).prodMk
          h3.contMDiffAt))).contMDiffWithinAt
  · have hv := ((contDiffAt_twistPlane hp).2.contMDiffAt).comp p
      ((hc.prodMk_space (hL.contMDiff.comp (h1.prodMk_space h2))).contMDiffAt (x := p))
    exact (contMDiff_fst.contMDiffAt.prodMk
      ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp p hv).prodMk
        ((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp p hv).prodMk
          h3.contMDiffAt))).contMDiffWithinAt
  · intro h0
    exact hq ⟨congrArg Prod.fst h0, congrArg (fun z => (Prod.snd z).im) h0,
      congrArg (fun z => (Prod.snd z).re) h0⟩

end BordismPresentation.Signature

end

/-
The shape of the legs of a turned crossing on the moved screen.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingPath
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingLinearised
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingRadial

/-!
# The shape of a crossing

A map of space makes the screen of a crossing affine on a small ball, keeps it nearly affine on a
fixed one and is the identity at times beyond its width.  A turning much smaller than the small
ball then gives moved legs of a known shape: the strands stay within the width, the sides run out,
and the levels near the centre have the signs, turns and order of the word of the crossing.

## Main definitions

* `FurtherProofs.Orbifold.IsCrossingShape`: the shape.
* `FurtherProofs.Orbifold.IsCrossingFit`: what is asked of the map of space and the widths.

## Main results

* `FurtherProofs.Orbifold.IsCrossingFit.isCrossingShape`: the shape of a small enough turning.
-/

open Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (leg legFraming abs_outward)
open TangleB (spaceEquiv)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- **The shape of the legs of a crossing on the moved screen**, with the width `w` about the
strand and the bound `m` of the levels of the turns.  The levels are compared within two widths. -/
structure IsCrossingShape (x : RegionIndex g) (K w m lam : ℝ) (G R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    Prop where
  contDiffAt : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (crossingPath x G R j) t
  /-- A leg is unmoved or seen immersed and framed to the viewer. -/
  seen : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    G =ᶠ[𝓝 (screenPoint x id (layerScreen (regionAbove x) (R (leg j t))))] id ∨
      IsSeen (fderiv ℝ (crossingMap x G R) (leg j t) (deriv (leg j) t))
        (fderiv ℝ (crossingMap x G R) (leg j t) (legFraming j t))
  vertical : ∀ j, j = oldLeg x ∨ j = freshLeg x → ∀ t ∈ Icc (0 : ℝ) 1,
    |crossingAcross x G R j t| < w ∧ (1 / 48 ≤ |(crossingPath x G R j t).2.2| →
      crossingAcross x G R j t = 0 ∧ deriv (crossingAcross x G R j) t = 0)
  side : ∀ out, ∀ t ∈ Icc (0 : ℝ) 1, |crossingAcross x G R (outLeg x out) t| < w ∨
    w ≤ outward out * crossingAcross x G R (outLeg x out) t ∧
      0 < outward out * deriv (crossingAcross x G R (outLeg x out)) t ∧
      0 < deriv (fun t => (crossingPath x G R (outLeg x out) t).2.2) t
  side_level : ∀ out, ∀ t ∈ Icc (0 : ℝ) 1, |crossingAcross x G R (outLeg x out) t| ≤ 2 * w →
    |(crossingPath x G R (outLeg x out) t).2.2| < 1 / 48 ∧
      (w ≤ |crossingAcross x G R (outLeg x out) t| →
        m < -(outward out * crossingLevel x G R K (outLeg x out) t))
  straight : ∀ j, isBent (regionAbove x) x.isLeft j = false → ∀ t ∈ Icc (0 : ℝ) 1,
    |crossingAcross x G R j t| ≤ 2 * w →
      0 < outward (twistCorner x.isLeft j).1 * crossingLevel x G R K j t ∧
        0 < outward (twistCorner x.isLeft j).1 * deriv (crossingLevel x G R K j) t
  bent : ∀ j, isBent (regionAbove x) x.isLeft j = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1,
    (∀ t ∈ Ico 0 t₀, 0 < outward (twistCorner x.isLeft j).1 *
      deriv (crossingLevel x G R K j) t) ∧
    (∀ t ∈ Ioc t₀ 1, outward (twistCorner x.isLeft j).1 *
      deriv (crossingLevel x G R K j) t < 0) ∧
    iteratedDeriv 2 (crossingLevel x G R K j) t₀ ≠ 0 ∧
    (∀ t ∈ Icc 0 t₀, |crossingLevel x G R K j t| < m) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, |crossingLevel x G R K j t| ≤ lam / 20 →
      9 / 20 * lam * |raySlope x| <
        outward (FieldTheoryResults.Orbifold.isRight j) * crossingAcross x G R j t) ∧
    ∀ j', FieldTheoryResults.Orbifold.isRight j' = FieldTheoryResults.Orbifold.isRight j → ∀ t ∈ Ioc t₀ 1,
      ∀ t' ∈ Icc 0 (if j' = j then t₀ else 1), |crossingAcross x G R j' t'| ≤ 2 * w →
        crossingLevel x G R K j' t' = crossingLevel x G R K j t →
          outward (FieldTheoryResults.Orbifold.isRight j) * crossingAcross x G R j' t' <
            outward (FieldTheoryResults.Orbifold.isRight j) * crossingAcross x G R j t
  left : ∀ j j', FieldTheoryResults.Orbifold.isRight j = false → FieldTheoryResults.Orbifold.isRight j' = true →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |crossingAcross x G R j t| ≤ 2 * w →
      |crossingAcross x G R j' t'| ≤ 2 * w →
        crossingLevel x G R K j t = crossingLevel x G R K j' t' →
          crossingAcross x G R j t < crossingAcross x G R j' t'
  /-- On the ball of the coupon the screen is affine. -/
  coupon : ∀ p, ‖spaceEquiv p‖ ≤ 17 / 40 → crossingMap x G R =ᶠ[𝓝 p]
    fun p => crossingCentre x + crossingLinear x (layerScreen (regionAbove x) (R p))

/-- **What a crossing asks of the map of space and of the widths**: affine on the ball `ρ`, nearly
affine on `R₁` and none at times beyond `w`. -/
structure IsCrossingFit (x : RegionIndex g) (K e R₁ w m ρ : ℝ) (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    Prop where
  one_le_K : 1 ≤ K
  e_pos : 0 < e
  small : e * (1 + |staggerSlope x K|) ≤ 1 / 32 ∧
    32 * (K + 1) * (e * (1 + |staggerSlope x K|)) ≤ |raySlope x|
  isSeen : ∀ j, ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, ‖L - crossingLinear x‖ ≤ e →
    IsSeen (L (layerScreen (regionAbove x) (rayDir j)))
      (L (layerScreen (regionAbove x) (faceFraming j)))
  width : 0 < w ∧ 200 * w ≤ 1 ∧ 96 * w ≤ |raySlope x| ∧ 4 * w < R₁ ∧ 8 * w < |raySlope x| * R₁
  bound : 0 < m ∧ 4 * m * |raySlope x| ≤ w
  ball : 0 < ρ ∧ ρ ≤ R₁ ∧ R₁ ≤ 1 / 30
  smooth : ContDiff ℝ ∞ G
  affine : ∀ q ∈ closedBall (0 : ℝ × ℝ × ℝ) ρ,
    G (screenPoint x id q) = crossingCentre x + crossingLinear x q
  near : ∀ q ∈ closedBall (0 : ℝ × ℝ × ℝ) R₁, ContDiffAt ℝ ∞ (screenPoint x id) q ∧
    ‖fderiv ℝ (fun p => G (screenPoint x id p)) q - crossingLinear x‖ ≤ e ∧
    ‖G (screenPoint x id q) - crossingCentre x - crossingLinear x q‖ ≤ e * ‖q‖
  outside : ∀ y : ℝ × ℝ × ℝ, w < |y.2.2| → G =ᶠ[𝓝 y] id

variable {x : RegionIndex g} {K e R₁ w m ρ r lam : ℝ} {G R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4}

/-- The directions of the four legs in the screen of the pole. -/
theorem rayScreen_cases (x : RegionIndex g) (K : ℝ) (j : Fin 4) :
    ((j = oldLeg x ∨ j = freshLeg x) ∧
        (poleScreen (regionAbove x) x.isLeft K (rayDir j)).1 = 0) ∨
      ∃ out, j = outLeg x out ∧ poleScreen (regionAbove x) x.isLeft K (rayDir j) =
        (outward x.isLeft * outward out, 1 / 4 - K * outward out) := by
  rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
  exacts [.inl ⟨.inl rfl, by rw [poleScreen_rayDir_old]⟩,
    .inl ⟨.inr rfl, by rw [poleScreen_rayDir_fresh]⟩,
    .inr ⟨_, rfl, poleScreen_rayDir_out ..⟩, .inr ⟨_, rfl, poleScreen_rayDir_out ..⟩]

/-- The sign of the rate across is that of the corner. -/
theorem outward_isRight_mul (x : RegionIndex g) (j : Fin 4) :
    outward (FieldTheoryResults.Orbifold.isRight j) * raySlope x =
      |raySlope x| * outward (twistCorner x.isLeft j).2 := by
  have h := (raySlope_pos x).1
  rw [twistCorner, outward_beq]
  generalize x.isLeft = i at h ⊢
  cases i <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h ⊢
  · rw [abs_of_neg (by linarith)]
    ring
  · rw [abs_of_pos (by linarith)]
    ring

/-- **A straight part of a leg runs out on the moved screen**, nearly affinely on the larger
ball and unmoved at times beyond the width. -/
theorem IsCrossingFit.radial (hF : IsCrossingFit x K e R₁ w m ρ G) (hRs : ContDiff ℝ ∞ R)
    {t d μ a b : ℝ} (hd : d ∈ Ioc (0 : ℝ) (1 / 3)) (hμ : 0 < μ) (hb : 0 < b)
    (hRt : R (leg j t) = d • rayDir j)
    (hvel : fderiv ℝ R (leg j t) (deriv (leg j) t) = μ • rayDir j)
    (hfr : fderiv ℝ R (leg j t) (legFraming j t) = a • rayDir j + b • faceFraming j) :
    ContDiffAt ℝ ∞ (crossingPath x G R j) t ∧
      (G =ᶠ[𝓝 (screenPoint x id (layerScreen (regionAbove x) (R (leg j t))))] id ∨
        IsSeen (fderiv ℝ (crossingMap x G R) (leg j t) (deriv (leg j) t))
          (fderiv ℝ (crossingMap x G R) (leg j t) (legFraming j t))) ∧
      (4 * w < d →
        crossingPath x G R j t =
            screenPoint x id (d • layerScreen (regionAbove x) (rayDir j)) ∧
          deriv (crossingAcross x G R j) t = μ * (fderiv ℝ (screenPoint x id)
            (d • layerScreen (regionAbove x) (rayDir j))
              (layerScreen (regionAbove x) (rayDir j))).2.1 ∧
          deriv (crossingLevel x G R K j) t = μ * (layerScreen (regionAbove x) (rayDir j)).2.2 -
            staggerSlope x K * deriv (crossingAcross x G R j) t) ∧
      (d ≤ R₁ →
        |crossingAcross x G R j t -
            d * (raySlope x * (poleScreen (regionAbove x) x.isLeft K (rayDir j)).1)| ≤
          e * (1 + |staggerSlope x K|) * d ∧
        |(crossingPath x G R j t).2.2 - d * (layerScreen (regionAbove x) (rayDir j)).2.2| ≤
          e * (1 + |staggerSlope x K|) * d ∧
        |crossingLevel x G R K j t -
            d * (poleScreen (regionAbove x) x.isLeft K (rayDir j)).2| ≤
          e * (1 + |staggerSlope x K|) * d ∧
        |deriv (crossingAcross x G R j) t -
            μ * (raySlope x * (poleScreen (regionAbove x) x.isLeft K (rayDir j)).1)| ≤
          e * (1 + |staggerSlope x K|) * μ ∧
        |deriv (crossingLevel x G R K j) t -
            μ * (poleScreen (regionAbove x) x.isLeft K (rayDir j)).2| ≤
          e * (1 + |staggerSlope x K|) * μ ∧
        |deriv (fun t => (crossingPath x G R j t).2.2) t -
            μ * (layerScreen (regionAbove x) (rayDir j)).2.2| ≤
          e * (1 + |staggerSlope x K|) * μ) := by
  set v := layerScreen (regionAbove x) (rayDir j) with hv
  have hv1 : ‖v‖ ≤ 1 := norm_layerScreen_rayDir (regionAbove x) (j := j)
  set k := staggerSlope x K
  have hq : layerScreen (regionAbove x) (R (leg j t)) = d • v := by rw [hRt, map_smul]
  obtain ⟨hden, hP, hW⟩ := layerScreen_smul_rayDir (regionAbove x) j ⟨hd.1.le, hd.2⟩
  rw [map_smul, ← hv] at hden hP hW
  have hsc : ContDiffAt ℝ ∞ (screenPoint x id) (d • v) :=
    contDiffAt_screenPoint x (by linarith)
  have hFd : DifferentiableAt ℝ (fun p => G (screenPoint x id p))
      (layerScreen (regionAbove x) (R (leg j t))) := by
    rw [hq]
    exact ((hF.smooth.differentiable (by simp)) _).comp _ (hsc.differentiableAt (by simp))
  obtain ⟨hder, hfd⟩ := hasDerivAt_crossingPath hRs hFd (j := j)
  rw [hvel, map_smul, hq, map_smul, ← hv] at hder
  obtain ⟨hU, hS⟩ := hasDerivAt_crossingLevel (K := K) hder
  set L := fderiv ℝ (fun p => G (screenPoint x id p)) (d • v) with hL
  have hk : 1 ≤ 1 + |k| := le_add_of_nonneg_right (abs_nonneg k)
  have hWle : |v.2.2| ≥ 1 / 4 := by
    rw [hv]
    cases regionAbove x <;> fin_cases j <;>
      norm_num [layerScreen_apply, rayDir, DualModel.isUpper, DualModel.side, outward]
  have hfar : 4 * w < d → G =ᶠ[𝓝 (screenPoint x id (d • v))] id := fun h => hF.outside _ (by
    show w < |id (d • v).2.2|
    simp only [id, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hd.1]
    linarith [mul_le_mul_of_nonneg_left hWle hd.1.le])
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · refine hF.smooth.contDiffAt.comp t (ContDiffAt.comp t (g := screenPoint x id) ?_
      ((layerScreen (regionAbove x)).contDiff.comp
        (hRs.comp (DualModel.contDiff_leg j))).contDiffAt)
    rw [hq]
    exact hsc
  · rcases le_or_gt d (4 * w) with h | h
    · right
      have hmem : d • v ∈ closedBall (0 : ℝ × ℝ × ℝ) R₁ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hd.1.le]
        linarith [mul_le_of_le_one_right hd.1.le hv1, hF.width.2.2.2.1]
      have hs := hF.isSeen j L (hF.near _ hmem).2.1
      rw [hfd, hfd, hvel, hfr, map_smul, map_add, map_smul, map_smul, hq, map_smul, map_add,
        map_smul, map_smul, ← hL, ← hv, add_comm]
      exact hs.smul_add hμ.ne' hb a
    · left
      rw [hq]
      exact hfar h
  · have hLr : L = fderiv ℝ (screenPoint x id) (d • v) :=
      Filter.EventuallyEq.fderiv_eq
        ((hsc.continuousAt.tendsto.eventually (hfar h)).mono fun q hq => hq)
    have he : crossingPath x G R j t = screenPoint x id (d • v) := by
      rw [crossingPath, crossingMap, hq, (hfar h).self_of_nhds]
      rfl
    refine ⟨he, by rw [hU.deriv, hLr, Prod.smul_snd, Prod.smul_fst, smul_eq_mul], ?_⟩
    have hz : (L v).2.2 = v.2.2 := by
      rw [hLr]
      exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp (d • v)
          (hsc.differentiableAt (by simp)).hasFDerivAt |>.unique
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt |> DFunLike.congr_fun) v
    rw [hS.deriv, hU.deriv]
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hz, k]
  · have hmem : d • v ∈ closedBall (0 : ℝ × ℝ × ℝ) R₁ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hd.1.le]
      linarith [mul_le_of_le_one_right hd.1.le hv1]
    obtain ⟨-, hn₁, hn₂⟩ := hF.near _ hmem
    have hsmall : ∀ z : ℝ × ℝ × ℝ, ∀ c, ‖z‖ ≤ e * c →
        |z.2.1| ≤ e * (1 + |k|) * c ∧ |z.2.2| ≤ e * (1 + |k|) * c ∧
          |z.2.2 - k * z.2.1| ≤ e * (1 + |k|) * c := fun z c hz => by
      have h1 : |z.2.1| ≤ e * c := ((norm_fst_le z.2).trans (norm_snd_le z)).trans hz
      have h2 : |z.2.2| ≤ e * c := ((norm_snd_le z.2).trans (norm_snd_le z)).trans hz
      have h3 : |k * z.2.1| ≤ |k| * (e * c) :=
        (abs_mul k _).le.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg k))
      have h4 : 0 ≤ |k| * (e * c) := (abs_nonneg _).trans h3
      exact ⟨by nlinarith only [h1, h4], by nlinarith only [h2, h4],
        (abs_sub _ _).trans (by linarith only [h2, h3])⟩
    have hz := hsmall (G (screenPoint x id (d • v)) - crossingCentre x - crossingLinear x (d • v)) d
      (hn₂.trans (mul_le_mul_of_nonneg_left (by
        rw [norm_smul, Real.norm_of_nonneg hd.1.le]
        exact mul_le_of_le_one_right hd.1.le hv1) hF.e_pos.le))
    have hz' := hsmall (μ • (L v - crossingLinear x v)) μ (by
      rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_comm e]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm
        (L - crossingLinear x) v).trans ((mul_le_mul hn₁ hv1 (norm_nonneg v) hF.e_pos.le).trans
          (mul_one e).le)) hμ.le)
    obtain ⟨hp₁, hp₂⟩ := crossingLinear_pole x (K := K) (rayDir j)
    rw [← hv] at hp₁ hp₂
    have hA₃ : (crossingLinear x v).2.2 = v.2.2 := by rw [crossingLinear_apply]
    simp only [map_smul, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      crossingCentre, sub_zero] at hz hz'
    have hpath : crossingPath x G R j t = G (screenPoint x id (d • v)) := by
      rw [crossingPath, crossingMap, hq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [crossingAcross, hpath, ← hp₁]
      exact hz.1
    · rw [hpath, ← hA₃]
      exact hz.2.1
    · rw [crossingLevel, crossingAcross, hpath, ← hp₂]
      refine le_of_eq_of_le (congrArg abs ?_) hz.2.2
      ring
    · rw [hU.deriv, ← hp₁]
      simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, ← mul_sub]
      exact hz'.1
    · rw [hS.deriv, ← hp₂]
      refine le_of_eq_of_le (congrArg abs ?_) hz'.2.2
      simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
    · rw [(show HasDerivAt (fun t => (crossingPath x G R j t).2.2) (μ • L v).2.2 t from
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hder).deriv, ← hA₃]
      simp only [Prod.smul_snd, smul_eq_mul, ← mul_sub]
      exact hz'.2.1

/-- **A small enough turning has the shape of a crossing.** -/
theorem IsCrossingFit.isCrossingShape (hF : IsCrossingFit x K e R₁ w m ρ G)
    (h : IsUprightTwist (regionAbove x) x.isLeft K r lam R) {s : ℝ}
    (hs : 8 * (K + 1) * (1 + |raySlope x|) * s < m ∧ 8 * (1 + |raySlope x|) * s < w ∧
      64 * (K + 1) * s < ρ)
    (hball : ∀ p, ‖spaceEquiv p‖ ≤ 17 / 40 → ‖R p‖ ≤ s) (hlam : lam ≤ s)
    (hlegs : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖R (leg j t)‖ ≤ s ∨
      ∃ d ∈ Ioc (0 : ℝ) (1 / 3), ∃ μ : ℝ, 0 < μ ∧ ∃ a b : ℝ, 0 < b ∧
        R (leg j t) = d • rayDir j ∧
        fderiv ℝ R (leg j t) (deriv (leg j) t) = μ • rayDir j ∧
        fderiv ℝ R (leg j t) (legFraming j t) = a • rayDir j + b • faceFraming j ∧
        (isBent (regionAbove x) x.isLeft j = true → ∀ t₀ ∈ Icc (0 : ℝ) 1,
          (∀ s ∈ Ico 0 t₀, 0 < outward (twistCorner x.isLeft j).1 *
            deriv (fun t => (poleScreen (regionAbove x) x.isLeft K (R (leg j t))).2) s) →
              t₀ < t)) :
    IsCrossingShape x K w m lam G R := by
  obtain ⟨hK, he, ⟨hθ32, hθK⟩, -, ⟨hw, hw200, hw96, hwR, hwR'⟩, ⟨hm, hmw⟩, ⟨hρ, hρR, hR30⟩,
    hGs, haff, hnear, hout⟩ := hF.one_le_K, hF.e_pos, hF.small, hF.isSeen, hF.width, hF.bound,
      hF.ball, hF.smooth, hF.affine, hF.near, hF.outside
  set β := raySlope x
  set θ := e * (1 + |staggerSlope x K|)
  set A := fun p => poleScreen (regionAbove x) x.isLeft K p
  set U := fun j => crossingAcross x G R j
  set S := fun j => crossingLevel x G R K j
  have hβ : 0 < |β| := abs_pos.2 fun h0 => by
    have := (raySlope_pos x).1
    rw [show raySlope x = 0 from h0, mul_zero] at this
    exact lt_irrefl _ this
  have hβι : β * outward x.isLeft = |β| := by
    have h' := (raySlope_pos x).1
    generalize x.isLeft = i at h'
    cases i <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h' ⊢
    · rw [abs_of_neg (by simp only [β]; linarith)]; ring
    · rw [abs_of_pos (by simp only [β]; linarith)]; ring
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hball 0 (by simp; norm_num))
  have hθ0 : 0 ≤ θ := by positivity
  have hθe : e ≤ θ := le_mul_of_one_le_right he.le (le_add_of_nonneg_right (abs_nonneg _))
  have hθβ : 64 * θ ≤ |β| := le_trans (by nlinarith only [hK, hθ0]) hθK
  have hRs := h.contDiff
  have hsρ : 2 * s < ρ := lt_of_le_of_lt (by nlinarith only [hK, hs0]) hs.2.2
  -- the points of the small ball
  have hq : ∀ p, ‖R p‖ ≤ s → ‖layerScreen (regionAbove x) (R p)‖ ≤ 2 * s := fun p hp =>
    (norm_layerScreen_le _ _).trans (by linarith)
  have hex : ∀ {j} {t : ℝ}, ‖layerScreen (regionAbove x) (R (leg j t))‖ < ρ →
      U j t = β * (A (R (leg j t))).1 ∧ S j t = (A (R (leg j t))).2 ∧
      deriv (S j) t = deriv (fun t => (A (R (leg j t))).2) t ∧
      iteratedDeriv 2 (S j) t = iteratedDeriv 2 (fun t => (A (R (leg j t))).2) t :=
    fun {j t} ht => by
    obtain ⟨-, hU, hS⟩ := crossingPath_of_affine (K := K) hRs haff ht
    exact ⟨hU.self_of_nhds, hS.self_of_nhds, hS.deriv_eq, hS.iteratedDeriv_eq 2⟩
  have hsm : ∀ {j} {t : ℝ}, ‖R (leg j t)‖ ≤ s → ‖layerScreen (regionAbove x) (R (leg j t))‖ < ρ ∧
      |U j t| < w ∧ |(crossingPath x G R j t).2.2| < 1 / 48 ∧ |S j t| < m ∧
      |S j t| < ρ / 16 := fun {j t} ht => by
    have hin := (hq _ ht).trans_lt hsρ
    obtain ⟨hU, hS, -, -⟩ := hex hin
    obtain ⟨-, hP, hW⟩ := abs_layerScreen_le (regionAbove x) (R (leg j t))
    set q := layerScreen (regionAbove x) (R (leg j t))
    have hV : (crossingPath x G R j t).2.2 = q.2.2 := by
      rw [crossingPath, (crossingPath_of_affine (K := K) hRs haff hin).1.self_of_nhds]
      simp [crossingCentre, crossingLinear_apply, q]
    have hA : A (R (leg j t)) = (q.2.1, q.2.2 - outward x.isLeft * K * q.2.1) :=
      poleScreen_eq_layerScreen x K _
    rw [hA] at hU hS
    have hUb : |U j t| ≤ |β| * (2 * s) := by
      rw [hU, abs_mul]
      exact mul_le_mul_of_nonneg_left (hP.trans (by linarith)) (abs_nonneg β)
    have hSb : |S j t| ≤ (K + 1) * (2 * s) := by
      rw [hS]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_outward, one_mul, abs_of_nonneg (zero_le_one.trans hK)]
      nlinarith only [hP, hW, hK, ht, abs_nonneg q.2.1]
    refine ⟨hin, hUb.trans_lt ?_, by rw [hV]; nlinarith only [hW, ht, hs.2.1, hw200, hs0, hβ],
      hSb.trans_lt ?_, hSb.trans_lt ?_⟩
    · nlinarith only [hs.2.1, hs0, hβ]
    · refine lt_of_le_of_lt ?_ hs.1
      nlinarith only [hs0, hK, hβ, mul_nonneg (mul_nonneg (zero_le_one.trans hK) hβ.le) hs0,
        mul_nonneg hβ.le hs0]
    · nlinarith only [hs.2.2, hs0, hK]
  -- the straight parts
  have hv : ∀ j, ‖layerScreen (regionAbove x) (rayDir j)‖ ≤ 1 := fun j =>
    norm_layerScreen_rayDir (regionAbove x) (j := j)
  have hrawin : ∀ {d} (j : Fin 4), d ∈ Icc (0 : ℝ) (1 / 3) →
      ContDiffAt ℝ ∞ (screenPoint x id) (d • layerScreen (regionAbove x) (rayDir j)) :=
    fun {d} j hd => contDiffAt_screenPoint x (by
      obtain ⟨hden, hP, -⟩ := layerScreen_smul_rayDir (regionAbove x) j hd
      rw [map_smul] at hden hP
      linarith)
  have hmono : ∀ out, StrictMonoOn (fun d : ℝ => outward out *
      ((screenPoint x id (d • layerScreen (regionAbove x) (rayDir (outLeg x out)))).2.1 -
        rayPlace (.inl x))) (Icc 0 (1 / 3)) := fun out => by
    set v := layerScreen (regionAbove x) (rayDir (outLeg x out))
    have hd : ∀ d ∈ Icc (0 : ℝ) (1 / 3), HasDerivAt (fun d => outward out *
        ((screenPoint x id (d • v)).2.1 - rayPlace (.inl x)))
        (outward out * (fderiv ℝ (screenPoint x id) (d • v) v).2.1) d := fun d hd =>
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt d
          (((hrawin _ hd).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (f := fun e => e • v) d ((hasDerivAt_id' d).smul_const v |>.congr_deriv
              (one_smul _ _)))).sub_const _).const_mul _
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun d hd' => (hd d hd').continuousAt.continuousWithinAt) fun d hd' => by
        rw [interior_Icc] at hd'
        rw [(hd d (Ioo_subset_Icc_self hd')).deriv]
        exact (crossingRay_side x (Ioo_subset_Icc_self hd')).2 out
  have hβP : ∀ out, β * (A (rayDir (outLeg x out))).1 = |β| * outward out := fun out => by
    simp only [A, poleScreen_rayDir_out]
    rw [← hβι]; ring
  have hoo : ∀ b : Bool, outward b * outward b = 1 := fun b => by cases b <;> simp [outward]
  have hWout : ∀ out,
      (layerScreen (regionAbove x) (rayDir (outLeg x out))).2.2 = 1 / 4 := fun out => by
    have h' := poleScreen_eq_layerScreen x K (rayDir (outLeg x out))
    rw [poleScreen_rayDir_out, Prod.mk.injEq] at h'
    linear_combination -(outward x.isLeft * K) * h'.1 - h'.2 + (K * outward out) * hoo x.isLeft
  -- a straight part of a side
  have hsd : ∀ out {t d μ a b : ℝ}, d ∈ Ioc (0 : ℝ) (1 / 3) → 0 < μ → 0 < b →
      R (leg (outLeg x out) t) = d • rayDir (outLeg x out) →
      fderiv ℝ R (leg (outLeg x out) t) (deriv (leg (outLeg x out)) t) =
        μ • rayDir (outLeg x out) →
      fderiv ℝ R (leg (outLeg x out) t) (legFraming (outLeg x out) t) =
        a • rayDir (outLeg x out) + b • faceFraming (outLeg x out) →
      0 < outward out * U (outLeg x out) t ∧
        0 < outward out * deriv (U (outLeg x out)) t ∧
        (R₁ < d → 2 * w < outward out * U (outLeg x out) t) := by
    intro out t d μ a b hd hμ hb e₁ e₂ e₃
    obtain ⟨-, -, hfar, hnr⟩ := hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃
    rcases le_or_gt d R₁ with hdR | hdR
    · obtain ⟨hU, -, -, hU', -⟩ := hnr hdR
      rw [hβP] at hU hU'
      have key : ∀ {u c : ℝ}, 0 < c → |u - c * (|β| * outward out)| ≤ θ * c →
          0 < outward out * u := fun {u c} hc hu => by
        have hu' : |(outward out * u - c * |β|)| ≤ θ * c := by
          rw [show outward out * u - c * |β| = outward out * (u - c * (|β| * outward out)) by
            linear_combination c * |β| * hoo out, abs_mul, abs_outward, one_mul]
          exact hu
        nlinarith only [(abs_le.1 hu').1, hθβ, hc, mul_pos hc hβ]
      exact ⟨key hd.1 hU, key hμ hU', fun h' => absurd hdR h'.not_ge⟩
    · obtain ⟨hp, hU', -⟩ := hfar (by linarith)
      have hbig : 2 * w < outward out * U (outLeg x out) t := by
        have hR₁ : R₁ ∈ Icc (0 : ℝ) (1 / 3) := ⟨by linarith, by linarith⟩
        have hlt := hmono out hR₁ ⟨hd.1.le, hd.2⟩ hdR
        set v := layerScreen (regionAbove x) (rayDir (outLeg x out)) with hvdef
        have hmem : R₁ • v ∈ closedBall (0 : ℝ × ℝ × ℝ) R₁ := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR₁.1]
          exact mul_le_of_le_one_right hR₁.1 (hv _)
        have hW : v.2.2 = 1 / 4 := hWout out
        have hid : G (screenPoint x id (R₁ • v)) = screenPoint x id (R₁ • v) :=
          (hout _ (by
            show w < |(R₁ • v).2.2|
            rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul, hW, abs_of_nonneg (by linarith)]
            linarith)).self_of_nhds
        have hn := (hnear _ hmem).2.2
        rw [hid] at hn
        have h1 := ((norm_fst_le _).trans (norm_snd_le _)).trans hn
        have hn' : ‖R₁ • v‖ ≤ R₁ := mem_closedBall_zero_iff.1 hmem
        simp only [Prod.snd_sub, Prod.fst_sub, map_smul, Prod.smul_snd, Prod.smul_fst,
          smul_eq_mul, crossingCentre, Real.norm_eq_abs, crossingLinear_apply] at h1
        rw [show (v.2.1 : ℝ) = (A (rayDir (outLeg x out))).1 from rfl, hβP] at h1
        replace h1 := h1.trans (mul_le_mul_of_nonneg_left hn' he.le)
        simp only [U, crossingAcross, hp]
        refine lt_trans ?_ hlt
        have h2 : |(outward out * ((screenPoint x id (R₁ • v)).2.1 - rayPlace (.inl x)) -
            R₁ * |β|)| ≤ e * R₁ := by
          rw [show outward out * ((screenPoint x id (R₁ • v)).2.1 - rayPlace (.inl x)) - R₁ * |β|
              = outward out * ((screenPoint x id (R₁ • v)).2.1 - rayPlace (.inl x) -
                R₁ * (|β| * outward out)) by
            linear_combination R₁ * |β| * hoo out, abs_mul, abs_outward, one_mul]
          exact h1
        have he64 : e * R₁ ≤ |β| * R₁ / 64 := by nlinarith only [hθe, hθβ, hρ, hρR]
        show 2 * w < outward out * ((screenPoint x id (R₁ • v)).2.1 - rayPlace (.inl x))
        nlinarith only [(abs_le.1 h2).1, hwR', he64, hw]
      refine ⟨(mul_pos two_pos hw).trans hbig, ?_, fun _ => hbig⟩
      rw [hU', ← mul_assoc, mul_comm (outward out) μ, mul_assoc]
      exact mul_pos hμ ((crossingRay_side x ⟨hd.1.le, hd.2⟩).2 out)
  -- a straight part within two widths
  have hrd : ∀ {j} {t d μ a b : ℝ}, d ∈ Ioc (0 : ℝ) (1 / 3) → 0 < μ → 0 < b →
      R (leg j t) = d • rayDir j → fderiv ℝ R (leg j t) (deriv (leg j) t) = μ • rayDir j →
      fderiv ℝ R (leg j t) (legFraming j t) = a • rayDir j + b • faceFraming j →
      |U j t| ≤ 2 * w →
      |U j t - d * (β * (A (rayDir j)).1)| ≤ θ * d ∧
        |S j t - d * (A (rayDir j)).2| ≤ θ * d ∧
        |deriv (S j) t - μ * (A (rayDir j)).2| ≤ θ * μ := by
    intro j t d μ a b hd hμ hb e₁ e₂ e₃ hUw
    obtain ⟨-, -, hfar, hnr⟩ := hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃
    rcases le_or_gt d R₁ with hdR | hdR
    · obtain ⟨h₁, -, h₃, -, h₅, -⟩ := hnr hdR
      exact ⟨h₁, h₃, h₅⟩
    rcases rayScreen_cases x K j with ⟨hj, hP⟩ | ⟨out, rfl, -⟩
    · obtain ⟨hp, hU', hS'⟩ := hfar (by linarith)
      obtain ⟨hu, hu'⟩ := (crossingRay_side x ⟨hd.1.le, hd.2⟩).1 j hj
      have hU0 : U j t = 0 := by simp only [U, crossingAcross, hp, hu, sub_self]
      have hA2 : (A (rayDir j)).2 = (layerScreen (regionAbove x) (rayDir j)).2.2 := by
        simp only [A, poleScreen_eq_layerScreen] at hP ⊢
        rw [hP]; ring
      rw [hu', mul_zero] at hU'
      rw [hU', mul_zero, sub_zero] at hS'
      have hS0 : S j t = d * (A (rayDir j)).2 := by
        simp only [S, crossingLevel, show crossingAcross x G R j t = 0 from hU0, mul_zero,
          sub_zero, hp, hA2]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hU0, show (A (rayDir j)).1 = 0 from hP, mul_zero, mul_zero, sub_zero, abs_zero]
        exact mul_nonneg hθ0 hd.1.le
      · rw [hS0, sub_self, abs_zero]
        exact mul_nonneg hθ0 hd.1.le
      · simp only [S, hS', hA2, sub_self, abs_zero]
        positivity
    · obtain ⟨-, -, hbig⟩ := hsd out hd hμ hb e₁ e₂ e₃
      have h₂ := hbig hdR
      have h' : |outward out * U (outLeg x out) t| ≤ 2 * w := by
        rwa [abs_mul, abs_outward, one_mul]
      linarith [le_abs_self (outward out * U (outLeg x out) t)]
  have hsgn : ∀ j, (isBent (regionAbove x) x.isLeft j = false →
        1 / 4 ≤ outward (twistCorner x.isLeft j).1 * (A (rayDir j)).2) ∧
      (isBent (regionAbove x) x.isLeft j = true →
        outward (twistCorner x.isLeft j).1 * (A (rayDir j)).2 ≤ -(1 / 4)) := fun j =>
    ⟨fun hb => by have := quarter_le_legEnd hK hb; exact this,
      fun hb => ((legEnd_bent hK hb).2).2⟩
  have habs1 : ∀ (b : Bool) {z c : ℝ}, |z| ≤ c → |outward b * z| ≤ c := fun b {z c} hz => by
    rwa [abs_mul, abs_outward, one_mul]
  have hbig : ∀ {j} {t d : ℝ}, 0 < d → |S j t - d * (A (rayDir j)).2| ≤ θ * d →
      d / 8 ≤ |S j t| := fun {j t d} hd hS => by
    have hs2 := abs_le.1 ((habs1 (twistCorner x.isLeft j).1) hS)
    rw [mul_sub] at hs2
    have hle : |outward (twistCorner x.isLeft j).1 * S j t| = |S j t| := by
      rw [abs_mul, abs_outward, one_mul]
    cases hb : isBent (regionAbove x) x.isLeft j
    · have := mul_le_mul_of_nonneg_left ((hsgn j).1 hb) hd.le
      nlinarith only [this, hs2.1, le_abs_self (outward (twistCorner x.isLeft j).1 * S j t), hle,
        hθ32, hd]
    · have := mul_le_mul_of_nonneg_left ((hsgn j).2 hb) hd.le
      nlinarith only [this, hs2.2, neg_abs_le (outward (twistCorner x.isLeft j).1 * S j t), hle,
        hθ32, hd]
  -- two points with one level are both in the ball or both on straight parts
  have hboth : ∀ {j j'} {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → |U j t| ≤ 2 * w →
      |U j' t'| ≤ 2 * w → S j t = S j' t' →
      ‖layerScreen (regionAbove x) (R (leg j t))‖ < ρ ∧
          ‖layerScreen (regionAbove x) (R (leg j' t'))‖ < ρ ∨
        ∃ d d', 0 < d ∧ 0 < d' ∧ |U j t - d * (β * (A (rayDir j)).1)| ≤ θ * d ∧
          |S j t - d * (A (rayDir j)).2| ≤ θ * d ∧
          |U j' t' - d' * (β * (A (rayDir j')).1)| ≤ θ * d' ∧
          |S j' t' - d' * (A (rayDir j')).2| ≤ θ * d' ∧
          (isBent (regionAbove x) x.isLeft j' = true → ∀ t₀ ∈ Icc (0 : ℝ) 1,
            (∀ u ∈ Ico 0 t₀, 0 < outward (twistCorner x.isLeft j').1 *
              deriv (fun t => (A (R (leg j' t))).2) u) → t₀ < t') := by
    intro j j' t t' ht ht' hU hU' hSS
    by_contra hcon
    rw [not_or, not_and_or] at hcon
    obtain ⟨hnot, hrad⟩ := hcon
    rcases hlegs j t ht with h₁ | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
    · rcases hlegs j' t' ht' with h₂ | ⟨d', hd', μ', hμ', a', b', hb', f₁, f₂, f₃, -⟩
      · exact hnot.elim (fun h' => h' (hsm h₁).1) fun h' => h' (hsm h₂).1
      · rcases hnot with h' | h'
        · exact h' (hsm h₁).1
        obtain ⟨-, hS', -⟩ := hrd hd' hμ' hb' f₁ f₂ f₃ hU'
        have hρd : ρ ≤ d' := by
          rw [f₁, map_smul, norm_smul, Real.norm_of_nonneg hd'.1.le] at h'
          exact (not_lt.1 h').trans (mul_le_of_le_one_right hd'.1.le (hv j'))
        have := hbig hd'.1 hS'
        rw [← hSS] at this
        linarith [(hsm h₁).2.2.2.2]
    · obtain ⟨g₁, g₂, -⟩ := hrd hd hμ hb e₁ e₂ e₃ hU
      rcases hlegs j' t' ht' with h₂ | ⟨d', hd', μ', hμ', a', b', hb', f₁, f₂, f₃, hbef⟩
      · rcases hnot with h' | h'
        · have hρd : ρ ≤ d := by
            rw [e₁, map_smul, norm_smul, Real.norm_of_nonneg hd.1.le] at h'
            exact (not_lt.1 h').trans (mul_le_of_le_one_right hd.1.le (hv j))
          have := hbig hd.1 g₂
          rw [hSS] at this
          linarith [(hsm h₂).2.2.2.2]
        · exact h' (hsm h₂).1
      · obtain ⟨k₁, k₂, -⟩ := hrd hd' hμ' hb' f₁ f₂ f₃ hU'
        exact hrad ⟨d, d', hd.1, hd'.1, g₁, g₂, k₁, k₂, hbef⟩
  -- the order on straight parts
  have hside : ∀ out {u u' S₀ d d' : ℝ}, 0 < d → 0 < d' →
      |u - d * (β * (A (rayDir (outLeg x out))).1)| ≤ θ * d →
      |S₀ - d * (A (rayDir (outLeg x out))).2| ≤ θ * d →
      |u'| ≤ θ * d' → d' / 8 ≤ |S₀| → 0 < outward out * (u - u') := by
    intro out u u' S₀ d d' hd hd' hu hS hu' hS'
    rw [hβP] at hu
    simp only [A, poleScreen_rayDir_out] at hS
    have h1 : d' / 8 ≤ (K + 1) * d := by
      refine hS'.trans ?_
      have := (abs_sub_abs_le_abs_sub S₀ _).trans hS
      have h' : |d * (1 / 4 - K * outward out)| ≤ d * (K + 1 / 4) := by
        rw [abs_mul, abs_of_pos hd]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) hd.le
        cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith
      nlinarith only [this, h', hθ32, hd]
    have hu₂ : |(outward out * u - d * |β|)| ≤ θ * d := by
      rw [show outward out * u - d * |β| = outward out * (u - d * (|β| * outward out)) by
        linear_combination d * |β| * hoo out, abs_mul, abs_outward, one_mul]
      exact hu
    have hu₃ := (abs_le.1 ((habs1 out) hu')).2
    nlinarith only [(abs_le.1 hu₂).1, hu₃, hθ0, hd, hβ, mul_le_mul_of_nonneg_left h1 hθ0,
      mul_le_mul_of_nonneg_left hθK hd.le, mul_le_mul_of_nonneg_left hθβ hd.le,
      mul_pos hd hβ]
  have hzero : ∀ j, j = oldLeg x ∨ j = freshLeg x → (A (rayDir j)).1 = 0 := fun j hj => by
    rcases hj with rfl | rfl
    · simp only [A, poleScreen_rayDir_old]
    · simp only [A, poleScreen_rayDir_fresh]
  have hvv : ∀ {j} {u d : ℝ}, (j = oldLeg x ∨ j = freshLeg x) →
      |u - d * (β * (A (rayDir j)).1)| ≤ θ * d → |u| ≤ θ * d := fun {j u d} hj hu => by
    rwa [hzero j hj, mul_zero, mul_zero, sub_zero] at hu
  -- signs of the levels on straight parts
  have hS₀ : (A (rayDir (oldLeg x))).2 = 1 / 4 ∧ (A (rayDir (freshLeg x))).2 = -(3 / 4) ∧
      ∀ out, 3 / 4 ≤ -(outward out * (A (rayDir (outLeg x out))).2) ∨
        out = false ∧ 3 / 4 ≤ (A (rayDir (outLeg x out))).2 := by
    refine ⟨by simp only [A, poleScreen_rayDir_old], by simp only [A, poleScreen_rayDir_fresh],
      fun out => ?_⟩
    simp only [A, poleScreen_rayDir_out]
    cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true]
    · exact .inr ⟨trivial, by linarith⟩
    · exact .inl (by linarith)
  have hpair : ∀ {j j'} {t t' : ℝ}, FieldTheoryResults.Orbifold.isRight j = false →
      FieldTheoryResults.Orbifold.isRight j' = true → ∀ {d d' : ℝ}, 0 < d → 0 < d' → S j t = S j' t' →
      |U j t - d * (β * (A (rayDir j)).1)| ≤ θ * d →
      |S j t - d * (A (rayDir j)).2| ≤ θ * d →
      |U j' t' - d' * (β * (A (rayDir j')).1)| ≤ θ * d' →
      |S j' t' - d' * (A (rayDir j')).2| ≤ θ * d' → U j t < U j' t' := by
    intro j j' t t' hj hj' d d' hd hd' e u₁ s₁ u₂ s₂
    have b₁ := hbig hd s₁
    have b₂ := hbig hd' s₂
    have hp : ∀ {z c S₀ : ℝ}, 0 < c → 0 < S₀ → 1 / 4 ≤ S₀ → |z - c * S₀| ≤ θ * c → 0 < z :=
      fun {z c S₀} hc _ h4 hz => by nlinarith only [(abs_le.1 hz).1, h4, hc, hθ32]
    have hn : ∀ {z c S₀ : ℝ}, 0 < c → S₀ ≤ -(1 / 4) → |z - c * S₀| ≤ θ * c → z < 0 :=
      fun {z c S₀} hc h4 hz => by nlinarith only [(abs_le.1 hz).2, h4, hc, hθ32]
    have sF : ∀ {z c : ℝ}, 0 < c → |z - c * (A (rayDir (freshLeg x))).2| ≤ θ * c → z < 0 :=
      fun hc hz => hn hc (by rw [hS₀.2.1]; norm_num) hz
    have sO : ∀ {z c : ℝ}, 0 < c → |z - c * (A (rayDir (oldLeg x))).2| ≤ θ * c → 0 < z :=
      fun hc hz => hp hc (by rw [hS₀.1]; norm_num) (by rw [hS₀.1]) hz
    have sR : ∀ {z c : ℝ}, 0 < c → |z - c * (A (rayDir (outLeg x true))).2| ≤ θ * c → z < 0 :=
      fun hc hz => hn hc (by
        simp only [A, poleScreen_rayDir_out, outward, if_true]; linarith) hz
    have sL : ∀ {z c : ℝ}, 0 < c → |z - c * (A (rayDir (outLeg x false))).2| ≤ θ * c → 0 < z :=
      fun hc hz => hp hc (by
        simp only [A, poleScreen_rayDir_out, outward, Bool.false_eq_true, if_false]; linarith)
        (by simp only [A, poleScreen_rayDir_out, outward, Bool.false_eq_true, if_false]; linarith)
        hz
    rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
    · rw [isRight_old] at hj; exact absurd hj Bool.noConfusion
    · rcases crossingLeg_cases x j' with rfl | rfl | rfl | rfl
      · linarith [sF hd s₁, sO hd' s₂]
      · rw [isRight_fresh] at hj'; exact absurd hj' Bool.noConfusion
      · linarith [sF hd s₁, sL hd' s₂]
      · have := hside true hd' hd u₂ s₂ (hvv (.inr rfl) u₁) (e ▸ b₁)
        simpa [outward] using this
    all_goals rcases crossingLeg_cases x j' with rfl | rfl | rfl | rfl
    · have := hside false hd hd' u₁ s₁ (hvv (.inl rfl) u₂) (e ▸ b₂)
      simp only [outward, Bool.false_eq_true, if_false] at this
      linarith
    · linarith [sL hd s₁, sF hd' s₂]
    · rw [hj] at hj'; exact absurd hj' Bool.noConfusion
    · linarith [sL hd s₁, sR hd' s₂]
    · linarith [sR hd s₁, sO hd' s₂]
    · rw [isRight_fresh] at hj'; exact absurd hj' Bool.noConfusion
    · linarith [sR hd s₁, sL hd' s₂]
    · rw [hj] at hj'; exact absurd hj' Bool.noConfusion
  have hcorner : ∀ j (z : ℝ), outward (FieldTheoryResults.Orbifold.isRight j) * (β * z) =
      |β| * (outward (twistCorner x.isLeft j).2 * z) := fun j z => by
    linear_combination z * outward_isRight_mul x j
  refine ⟨fun j t ht => ?_, fun j t ht => ?_, fun j hj t ht => ?_, fun out t ht => ?_,
    fun out t ht hUw => ?_, fun j hj t ht hUw => ?_, fun j hj => ?_,
    fun j j' hj hj' t ht t' ht' hU hU' e => ?_, fun p hp => ?_⟩
  · rcases hlegs j t ht with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
    · refine hGs.contDiffAt.comp t (ContDiffAt.comp t (g := screenPoint x id) ?_
        ((layerScreen (regionAbove x)).contDiff.comp
          (hRs.comp (DualModel.contDiff_leg j))).contDiffAt)
      exact (hnear _ (mem_closedBall_zero_iff.2 ((hsm hsmall).1.le.trans hρR))).1
    · exact (hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃).1
  · rcases hlegs j t ht with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
    · right
      have hev := (crossingPath_of_affine (K := K) hRs haff (hsm hsmall).1).1
      rw [hev.fderiv_eq]
      have hd' : HasFDerivAt (fun p => crossingCentre x +
          crossingLinear x (layerScreen (regionAbove x) (R p))) _ (leg j t) :=
        ((crossingLinear x).hasFDerivAt.comp (leg j t)
          ((layerScreen (regionAbove x)).toContinuousLinearMap.hasFDerivAt.comp (leg j t)
            ((hRs.differentiable (by simp)) _).hasFDerivAt)).const_add _
      rw [hd'.fderiv]
      refine IsSeen.map (IsSeen.of_poleChart (i := x.isLeft) (K := K) ?_) (crossingLinear x)
        (κ := 1 / 16) (by norm_num) (by simp [crossingLinear_apply]) fun v hv => ?_
      · rw [isSeen_iff]
        refine ⟨fun h0 => h.immersed j t ht ?_, h.framed j t ht⟩
        exact ((((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (poleChart (regionAbove x) x.isLeft K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).hasFDerivAt.comp
          (leg j t) ((hRs.differentiable (by simp)) _).hasFDerivAt).comp_hasDerivAt t
            ((DualModel.contDiff_leg j).differentiable (by simp) t).hasDerivAt).deriv.trans h0
      · simp only [crossingLinear_apply, Prod.mk_eq_zero, mul_eq_zero] at hv
        exact Prod.ext (hv.1.resolve_left (abs_pos.1 hβ)) hv.2
    · exact (hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃).2.1
  · rcases hlegs j t ht with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
    · exact ⟨(hsm hsmall).2.1, fun h' => absurd h' (hsm hsmall).2.2.1.not_ge⟩
    obtain ⟨-, -, hfar, hnr⟩ := hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃
    rcases le_or_gt d (4 * w) with hdw | hdw
    · obtain ⟨h₁, h₂, -⟩ := hnr (by linarith)
      have hu := hvv hj h₁
      refine ⟨hu.trans_lt (by nlinarith only [hdw, hθ32, hd.1, hw]), fun h' => absurd h' ?_⟩
      have hW : |(layerScreen (regionAbove x) (rayDir j)).2.2| ≤ 1 :=
        ((norm_snd_le _).trans (norm_snd_le _)).trans (hv j)
      refine not_le.2 ((abs_sub_abs_le_abs_sub _ _).trans h₂ |> fun h'' => ?_)
      rw [abs_mul, abs_of_pos hd.1] at h''
      nlinarith only [h'', hW, hdw, hθ32, hw200, hd.1, hw]
    · obtain ⟨hp, hU', -⟩ := hfar hdw
      obtain ⟨hu, hu'⟩ := (crossingRay_side x ⟨hd.1.le, hd.2⟩).1 j hj
      rw [hu', mul_zero] at hU'
      refine ⟨?_, fun _ => ⟨?_, hU'⟩⟩ <;>
        simp only [crossingAcross, hp, hu, sub_self, abs_zero, hw]
  · rcases hlegs _ t ht with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
    · exact .inl (hsm hsmall).2.1
    obtain ⟨h₁, h₂, -⟩ := hsd out hd hμ hb e₁ e₂ e₃
    rcases lt_or_ge (|crossingAcross x G R (outLeg x out) t|) w with h' | h'
    · exact .inl h'
    refine .inr ⟨by rwa [← abs_of_pos h₁, abs_mul, abs_outward, one_mul], h₂, ?_⟩
    obtain ⟨-, -, hfar, hnr⟩ := hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃
    rcases le_or_gt d R₁ with hdR | hdR
    · obtain ⟨-, -, -, -, -, h₆⟩ := hnr hdR
      rw [hWout] at h₆
      nlinarith only [(abs_le.1 h₆).1, hθ32, hμ]
    · obtain ⟨-, -, hS'⟩ := hfar (by linarith)
      rw [hWout] at hS'
      have hd' : DifferentiableAt ℝ (crossingPath x G R (outLeg x out)) t :=
        (hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃).1.differentiableAt (by simp)
      obtain ⟨hu, hl⟩ := hasDerivAt_crossingLevel (K := K) hd'.hasDerivAt
      rw [hl.deriv, hu.deriv] at hS'
      rw [(show HasDerivAt (fun t => (crossingPath x G R (outLeg x out) t).2.2)
        (deriv (crossingPath x G R (outLeg x out)) t).2.2 t from
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
            hd'.hasDerivAt).deriv]
      linarith only [hS', hμ]
  · rcases hlegs _ t ht with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
    · exact ⟨(hsm hsmall).2.2.1, fun h' => absurd (hsm hsmall).2.1 h'.not_gt⟩
    have hdR : d ≤ R₁ := not_lt.1 fun h' => by
      have h₂ := (hsd out hd hμ hb e₁ e₂ e₃).2.2 h'
      have h₃ : |outward out * U (outLeg x out) t| ≤ 2 * w := habs1 out hUw
      linarith [le_abs_self (outward out * U (outLeg x out) t)]
    obtain ⟨h₁, h₂, h₃, -⟩ := (hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃).2.2.2 hdR
    rw [hβP] at h₁
    have h₁' : |(outward out * crossingAcross x G R (outLeg x out) t - d * |β|)| ≤ θ * d := by
      rw [show outward out * crossingAcross x G R (outLeg x out) t - d * |β| = outward out *
          (crossingAcross x G R (outLeg x out) t - d * (|β| * outward out)) by
        linear_combination d * |β| * hoo out, abs_mul, abs_outward, one_mul]
      exact h₁
    have hUa := abs_le.1 ((habs1 out) hUw)
    have hdw : d * |β| ≤ 4 * w := by
      nlinarith only [(abs_le.1 h₁').1, hUa.2, hθβ, hd.1, hw]
    have hd24 : d ≤ 1 / 24 := le_of_mul_le_mul_right (by linarith) hβ
    refine ⟨?_, fun hwU => ?_⟩
    · have h'' := (abs_sub_abs_le_abs_sub _ _).trans h₂
      rw [abs_mul, abs_of_pos hd.1, hWout, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h''
      nlinarith only [h'', hd24, hθ32, hd.1]
    · have hlow : w ≤ 2 * (d * |β|) := by
        have : |crossingAcross x G R (outLeg x out) t| =
            |outward out * crossingAcross x G R (outLeg x out) t| := by
          rw [abs_mul, abs_outward, one_mul]
        nlinarith only [this, hwU, abs_sub_abs_le_abs_sub
          (outward out * crossingAcross x G R (outLeg x out) t) (d * |β|), h₁', hd.1,
          abs_of_nonneg (mul_nonneg hd.1.le hβ.le), mul_le_mul_of_nonneg_left hθβ hd.1.le,
          mul_pos hd.1 hβ]
      have h3 := abs_le.1 ((habs1 out) h₃)
      simp only [poleScreen_rayDir_out] at h3
      have hS3 : 3 / 4 * d ≤ -(outward out * (d * (1 / 4 - K * outward out))) := by
        cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
          nlinarith only [hK, hd.1]
      have hmd : m ≤ d / 2 := le_of_mul_le_mul_right (by linarith only [hmw, hlow]) hβ
      nlinarith only [h3.2, hS3, mul_le_mul_of_nonneg_right hθ32 hd.1.le, hd.1, hmd]
  · rcases hlegs j t ht with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
    · obtain ⟨-, h₂, h₃, -⟩ := hex (hsm hsmall).1
      simp only [S] at h₂ h₃
      rw [h₂, h₃]
      exact h.straight j hj t ht
    obtain ⟨-, h₂, h₃⟩ := hrd hd hμ hb e₁ e₂ e₃ hUw
    have h₂' := (abs_le.1 ((habs1 (twistCorner x.isLeft j).1) h₂)).1
    have h₃' := (abs_le.1 ((habs1 (twistCorner x.isLeft j).1) h₃)).1
    constructor <;> nlinarith only [(hsgn j).1 hj, h₂', h₃', hθ32, hd.1, hμ]
  · obtain ⟨t₀, ht₀, hr, -, hup, hdown, hz, h2, hfar⟩ := h.bent j hj
    have hj' : j = oldLeg x ∨ j = freshLeg x := by
      rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, absurd (isBent_out x false ▸ hj) Bool.noConfusion,
        absurd (isBent_out x true ▸ hj) Bool.noConfusion]
    have hw2 : ∀ t ∈ Icc (0 : ℝ) 1, |U j t| ≤ 2 * w := fun t ht => by
      rcases hlegs j t ht with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
      · linarith [(hsm hsmall).2.1]
      obtain ⟨-, -, hfar', hnr⟩ := hF.radial (K := K) hRs hd hμ hb e₁ e₂ e₃
      rcases le_or_gt d (4 * w) with hdw | hdw
      · exact (hvv hj' (hnr (by linarith)).1).trans (by nlinarith only [hdw, hθ32, hd.1, hw])
      · simp only [U, crossingAcross, (hfar' hdw).1,
          ((crossingRay_side x ⟨hd.1.le, hd.2⟩).1 j hj').1, sub_self, abs_zero]
        positivity
    have hbefore : ∀ t ∈ Icc 0 t₀, ‖R (leg j t)‖ ≤ s := fun t ht => by
      rcases hlegs j t ⟨ht.1, ht.2.trans ht₀.2.le⟩ with
        hsmall | ⟨d, hd, μ, hμ, a, b, hb, -, -, -, hb'⟩
      · exact hsmall
      · exact absurd ht.2 (hb' hj t₀ (Ioo_subset_Icc_self ht₀) hup).not_ge
    refine ⟨t₀, ht₀, fun t ht => ?_, fun t ht => ?_, ?_, fun t ht => ?_, fun t ht hle => ?_,
      fun j' hj'' t ht t' ht' hU' e => ?_⟩
    · rw [show deriv (crossingLevel x G R K j) t = _ from
        (hex (hsm (hbefore t ⟨ht.1, ht.2.le⟩)).1).2.2.1]
      exact hup t ht
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht.1.le, ht.2⟩
      rcases hlegs j t ht' with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
      · rw [show deriv (crossingLevel x G R K j) t = _ from (hex (hsm hsmall).1).2.2.1]
        exact hdown t ht
      obtain ⟨-, -, h₃⟩ := hrd hd hμ hb e₁ e₂ e₃ (hw2 t ht')
      have h₃' := (abs_le.1 ((habs1 (twistCorner x.isLeft j).1) h₃)).2
      simp only [S] at h₃'
      nlinarith only [(hsgn j).2 hj, h₃', hθ32, hμ]
    · rw [show iteratedDeriv 2 (crossingLevel x G R K j) t₀ = _ from
        (hex (hsm (hbefore t₀ ⟨ht₀.1.le, le_rfl⟩)).1).2.2.2]
      exact h2
    · exact (hsm (hbefore t ht)).2.2.2.1
    · by_cases hin : ‖layerScreen (regionAbove x) (R (leg j t))‖ < ρ
      · obtain ⟨h₁, h₂, -, -⟩ := hex hin
        simp only [U, S] at h₁ h₂
        rw [h₂] at hle
        rw [h₁, hcorner, mul_comm _ |β|]
        exact mul_lt_mul_of_pos_left (h.clear j hj t ht hle) hβ
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      rcases hlegs j t ht' with hsmall | ⟨d, hd, μ, hμ, a, b, hb, e₁, e₂, e₃, -⟩
      · exact absurd (hsm hsmall).1 hin
      have := hbig hd.1 (hrd hd hμ hb e₁ e₂ e₃ (hw2 t ht')).2.1
      have hρd : ρ ≤ d := by
        rw [e₁, map_smul, norm_smul, Real.norm_of_nonneg hd.1.le] at hin
        exact (not_lt.1 hin).trans (mul_le_of_le_one_right hd.1.le (hv j))
      exfalso
      simp only [S] at this
      nlinarith only [this, hle, hlam, hρd, hs.2.2, hK, hs0]
    · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht.1.le, ht.2⟩
      have ht'I : t' ∈ Icc (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans (by split_ifs <;> linarith [ht₀.2])⟩
      rcases hboth htI ht'I (hw2 t htI) hU' e.symm with
        ⟨hin, hin'⟩ | ⟨d, d', hd, hd', u₁, s₁, u₂, s₂, hb'⟩
      · obtain ⟨a₁, a₂, -, -⟩ := hex hin
        obtain ⟨b₁, b₂, -, -⟩ := hex hin'
        simp only [U, S] at a₁ a₂ b₁ b₂
        rw [a₂, b₂] at e
        rw [a₁, b₁, hcorner, hcorner]
        refine mul_lt_mul_of_pos_left ?_ hβ
        by_cases hjj : j' = j
        · subst hjj
          rw [if_pos rfl] at ht'
          rcases ht'.2.lt_or_eq with hlt | heq
          · exact hfar t' ⟨ht'.1, hlt⟩ t ht e
          · exfalso
            subst heq
            have hcd : ContDiff ℝ ∞ fun u => (A (R (leg j' u))).2 :=
              contDiff_snd.comp (contDiff_snd.comp ((poleChart _ _ K).contDiff.comp
                (hRs.comp (DualModel.contDiff_leg j'))))
            have hanti : StrictAntiOn
                (fun u => outward (twistCorner x.isLeft j').1 * (A (R (leg j' u))).2)
                (Icc t' 1) :=
              strictAntiOn_of_deriv_neg (convex_Icc _ _)
                (hcd.continuous.const_mul _ |>.continuousOn) fun u hu => by
                  rw [interior_Icc] at hu
                  rw [deriv_const_mul _ ((hcd.differentiable (by simp)) u)]
                  exact hdown u ⟨hu.1, hu.2.le⟩
            have := hanti ⟨le_rfl, ht₀.2.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
            simp only at this
            rw [e] at this
            exact lt_irrefl _ this
        · exact h.outside j j' hj hjj t htI t' ht'I e.symm
      · have hjj : j' ≠ j := fun hjj => by
          subst hjj
          rw [if_pos rfl] at ht'
          exact absurd ht'.2 (hb' hj t₀ (Ioo_subset_Icc_self ht₀) hup).not_ge
        rcases hj' with rfl | rfl
        · rw [isRight_old] at hj'' ⊢
          rcases crossingLeg_cases x j' with rfl | rfl | rfl | rfl
          · exact absurd rfl hjj
          · rw [isRight_fresh] at hj''; exact absurd hj'' Bool.noConfusion
          · have := hside false hd' hd u₂ s₂ (hvv (.inl rfl) u₁)
              (le_of_le_of_eq (hbig hd s₁) (congrArg abs e.symm))
            simp only [outward, Bool.false_eq_true, if_false, if_true, U] at this ⊢
            linarith
          · rw [isRight_out] at hj''
            rw [isBent_old] at hj
            rw [hj] at hj''
            exact absurd hj'' Bool.noConfusion
        · rw [isRight_fresh] at hj'' ⊢
          rcases crossingLeg_cases x j' with rfl | rfl | rfl | rfl
          · rw [isRight_old] at hj''; exact absurd hj'' Bool.noConfusion
          · exact absurd rfl hjj
          · rw [isRight_out] at hj''
            rw [isBent_fresh] at hj
            rw [hj] at hj''
            exact absurd hj'' Bool.noConfusion
          · have := hside true hd' hd u₂ s₂ (hvv (.inr rfl) u₁)
              (le_of_le_of_eq (hbig hd s₁) (congrArg abs e.symm))
            simp only [outward, Bool.false_eq_true, if_false, if_true, U] at this ⊢
            linarith
  · rcases hboth ht ht' hU hU' e with
      ⟨hin, hin'⟩ | ⟨d, d', hd, hd', u₁, s₁, u₂, s₂, -⟩
    swap
    · exact hpair hj hj' hd hd' e u₁ s₁ u₂ s₂
    obtain ⟨a₁, a₂, -, -⟩ := hex hin
    obtain ⟨b₁, b₂, -, -⟩ := hex hin'
    simp only [U, S] at a₁ a₂ b₁ b₂
    rw [a₂, b₂] at e
    rw [a₁, b₁]
    have key :
        outward x.isLeft * (A (R (leg j t))).1 < outward x.isLeft * (A (R (leg j' t'))).1 := by
      have hc : ∀ k, outward (twistCorner x.isLeft k).2 =
          outward x.isLeft * outward (FieldTheoryResults.Orbifold.isRight k) := fun k => by
        rw [twistCorner, outward_beq]
      cases hbj : isBent (regionAbove x) x.isLeft j
      · cases hbj' : isBent (regionAbove x) x.isLeft j'
        · by_cases htop : (twistCorner x.isLeft j).1 = (twistCorner x.isLeft j').1
          · have hai : regionAbove x = x.isLeft := by
              rcases crossingLeg_cases x j with rfl | rfl | rfl | rfl
              · rw [isRight_old] at hj; exact absurd hj Bool.noConfusion
              · rw [isBent_fresh] at hbj
                simpa using hbj
              all_goals
                by_contra hne
                have hc' : (regionAbove x != x.isLeft) = true := by simpa using hne
                rw [isRight_out, hc'] at hj
              · simp at hj
              · rcases crossingLeg_cases x j' with rfl | rfl | rfl | rfl
                · rw [isBent_old, hc'] at hbj'; exact absurd hbj' Bool.noConfusion
                · rw [isRight_fresh] at hj'; exact absurd hj' Bool.noConfusion
                · revert htop
                  simp only [crossingLeg_eq, twistCorner]
                  cases regionAbove x <;> cases x.isLeft <;> decide
                · rw [isRight_out, hc'] at hj'; simp at hj'
            cases hi : x.isLeft
            · have h1 : (twistCorner x.isLeft j').2 = false := by simp [twistCorner, hi, hj']
              have h2 : (twistCorner x.isLeft j).2 = true := by simp [twistCorner, hi, hj]
              have := h.ordered hai j' j htop.symm h1 h2 t' ht' t ht
              simp only [outward, Bool.false_eq_true, if_false, A]
              linarith
            · have h1 : (twistCorner x.isLeft j).2 = false := by simp [twistCorner, hi, hj]
              have h2 : (twistCorner x.isLeft j').2 = true := by simp [twistCorner, hi, hj']
              have := h.ordered hai j j' htop h1 h2 t ht t' ht'
              simp only [outward, if_true, A]
              linarith
          · have g₁ := (h.straight j hbj t ht).1
            have g₂ := (h.straight j' hbj' t' ht').1
            simp only [A] at e
            rw [e] at g₁
            have hneg : outward (twistCorner x.isLeft j).1 =
                -outward (twistCorner x.isLeft j').1 := by
              revert htop
              cases (twistCorner x.isLeft j).1 <;> cases (twistCorner x.isLeft j').1 <;>
                simp [outward]
            rw [hneg] at g₁
            linarith
        · have := h.outside j' j hbj'
            (fun h' => by rw [h', hbj'] at hbj; exact Bool.noConfusion hbj)
            t' ht' t ht e.symm
          rw [hc, hj'] at this
          simpa [outward] using this
      · have := h.outside j j' hbj (fun h' => by rw [h', hj] at hj'; exact Bool.noConfusion hj')
          t ht t' ht' e
        rw [hc, hj] at this
        simp only [outward, Bool.false_eq_true, if_false] at this ⊢
        linarith
    calc β * (A (R (leg j t))).1 = |β| * (outward x.isLeft * (A (R (leg j t))).1) := by
          rw [← hβι]; linear_combination -(β * (A (R (leg j t))).1) * hoo x.isLeft
      _ < |β| * (outward x.isLeft * (A (R (leg j' t'))).1) := mul_lt_mul_of_pos_left key hβ
      _ = β * (A (R (leg j' t'))).1 := by
          rw [← hβι]; linear_combination (β * (A (R (leg j' t'))).1) * hoo x.isLeft
  · have hc : Continuous fun p => ‖layerScreen (regionAbove x) (R p)‖ :=
      ((layerScreen (regionAbove x)).continuous.comp hRs.continuous).norm
    filter_upwards [(hc.tendsto p).eventually (eventually_lt_nhds
      ((hq p (hball p hp)).trans_lt hsρ))] with p' hp'
    exact haff _ (mem_closedBall_zero_iff.2 hp'.le)

end FurtherProofs.Orbifold

end

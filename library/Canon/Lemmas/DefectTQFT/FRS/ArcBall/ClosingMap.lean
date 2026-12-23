/-
The chart that makes the middle of a closed straight diagram the unit ball with an arc.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.CurveBand
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The chart of a closed straight diagram

A closed diagram made of a coupon with two legs going up, a coupon `e` on the left leg and a coupon
that ends both legs is read in space by a chart which is affine in height and in depth and an odd
profile sideways: the straight part of the left leg becomes the first axis, the coupon `e` the
rectangle of the arc in the unit ball, and everything else lies outside the ball.

## Main definitions

* `DefectTQFT.ArcBall.sideProfile`, `DefectTQFT.ArcBall.closingMap`: the profile and the chart.
* `DefectTQFT.ArcBall.leftHeight`, `DefectTQFT.ArcBall.rightHeight`: the two sides of the diagram
  as graphs over the first axis.

## Main results

* `DefectTQFT.ArcBall.image_placed_band`: the image of a vertical ribbon of the diagram.
-/

open Set Filter RibbonGraphB
open scoped Topology ContDiff

noncomputable section

universe u

namespace DefectTQFT.ArcBall

/-- The profile sideways: a quarter of the distance within `1 / 8`, beyond `4` from `1 / 4` on. -/
def sideProfile (t : ℝ) : ℝ :=
  t / 4 + 4 * smoothStep (1 / 8) (1 / 4) t

theorem contDiff_sideProfile : ContDiff ℝ ∞ sideProfile :=
  (contDiff_id.div_const 4).add (contDiff_const.mul (contDiff_smoothStep _ _))

theorem sideProfile_of_le {t : ℝ} (h : t ≤ 1 / 8) : sideProfile t = t / 4 := by
  rw [sideProfile, smoothStep_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 4) h]
  ring

theorem sideProfile_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : sideProfile t = t / 4 + 4 := by
  rw [sideProfile, smoothStep_of_ge (by norm_num : (1 / 8 : ℝ) < 1 / 4) h]
  ring

theorem deriv_sideProfile_pos (t : ℝ) : 0 < deriv sideProfile t := by
  have h2 : HasDerivAt sideProfile (1 / 4 + 4 * deriv (smoothStep (1 / 8) (1 / 4)) t) t :=
    ((hasDerivAt_id t).div_const 4).add
      ((((contDiff_smoothStep _ _).differentiable (by simp)) t).hasDerivAt.const_mul 4)
  rw [h2.deriv]
  linarith [deriv_smoothStep_nonneg (by norm_num : (1 / 8 : ℝ) < 1 / 4) t]

theorem strictMono_sideProfile : StrictMono sideProfile :=
  strictMono_of_deriv_pos deriv_sideProfile_pos

/-- The chart. -/
def closingMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (15 / 4 - 6 * p.2.2, p.1 - 1 / 2, -sideProfile (p.2.1 - 1 / 4))

theorem contDiff_closingMap : ContDiff ℝ ∞ closingMap :=
  (contDiff_const.sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).prodMk
    ((contDiff_fst.sub contDiff_const).prodMk
      (contDiff_sideProfile.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).neg)

theorem closingMap_injective : Function.Injective closingMap := fun p q h => by
  simp only [closingMap, Prod.mk.injEq, neg_inj] at h
  have h2 := strictMono_sideProfile.injective h.2.2
  exact Prod.ext (by linarith [h.2.1]) (Prod.ext (by linarith) (by linarith [h.1]))

/-- The place of a part of the diagram: affine in the second and the third coordinate. -/
def placeMap (β δ a c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, β + δ * p.2.1, a + c * p.2.2)

theorem contDiff_placeMap (β δ a c : ℝ) : ContDiff ℝ ∞ (placeMap β δ a c) := by
  unfold placeMap
  fun_prop

theorem fderiv_closingMap_placeMap_fst (β δ a c : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (closingMap ∘ placeMap β δ a c) p (1, 0, 0) = (1 : ℝ) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
  rw [one_smul, ← (((contDiff_closingMap.comp (contDiff_placeMap β δ a c)).differentiable
    (by simp)) p).lineDeriv_eq_fderiv]
  have h : (fun t : ℝ => (closingMap ∘ placeMap β δ a c) (p + t • (1, 0, 0))) =
      fun t => (closingMap ∘ placeMap β δ a c) p + t • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    funext t
    simp [closingMap, placeMap]
    ring
  rw [lineDeriv, h]
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const ((0, 1, 0) : ℝ × ℝ × ℝ)).const_add
    ((closingMap ∘ placeMap β δ a c) p)).deriv

/-- A curve in the plane of the first and third axis as a graph over the first. -/
def planeCurve (H : ℝ → ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (u, 0, H u)

theorem differentiable_planeCurve {H : ℝ → ℝ} (hH : Differentiable ℝ H) :
    Differentiable ℝ (planeCurve H) :=
  differentiable_id.prodMk ((differentiable_const _).prodMk hH)

theorem deriv_planeCurve {H : ℝ → ℝ} (hH : Differentiable ℝ H) (u : ℝ) :
    deriv (planeCurve H) u = (1, 0, deriv H u) :=
  (HasDerivAt.prodMk (hasDerivAt_id u)
    (HasDerivAt.prodMk (hasDerivAt_const u (0 : ℝ)) (hH u).hasDerivAt)).deriv

variable {C : Type u}

/-- **The image of a placed ribbon over a curve in the plane of the centres.** -/
theorem image_placed_band {β δ a c : ℝ} {y z u H : ℝ → ℝ} (hy : Differentiable ℝ y)
    (hz : Differentiable ℝ z) (hH : Differentiable ℝ H) {σ τ : ℝ} (hτ : τ * τ = 1) {I : Set ℝ}
    {X : C} (hu : ∀ s ∈ I, DifferentiableAt ℝ u s ∧ 0 < τ * deriv u s)
    (he : ∀ s ∈ I, ∀ᶠ t in 𝓝 s, 15 / 4 - 6 * (a + c * z t) = u t ∧
      -sideProfile (β + δ * y t - 1 / 4) = H (u t)) :
    pushSpace (closingMap ∘ placeMap β δ a c) ''
        curveBand (fun s => (1 / 2, y s, z s)) (1, 0, 0) σ I X =
      curveBand (planeCurve H) (0, 1, 0) (σ * τ) (u '' I) X := by
  have hM : Differentiable ℝ (closingMap ∘ placeMap β δ a c) :=
    (contDiff_closingMap.comp (contDiff_placeMap β δ a c)).differentiable (by simp)
  rw [image_curveBand (F' := ((0, 1, 0) : ℝ × ℝ × ℝ))
    (fun s _ => (differentiableAt_const _).prodMk ((hy s).prodMk (hz s))) (fun s _ => hM _)
    (fun s _ => ⟨1, one_pos, fderiv_closingMap_placeMap_fst β δ a c _⟩)]
  rw [curveBand_congr (γ' := planeCurve H ∘ u) fun s hs => ?_]
  · exact curveBand_comp hτ hu fun s _ => differentiable_planeCurve hH _
  · filter_upwards [he s hs] with t ht
    simp only [closingMap, placeMap, planeCurve, Function.comp_apply, ht.2]
    simp [ht.1]

/-- The sideways turn of the left leg, over the first axis. -/
def closingBump (u : ℝ) : ℝ :=
  1 / 8 * (1 - smoothStep (1 / 3) (2 / 3) (7 / 4 - u) + smoothStep (1 / 3) (2 / 3) (-6 - 4 * u))

/-- The left side over the first axis. -/
def leftHeight (u : ℝ) : ℝ :=
  -(closingBump u / 4)

/-- The right side over the first axis. -/
def rightHeight (u : ℝ) : ℝ :=
  closingBump u / 4 - 33 / 8

theorem contDiff_closingBump : ContDiff ℝ ∞ closingBump :=
  contDiff_const.mul ((contDiff_const.sub ((contDiff_smoothStep _ _).comp
    (contDiff_const.sub contDiff_id))).add ((contDiff_smoothStep _ _).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))))

theorem contDiff_leftHeight : ContDiff ℝ ∞ leftHeight :=
  (contDiff_closingBump.div_const 4).neg

theorem contDiff_rightHeight : ContDiff ℝ ∞ rightHeight :=
  (contDiff_closingBump.div_const 4).sub contDiff_const

theorem closingBump_eq_zero {u : ℝ} (h : u ∈ Icc (-(19 / 12) : ℝ) (13 / 12)) :
    closingBump u = 0 := by
  rw [closingBump, smoothStep_of_ge (by norm_num : (1 / 3 : ℝ) < 2 / 3)
      (show 2 / 3 ≤ 7 / 4 - u by linarith [h.2]),
    smoothStep_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3)
      (show -6 - 4 * u ≤ 1 / 3 by linarith [h.1])]
  ring

theorem closingBump_of_ge {u : ℝ} (h : -(19 / 12) ≤ u) :
    closingBump u = 1 / 8 * (1 - smoothStep (1 / 3) (2 / 3) (7 / 4 - u)) := by
  rw [closingBump, smoothStep_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3)
    (show -6 - 4 * u ≤ 1 / 3 by linarith)]
  ring

theorem closingBump_of_le {u : ℝ} (h : u ≤ 13 / 12) :
    closingBump u = 1 / 8 * smoothStep (1 / 3) (2 / 3) (-6 - 4 * u) := by
  rw [closingBump, smoothStep_of_ge (by norm_num : (1 / 3 : ℝ) < 2 / 3)
    (show 2 / 3 ≤ 7 / 4 - u by linarith)]
  ring

theorem closingBump_mem (u : ℝ) : closingBump u ∈ Icc (0 : ℝ) (1 / 8) := by
  rcases le_total u 0 with h | h
  · rw [closingBump_of_le (by linarith)]
    constructor <;> linarith [smoothStep_nonneg (1 / 3) (2 / 3) (-6 - 4 * u),
      smoothStep_le_one (1 / 3) (2 / 3) (-6 - 4 * u)]
  · rw [closingBump_of_ge (by linarith)]
    constructor <;> linarith [smoothStep_nonneg (1 / 3) (2 / 3) (7 / 4 - u),
      smoothStep_le_one (1 / 3) (2 / 3) (7 / 4 - u)]

/-- The height of the left side. -/
theorem neg_sideProfile_bump (u : ℝ) : -sideProfile (closingBump u) = leftHeight u := by
  rw [sideProfile_of_le (closingBump_mem u).2, leftHeight]

/-- The height of the right side. -/
theorem neg_sideProfile_sub_bump (u : ℝ) :
    -sideProfile (1 / 2 - closingBump u) = rightHeight u := by
  rw [sideProfile_of_ge (by linarith [(closingBump_mem u).2]), rightHeight]
  ring

end DefectTQFT.ArcBall

end

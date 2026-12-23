/-
The detour round a triple point with three positive crossings: an ambient half-twist.
-/
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.DiscArcs
import Canon.Lemmas.Diagram.FamilyIsotopy
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Reidemeister.Smooth.LocalTriple
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Reidemeister.Smooth.EventIsolated
import Canon.Lemmas.Diagram.PlaneExamples
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The detour round a triple point with three positive crossings

In a generic smooth family `F u` of links in `ℝ³` the vertical projection passes at isolated
times through a triple point, and the diagram changes there by a third Reidemeister move.  When
the three branches cross one another positively, that move is not one of the moves of a
generating set which contains only the third moves with a negative crossing.  This file replaces
the passage through such a triple point by a *detour*: another smooth family of links, with the
same two ends, whose projections never show a triple point with three positive crossings.

The detour is an ambient half-twist.  Let `Z u` be the crossing of the middle and the lower
branch near the triple point at the time `u`; it depends smoothly on `u`.  A diffeomorphism of
`ℝ³` that keeps the heights (`Diagram.spaceTwist`) rotates the horizontal planes about `Z u`,
by an angle which is constant on a small disc round `Z u` at the heights of the upper branch,
and which vanishes outside a larger disc and at the heights of the two lower branches.  The
detour applies to `F u` the twist whose angle goes from `0` up to a half-turn and back to `0`,
while `u` goes from a time `s` before the event to a time `t` after it.  The twist moves only the
upper branch, and it fixes the axis through `Z u`: so the twisted links have a triple point only
at the time of the event, and there the direction of the upper branch is reversed, which makes
its crossing with the middle branch negative.

## Main definitions

* `Diagram.planeTwist`: the twist of the plane about a centre, each circle round the centre
  being rotated by an angle that depends on its radius.
* `Diagram.spaceTwist`: the twist of space about a vertical axis, the amplitude depending on the
  height.
* `Diagram.twistLink`: the image of a link under a twist of space.
* `Diagram.IsTwistable`: the position of a set of points with respect to the cylinder of a twist
  in which the twist creates no new triple point of the projection.

## Main results

* `Diagram.vertProj_eq_of_vertProj_spaceTwist_eq`: a twist creates no new triple points.
* `Diagram.IsTripleTime.exists_detour_of_isTwistable`: the detour family, for a family in
  position for the twists.
* `Diagram.IsTripleTime.exists_isTwistable`: near a nondegenerate triple time at which the three
  branches are at different heights, the links are in position for the twists about the crossing
  of the middle and the lower branch.
* `Diagram.IsTripleTime.exists_detour`: the detour at a triple point whose upper and middle
  branch cross positively, in particular at one with three positive crossings.
-/

open scoped Manifold ContDiff
open Set Filter Topology

namespace Diagram

variable {n : ℕ}

section PlaneTwist

/-- The square of the distance of the point `q` of the plane from the point `c`, in
coordinates. -/
def sqDist (c q : EuclideanSpace ℝ (Fin 2)) : ℝ := (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2

/-- The coordinate expression `Diagram.sqDist` is the square of the distance. -/
theorem sqDist_eq (c q : EuclideanSpace ℝ (Fin 2)) : sqDist c q = dist q c ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [sqDist, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The square of the distance of a point from itself is zero. -/
theorem sqDist_self (c : EuclideanSpace ℝ (Fin 2)) : sqDist c c = 0 := by
  simp [sqDist]

/-- The twist of the plane about the centre `c` with amplitude `b` and profile `κ`: the circle
of radius `r` round `c` is rotated by the angle `b * κ (r ^ 2)`. -/
noncomputable def planeTwist (κ : ℝ → ℝ) (b : ℝ) (c q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[c 0 + Real.cos (b * κ (sqDist c q)) * (q 0 - c 0) -
      Real.sin (b * κ (sqDist c q)) * (q 1 - c 1),
    c 1 + Real.sin (b * κ (sqDist c q)) * (q 0 - c 0) +
      Real.cos (b * κ (sqDist c q)) * (q 1 - c 1)]

/-- The first coordinate of a twisted point. -/
theorem planeTwist_apply_zero (κ : ℝ → ℝ) (b : ℝ) (c q : EuclideanSpace ℝ (Fin 2)) :
    planeTwist κ b c q 0 = c 0 + Real.cos (b * κ (sqDist c q)) * (q 0 - c 0) -
      Real.sin (b * κ (sqDist c q)) * (q 1 - c 1) := by
  simp [planeTwist]

/-- The second coordinate of a twisted point. -/
theorem planeTwist_apply_one (κ : ℝ → ℝ) (b : ℝ) (c q : EuclideanSpace ℝ (Fin 2)) :
    planeTwist κ b c q 1 = c 1 + Real.sin (b * κ (sqDist c q)) * (q 0 - c 0) +
      Real.cos (b * κ (sqDist c q)) * (q 1 - c 1) := by
  simp [planeTwist]

/-- A twist about `c` keeps the distance from `c`. -/
theorem sqDist_planeTwist (κ : ℝ → ℝ) (b : ℝ) (c q : EuclideanSpace ℝ (Fin 2)) :
    sqDist c (planeTwist κ b c q) = sqDist c q := by
  simp only [sqDist, planeTwist_apply_zero, planeTwist_apply_one]
  have h := Real.cos_sq_add_sin_sq (b * κ ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2))
  linear_combination ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) * h

/-- The twist with the opposite amplitude undoes a twist. -/
theorem planeTwist_neg_planeTwist (κ : ℝ → ℝ) (b : ℝ) (c q : EuclideanSpace ℝ (Fin 2)) :
    planeTwist κ (-b) c (planeTwist κ b c q) = q := by
  have hs := sqDist_planeTwist κ b c q
  have h := Real.cos_sq_add_sin_sq (b * κ (sqDist c q))
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, planeTwist_apply_zero, hs, neg_mul, Real.cos_neg, Real.sin_neg,
      planeTwist_apply_one]
    linear_combination (q 0 - c 0) * h
  · simp only [Fin.mk_one, planeTwist_apply_one, hs, neg_mul, Real.cos_neg, Real.sin_neg,
      planeTwist_apply_zero]
    linear_combination (q 1 - c 1) * h

/-- A twist is injective. -/
theorem planeTwist_injective (κ : ℝ → ℝ) (b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (planeTwist κ b c) :=
  Function.LeftInverse.injective (planeTwist_neg_planeTwist κ b c)

/-- A twist does not move the points at which its angle vanishes. -/
theorem planeTwist_of_mul_eq_zero {κ : ℝ → ℝ} {b : ℝ} {c q : EuclideanSpace ℝ (Fin 2)}
    (h : b * κ (sqDist c q) = 0) : planeTwist κ b c q = q := by
  ext k
  fin_cases k
  · simp [planeTwist_apply_zero, h]
  · simp [planeTwist_apply_one, h]

/-- The twist with amplitude zero is the identity. -/
theorem planeTwist_zero (κ : ℝ → ℝ) (c q : EuclideanSpace ℝ (Fin 2)) :
    planeTwist κ 0 c q = q :=
  planeTwist_of_mul_eq_zero (zero_mul _)

/-- A twist fixes its centre. -/
theorem planeTwist_self (κ : ℝ → ℝ) (b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    planeTwist κ b c c = c := by
  ext k
  fin_cases k
  · simp [planeTwist_apply_zero]
  · simp [planeTwist_apply_one]

/-- Where the profile is `1`, the twist with amplitude `π` is the point reflection in the
centre. -/
theorem planeTwist_pi {κ : ℝ → ℝ} {c q : EuclideanSpace ℝ (Fin 2)} (h : κ (sqDist c q) = 1) :
    planeTwist κ Real.pi c q = c + c - q := by
  ext k
  fin_cases k
  · simp [planeTwist_apply_zero, h]
    ring
  · simp [planeTwist_apply_one, h]
    ring

/-- The twist depends smoothly on the amplitude, the centre and the point. -/
theorem contDiff_planeTwist {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      planeTwist κ x.1 x.2.1 x.2.2 := by
  have hc : ∀ k : Fin 2, ContDiff ℝ ∞
      fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => x.2.1 k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp contDiff_snd.fst
  have hq : ∀ k : Fin 2, ContDiff ℝ ∞
      fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => x.2.2 k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp contDiff_snd.snd
  have hd : ContDiff ℝ ∞
      fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => sqDist x.2.1 x.2.2 :=
    (((hq 0).sub (hc 0)).pow 2).add (((hq 1).sub (hc 1)).pow 2)
  have hang : ContDiff ℝ ∞
      fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        x.1 * κ (sqDist x.2.1 x.2.2) := contDiff_fst.mul (hκ.comp hd)
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simp only [Fin.zero_eta, planeTwist_apply_zero]
    exact ((hc 0).add ((Real.contDiff_cos.comp hang).mul ((hq 0).sub (hc 0)))).sub
      ((Real.contDiff_sin.comp hang).mul ((hq 1).sub (hc 1)))
  · simp only [Fin.mk_one, planeTwist_apply_one]
    exact ((hc 1).add ((Real.contDiff_sin.comp hang).mul ((hq 0).sub (hc 0)))).add
      ((Real.contDiff_cos.comp hang).mul ((hq 1).sub (hc 1)))

/-- A twist with a smooth profile is a smooth map of the plane. -/
theorem contDiff_planeTwist_right {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (b : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (planeTwist κ b c) :=
  (contDiff_planeTwist hκ).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The differential of a twist with a smooth profile is injective at every point. -/
theorem injective_fderiv_planeTwist {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (b : ℝ)
    (c q : EuclideanSpace ℝ (Fin 2)) : Function.Injective (fderiv ℝ (planeTwist κ b c) q) := by
  have h1 : DifferentiableAt ℝ (planeTwist κ b c) q :=
    (contDiff_planeTwist_right hκ b c).differentiable (by simp) q
  have h2 : DifferentiableAt ℝ (planeTwist κ (-b) c) (planeTwist κ b c q) :=
    (contDiff_planeTwist_right hκ (-b) c).differentiable (by simp) _
  have h3 : (planeTwist κ (-b) c) ∘ (planeTwist κ b c) = id :=
    funext fun q => planeTwist_neg_planeTwist κ b c q
  have h4 := fderiv_comp q h2 h1
  rw [h3, fderiv_id] at h4
  intro v w hvw
  have h5 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v) h4
  have h6 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T w) h4
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h5 h6
  rw [h5, h6, hvw]

end PlaneTwist

section Twist

/-- The twist of space about the vertical axis through the point `c` of the plane: at the height
`z` the plane twist with profile `κ₁` and amplitude `a * κ₂ z` is applied.  Heights are kept. -/
noncomputable def spaceTwist (κ₁ κ₂ : ℝ → ℝ) (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  liftPlane (planeTwist κ₁ (a * κ₂ (p 2)) c) p

/-- A twist of space keeps the heights. -/
theorem spaceTwist_apply_two (κ₁ κ₂ : ℝ → ℝ) (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) : spaceTwist κ₁ κ₂ a c p 2 = p 2 :=
  liftPlane_apply_two _ _

/-- The vertical projection of a twisted point is the plane twist of its projection, with the
amplitude of its height. -/
theorem vertProj_spaceTwist (κ₁ κ₂ : ℝ → ℝ) (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) :
    vertProj (spaceTwist κ₁ κ₂ a c p) = planeTwist κ₁ (a * κ₂ (p 2)) c (vertProj p) :=
  vertProj_liftPlane _ _

/-- The twist of space with the opposite amplitude undoes a twist. -/
theorem spaceTwist_neg_spaceTwist (κ₁ κ₂ : ℝ → ℝ) (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) : spaceTwist κ₁ κ₂ (-a) c (spaceTwist κ₁ κ₂ a c p) = p := by
  refine eq_of_vertProj_eq_of_height_eq ?_ ?_
  · rw [vertProj_spaceTwist, spaceTwist_apply_two, vertProj_spaceTwist, neg_mul,
      planeTwist_neg_planeTwist]
  · rw [spaceTwist_apply_two, spaceTwist_apply_two]

/-- The twist of space with amplitude zero is the identity. -/
theorem spaceTwist_zero (κ₁ κ₂ : ℝ → ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) : spaceTwist κ₁ κ₂ 0 c p = p := by
  refine eq_of_vertProj_eq_of_height_eq ?_ (spaceTwist_apply_two _ _ _ _ _)
  rw [vertProj_spaceTwist, zero_mul, planeTwist_zero]

/-- A twist of space is injective. -/
theorem spaceTwist_injective (κ₁ κ₂ : ℝ → ℝ) (a : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (spaceTwist κ₁ κ₂ a c) :=
  Function.LeftInverse.injective (spaceTwist_neg_spaceTwist κ₁ κ₂ a c)

/-- The twist of space depends smoothly on the amplitude, the centre and the point. -/
theorem contDiff_spaceTwist {κ₁ κ₂ : ℝ → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₂ : ContDiff ℝ ∞ κ₂) :
    ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) =>
      spaceTwist κ₁ κ₂ x.1 x.2.1 x.2.2 := by
  have hz : ContDiff ℝ ∞
      fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) => x.2.2 2 :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3))).comp contDiff_snd.snd
  have h1 : ContDiff ℝ ∞
      fun x : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) =>
        planeTwist κ₁ (x.1 * κ₂ (x.2.2 2)) x.2.1 (vertProj x.2.2) :=
    (contDiff_planeTwist hκ₁).comp ((contDiff_fst.mul (hκ₂.comp hz)).prodMk
      (contDiff_snd.fst.prodMk (contDiff_vertProj.comp contDiff_snd.snd)))
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [spaceTwist, liftPlane] using (contDiff_euclidean.1 h1) 0
  · simpa [spaceTwist, liftPlane] using (contDiff_euclidean.1 h1) 1
  · simpa [spaceTwist, liftPlane] using hz

/-- A twist of space with smooth profiles is a smooth map. -/
theorem contDiff_spaceTwist_right {κ₁ κ₂ : ℝ → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₂ : ContDiff ℝ ∞ κ₂)
    (a : ℝ) (c : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (spaceTwist κ₁ κ₂ a c) :=
  (contDiff_spaceTwist hκ₁ hκ₂).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The differential of a twist of space with smooth profiles is injective at every point. -/
theorem injective_fderiv_spaceTwist {κ₁ κ₂ : ℝ → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₂ : ContDiff ℝ ∞ κ₂)
    (a : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ (spaceTwist κ₁ κ₂ a c) p) := by
  have h1 : DifferentiableAt ℝ (spaceTwist κ₁ κ₂ a c) p :=
    (contDiff_spaceTwist_right hκ₁ hκ₂ a c).differentiable (by simp) p
  have h2 : DifferentiableAt ℝ (spaceTwist κ₁ κ₂ (-a) c) (spaceTwist κ₁ κ₂ a c p) :=
    (contDiff_spaceTwist_right hκ₁ hκ₂ (-a) c).differentiable (by simp) _
  have h3 : (spaceTwist κ₁ κ₂ (-a) c) ∘ (spaceTwist κ₁ κ₂ a c) = id :=
    funext fun q => spaceTwist_neg_spaceTwist κ₁ κ₂ a c q
  have h4 := fderiv_comp p h2 h1
  rw [h3, fderiv_id] at h4
  intro v w hvw
  have h5 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v) h4
  have h6 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T w) h4
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h5 h6
  rw [h5, h6, hvw]

/-- The image of a link in `ℝ³` under a twist of space with smooth profiles. -/
noncomputable def twistLink {κ₁ κ₂ : ℝ → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₂ : ContDiff ℝ ∞ κ₂)
    (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.map (spaceTwist κ₁ κ₂ a c) (contDiff_spaceTwist_right hκ₁ hκ₂ a c).contMDiff
    (spaceTwist_injective κ₁ κ₂ a c) fun x => by
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_spaceTwist hκ₁ hκ₂ a c x

/-- The components of a twisted link. -/
theorem twistLink_apply {κ₁ κ₂ : ℝ → ℝ} (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₂ : ContDiff ℝ ∞ κ₂)
    (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (l : Fin n)
    (τ : ℝ) : twistLink hκ₁ hκ₂ a c L l τ = spaceTwist κ₁ κ₂ a c (L l τ) :=
  rfl

end Twist

section Static

/-- A set `M` of points of space (the points of a link) is in position for a twist about the
vertical axis through the point `c` of the plane, of radius `r`, acting at the heights of `U₁`
and not at the heights of `U₀`: every point of `M` over the open disc of radius `r` round `c` has
its height in `U₁` or in `U₀`; two such points with heights in `U₁` and the same projection have
the same height; and two such points with heights in `U₀` and the same projection have the same
height, unless they lie over the centre `c`. -/
structure IsTwistable (M : Set (EuclideanSpace ℝ (Fin 3))) (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (U₁ U₀ : Set ℝ) : Prop where
  /-- Over the disc the heights lie in `U₁` or in `U₀`. -/
  loc : ∀ p ∈ M, sqDist c (vertProj p) < r ^ 2 → p 2 ∈ U₁ ∨ p 2 ∈ U₀
  /-- Over the disc the points with heights in `U₁` have different projections. -/
  top : ∀ p ∈ M, ∀ p' ∈ M, sqDist c (vertProj p) < r ^ 2 → p 2 ∈ U₁ → p' 2 ∈ U₁ →
    vertProj p = vertProj p' → p 2 = p' 2
  /-- Over the disc the points with heights in `U₀` have different projections, except over the
  centre. -/
  low : ∀ p ∈ M, ∀ p' ∈ M, sqDist c (vertProj p) < r ^ 2 → p 2 ∈ U₀ → p' 2 ∈ U₀ →
    vertProj p = vertProj p' → p 2 = p' 2 ∨ vertProj p = c

variable {κ₁ κ₂ : ℝ → ℝ} {r₁ r₂ r₃ : ℝ} {U₁ U₀ : Set ℝ}

/-- Near every parameter, the projection of a twisted curve is a plane twist of constant
amplitude applied to the projection of the curve, if the point of the curve over the disc of the
twist has its height where the height profile is locally constant. -/
theorem eventually_vertProj_spaceTwist (hr : r₂ < r₃) (hr₂ : 0 ≤ r₂)
    (hκ₁ : ∀ d, r₂ ^ 2 ≤ d → κ₁ d = 0) (hU₁ : IsOpen U₁) (hU₀ : IsOpen U₀)
    (h1 : ∀ z ∈ U₁, κ₂ z = 1) (h0 : ∀ z ∈ U₀, κ₂ z = 0) (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ} (hγ : ContinuousAt γ τ)
    (hloc : sqDist c (vertProj (γ τ)) < r₃ ^ 2 → γ τ 2 ∈ U₁ ∨ γ τ 2 ∈ U₀) :
    ∃ b : ℝ, ∀ᶠ σ in 𝓝 τ,
      vertProj (spaceTwist κ₁ κ₂ a c (γ σ)) = planeTwist κ₁ b c (vertProj (γ σ)) := by
  have hz : ContinuousAt (fun σ => γ σ 2) τ :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3)) (n := 0)).continuous.continuousAt.comp
      hγ
  have hv : ContinuousAt (fun σ => vertProj (γ σ)) τ :=
    contDiff_vertProj.continuous.continuousAt.comp hγ
  have hd : ContinuousAt (fun σ => sqDist c (vertProj (γ σ))) τ := by
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => sqDist c q := by
      unfold sqDist
      fun_prop
    exact h2.continuousAt.comp hv
  by_cases hin : sqDist c (vertProj (γ τ)) < r₃ ^ 2
  · rcases hloc hin with h | h
    · refine ⟨a, ?_⟩
      filter_upwards [hz (hU₁.mem_nhds h)] with σ hσ
      rw [vertProj_spaceTwist, h1 _ hσ, mul_one]
    · refine ⟨0, ?_⟩
      filter_upwards [hz (hU₀.mem_nhds h)] with σ hσ
      rw [vertProj_spaceTwist, h0 _ hσ, mul_zero]
  · refine ⟨0, ?_⟩
    have h3 : r₂ ^ 2 < sqDist c (vertProj (γ τ)) :=
      lt_of_lt_of_le (pow_lt_pow_left₀ hr hr₂ two_ne_zero) (not_lt.1 hin)
    filter_upwards [hd.eventually_const_lt h3] with σ hσ
    rw [vertProj_spaceTwist, planeTwist_zero, planeTwist_of_mul_eq_zero]
    rw [hκ₁ _ hσ.le, mul_zero]

/-- A twist of space keeps the projection of a curve immersed. -/
theorem deriv_vertProj_spaceTwist_ne_zero (hκ₁s : ContDiff ℝ ∞ κ₁) (hr : r₂ < r₃) (hr₂ : 0 ≤ r₂)
    (hκ₁ : ∀ d, r₂ ^ 2 ≤ d → κ₁ d = 0) (hU₁ : IsOpen U₁) (hU₀ : IsOpen U₀)
    (h1 : ∀ z ∈ U₁, κ₂ z = 1) (h0 : ∀ z ∈ U₀, κ₂ z = 0) (a : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ} (hγ : DifferentiableAt ℝ γ τ)
    (hloc : sqDist c (vertProj (γ τ)) < r₃ ^ 2 → γ τ 2 ∈ U₁ ∨ γ τ 2 ∈ U₀)
    (h : deriv (fun σ => vertProj (γ σ)) τ ≠ 0) :
    deriv (fun σ => vertProj (spaceTwist κ₁ κ₂ a c (γ σ))) τ ≠ 0 := by
  obtain ⟨b, hb⟩ := eventually_vertProj_spaceTwist hr hr₂ hκ₁ hU₁ hU₀ h1 h0 a c hγ.continuousAt hloc
  rw [Filter.EventuallyEq.deriv_eq hb]
  have hv : DifferentiableAt ℝ (fun σ => vertProj (γ σ)) τ :=
    (contDiff_vertProj.differentiable (by simp) _).comp τ hγ
  have hcomp : deriv (fun σ => planeTwist κ₁ b c (vertProj (γ σ))) τ =
      fderiv ℝ (planeTwist κ₁ b c) (vertProj (γ τ)) (deriv (fun σ => vertProj (γ σ)) τ) :=
    fderiv_comp_deriv τ ((contDiff_planeTwist_right hκ₁s b c).differentiable (by simp) _) hv
  rw [hcomp]
  intro h0'
  exact h (injective_fderiv_planeTwist hκ₁s b c _ (h0'.trans (map_zero _).symm))

/-- Three points of a set in position for a twist, at three different heights, whose images under
the twist have the same projection, have the same projection themselves: a twist creates no new
triple points. -/
theorem vertProj_eq_of_vertProj_spaceTwist_eq (hr : r₂ < r₃) (hr₂ : 0 ≤ r₂)
    (hκ₁ : ∀ d, r₂ ^ 2 ≤ d → κ₁ d = 0) (h1 : ∀ z ∈ U₁, κ₂ z = 1) (h0 : ∀ z ∈ U₀, κ₂ z = 0)
    (a : ℝ) {c : EuclideanSpace ℝ (Fin 2)} {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsTwistable M c r₃ U₁ U₀) {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 3)} (hp₁ : p₁ ∈ M)
    (hp₂ : p₂ ∈ M) (hp₃ : p₃ ∈ M)
    (h12 : vertProj (spaceTwist κ₁ κ₂ a c p₁) = vertProj (spaceTwist κ₁ κ₂ a c p₂))
    (h23 : vertProj (spaceTwist κ₁ κ₂ a c p₂) = vertProj (spaceTwist κ₁ κ₂ a c p₃))
    (hne12 : p₁ 2 ≠ p₂ 2) (hne23 : p₂ 2 ≠ p₃ 2) (hne13 : p₁ 2 ≠ p₃ 2) :
    vertProj p₁ = vertProj p₂ ∧ vertProj p₂ = vertProj p₃ := by
  set y := vertProj (spaceTwist κ₁ κ₂ a c p₁) with hy
  have e₁ : planeTwist κ₁ (a * κ₂ (p₁ 2)) c (vertProj p₁) = y :=
    (vertProj_spaceTwist _ _ _ _ _).symm
  have e₂ : planeTwist κ₁ (a * κ₂ (p₂ 2)) c (vertProj p₂) = y := by
    rw [← vertProj_spaceTwist]
    exact h12.symm
  have e₃ : planeTwist κ₁ (a * κ₂ (p₃ 2)) c (vertProj p₃) = y := by
    rw [← vertProj_spaceTwist]
    exact (h12.trans h23).symm
  have d₁ : sqDist c (vertProj p₁) = sqDist c y := by rw [← e₁, sqDist_planeTwist]
  have d₂ : sqDist c (vertProj p₂) = sqDist c y := by rw [← e₂, sqDist_planeTwist]
  have d₃ : sqDist c (vertProj p₃) = sqDist c y := by rw [← e₃, sqDist_planeTwist]
  by_cases hd : r₂ ^ 2 ≤ sqDist c y
  · have key : ∀ p : EuclideanSpace ℝ (Fin 3),
        planeTwist κ₁ (a * κ₂ (p 2)) c (vertProj p) = y → sqDist c (vertProj p) = sqDist c y →
        vertProj p = y := by
      intro p hp hdp
      rw [← hp, planeTwist_of_mul_eq_zero]
      rw [hκ₁ _ (hdp ▸ hd), mul_zero]
    exact ⟨(key p₁ e₁ d₁).trans (key p₂ e₂ d₂).symm, (key p₂ e₂ d₂).trans (key p₃ e₃ d₃).symm⟩
  · have hd' : sqDist c y < r₃ ^ 2 :=
      lt_trans (not_le.1 hd) (pow_lt_pow_left₀ hr hr₂ two_ne_zero)
    have key : ∀ p ∈ M, planeTwist κ₁ (a * κ₂ (p 2)) c (vertProj p) = y →
        sqDist c (vertProj p) = sqDist c y →
        (p 2 ∈ U₁ ∧ planeTwist κ₁ a c (vertProj p) = y) ∨ (p 2 ∈ U₀ ∧ vertProj p = y) := by
      intro p hp hpy hdp
      rcases hM.loc p hp (hdp ▸ hd') with h | h
      · left
        refine ⟨h, ?_⟩
        rw [← hpy, h1 _ h, mul_one]
      · right
        refine ⟨h, ?_⟩
        rw [← hpy, h0 _ h, mul_zero, planeTwist_zero]
    have top2 : ∀ p ∈ M, ∀ p' ∈ M, sqDist c (vertProj p) = sqDist c y → p 2 ∈ U₁ → p' 2 ∈ U₁ →
        planeTwist κ₁ a c (vertProj p) = y → planeTwist κ₁ a c (vertProj p') = y →
        p 2 = p' 2 := by
      intro p hp p' hp' hdp hu hu' hpy hpy'
      exact hM.top p hp p' hp' (hdp ▸ hd') hu hu'
        (planeTwist_injective κ₁ a c (hpy.trans hpy'.symm))
    have low2 : ∀ p ∈ M, ∀ p' ∈ M, sqDist c (vertProj p) = sqDist c y → p 2 ∈ U₀ → p' 2 ∈ U₀ →
        vertProj p = y → vertProj p' = y → p 2 = p' 2 ∨ y = c := by
      intro p hp p' hp' hdp hu hu' hpy hpy'
      rcases hM.low p hp p' hp' (hdp ▸ hd') hu hu' (hpy.trans hpy'.symm) with h | h
      · exact Or.inl h
      · exact Or.inr (hpy ▸ h)
    have one : ∀ p : EuclideanSpace ℝ (Fin 3), planeTwist κ₁ a c (vertProj p) = y → y = c →
        vertProj p = y := by
      intro p hpy hyc
      apply planeTwist_injective κ₁ a c
      rw [hpy, hyc, planeTwist_self]
    rcases key p₁ hp₁ e₁ d₁ with ⟨u₁, y₁⟩ | ⟨u₁, y₁⟩ <;>
      rcases key p₂ hp₂ e₂ d₂ with ⟨u₂, y₂⟩ | ⟨u₂, y₂⟩ <;>
      rcases key p₃ hp₃ e₃ d₃ with ⟨u₃, y₃⟩ | ⟨u₃, y₃⟩
    · exact absurd (top2 p₁ hp₁ p₂ hp₂ d₁ u₁ u₂ y₁ y₂) hne12
    · exact absurd (top2 p₁ hp₁ p₂ hp₂ d₁ u₁ u₂ y₁ y₂) hne12
    · exact absurd (top2 p₁ hp₁ p₃ hp₃ d₁ u₁ u₃ y₁ y₃) hne13
    · rcases low2 p₂ hp₂ p₃ hp₃ d₂ u₂ u₃ y₂ y₃ with h | h
      · exact absurd h hne23
      · exact ⟨(one p₁ y₁ h).trans y₂.symm, y₂.trans y₃.symm⟩
    · exact absurd (top2 p₂ hp₂ p₃ hp₃ d₂ u₂ u₃ y₂ y₃) hne23
    · rcases low2 p₁ hp₁ p₃ hp₃ d₁ u₁ u₃ y₁ y₃ with h | h
      · exact absurd h hne13
      · exact ⟨y₁.trans (one p₂ y₂ h).symm, (one p₂ y₂ h).trans y₃.symm⟩
    · rcases low2 p₁ hp₁ p₂ hp₂ d₁ u₁ u₂ y₁ y₂ with h | h
      · exact absurd h hne12
      · exact ⟨y₁.trans y₂.symm, y₂.trans (one p₃ y₃ h).symm⟩
    · exact ⟨y₁.trans y₂.symm, y₂.trans y₃.symm⟩

/-- At a point of a curve over the centre of the twist, at a height where the twist acts, the
half-twist reverses the velocity of the projection of the curve. -/
theorem deriv_vertProj_spaceTwist_pi (hr₁ : 0 < r₁) (hκ₁ : ∀ d, d < r₁ ^ 2 → κ₁ d = 1)
    (hU₁ : IsOpen U₁) (h1 : ∀ z ∈ U₁, κ₂ z = 1) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hγ : ContinuousAt γ τ) (hz : γ τ 2 ∈ U₁) :
    deriv (fun σ => vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (γ τ)) (γ σ))) τ =
      -deriv (fun σ => vertProj (γ σ)) τ := by
  have hzc : ContinuousAt (fun σ => γ σ 2) τ :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3)) (n := 0)).continuous.continuousAt.comp
      hγ
  have hv : ContinuousAt (fun σ => vertProj (γ σ)) τ :=
    contDiff_vertProj.continuous.continuousAt.comp hγ
  have hd : ContinuousAt (fun σ => sqDist (vertProj (γ τ)) (vertProj (γ σ))) τ := by
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => sqDist (vertProj (γ τ)) q := by
      unfold sqDist
      fun_prop
    exact h2.continuousAt.comp hv
  have h3 : sqDist (vertProj (γ τ)) (vertProj (γ τ)) < r₁ ^ 2 := by
    rw [sqDist_self]
    positivity
  have h4 : (fun σ => vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (γ τ)) (γ σ))) =ᶠ[𝓝 τ]
      fun σ => (vertProj (γ τ) + vertProj (γ τ)) - vertProj (γ σ) := by
    filter_upwards [hzc (hU₁.mem_nhds hz), hd.eventually_lt_const h3] with σ hσ hσ'
    rw [vertProj_spaceTwist, h1 _ hσ, mul_one, planeTwist_pi (hκ₁ _ hσ')]
  rw [h4.deriv_eq, deriv_const_sub]

/-- At a point of a curve at a height where the twist does not act, the twist does not change
the velocity of the projection of the curve. -/
theorem deriv_vertProj_spaceTwist_of_mem (hU₀ : IsOpen U₀) (h0 : ∀ z ∈ U₀, κ₂ z = 0) (a : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hγ : ContinuousAt γ τ) (hz : γ τ 2 ∈ U₀) :
    deriv (fun σ => vertProj (spaceTwist κ₁ κ₂ a c (γ σ))) τ =
      deriv (fun σ => vertProj (γ σ)) τ := by
  have hzc : ContinuousAt (fun σ => γ σ 2) τ :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3)) (n := 0)).continuous.continuousAt.comp
      hγ
  have h4 : (fun σ => vertProj (spaceTwist κ₁ κ₂ a c (γ σ))) =ᶠ[𝓝 τ] fun σ => vertProj (γ σ) := by
    filter_upwards [hzc (hU₀.mem_nhds hz)] with σ hσ
    rw [vertProj_spaceTwist, h0 _ hσ, mul_zero, planeTwist_zero]
  exact h4.deriv_eq

end Static

section Schedule

/-- The time schedule of a detour: a smooth step, equal to `0` up to `1 / 3` and to `1` from
`2 / 3` on. -/
noncomputable def detourStep (v : ℝ) : ℝ := Real.smoothTransition (3 * v - 1)

/-- The angle schedule of a detour: a smooth bump, equal to `0` up to `0` and from `1` on, and to
`1` between `1 / 3` and `2 / 3`. -/
noncomputable def detourBump (v : ℝ) : ℝ :=
  Real.smoothTransition (3 * v) * Real.smoothTransition (3 - 3 * v)

/-- The time schedule is smooth. -/
theorem contDiff_detourStep : ContDiff ℝ ∞ detourStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The angle schedule is smooth. -/
theorem contDiff_detourBump : ContDiff ℝ ∞ detourBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The time schedule starts at `0`. -/
theorem detourStep_zero : detourStep 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The time schedule ends at `1`. -/
theorem detourStep_one : detourStep 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The angle schedule starts at `0`. -/
theorem detourBump_zero : detourBump 0 = 0 := by
  simp [detourBump]

/-- The angle schedule ends at `0`. -/
theorem detourBump_one : detourBump 1 = 0 := by
  simp [detourBump]

/-- The time schedule is nonnegative. -/
theorem detourStep_nonneg (v : ℝ) : 0 ≤ detourStep v := Real.smoothTransition.nonneg _

/-- The time schedule is at most `1`. -/
theorem detourStep_le_one (v : ℝ) : detourStep v ≤ 1 := Real.smoothTransition.le_one _

/-- While the time schedule is strictly between `0` and `1`, the angle schedule is `1`. -/
theorem detourBump_eq_one {v : ℝ} (h0 : detourStep v ≠ 0) (h1 : detourStep v ≠ 1) :
    detourBump v = 1 := by
  have h2 : 0 < 3 * v - 1 := by
    by_contra h
    exact h0 (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
  have h3 : 3 * v - 1 < 1 := by
    by_contra h
    exact h1 (Real.smoothTransition.one_of_one_le (not_lt.1 h))
  rw [detourBump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

end Schedule

section Assembly

variable {κ₁ κ₂ : ℝ → ℝ} {r₁ r₂ r₃ : ℝ} {U₁ U₀ : Set ℝ}

/-- At a nondegenerate triple time, after a half-twist about the vertical axis through the triple
point that acts at the height of the upper branch and not at the height of the middle branch,
every triple point of the projection at which the three branches are at decreasing heights shows
a negative determinant of the velocities of the upper and the middle branch, if that determinant
was positive before the twist: the half-twist reverses the upper branch. -/
theorem IsTripleTime.planeDet_spaceTwist_neg
    {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {e : ℝ} {i j k : Fin n} {s₀ t₀ r₀ : ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hp₁₂ : 0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
      (deriv (fun t => vertProj (F e j t)) t₀))
    (hr₁ : 0 < r₁) (hκ₁ : ∀ d, d < r₁ ^ 2 → κ₁ d = 1) (hU₁ : IsOpen U₁) (hU₀ : IsOpen U₀)
    (h1 : ∀ z ∈ U₁, κ₂ z = 1) (h0 : ∀ z ∈ U₀, κ₂ z = 0) (hz₁ : F e i s₀ 2 ∈ U₁)
    (hz₂ : F e j t₀ 2 ∈ U₀) {l₁ l₂ l₃ : Fin n} {τ₁ τ₂ τ₃ : ℝ}
    (e12 : vertProj (F e l₁ τ₁) = vertProj (F e l₂ τ₂))
    (e23 : vertProj (F e l₂ τ₂) = vertProj (F e l₃ τ₃))
    (hh12 : F e l₂ τ₂ 2 < F e l₁ τ₁ 2) (hh23 : F e l₃ τ₃ 2 < F e l₂ τ₂ 2) :
    planeDet
      (deriv (fun τ => vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (F e i s₀)) (F e l₁ τ))) τ₁)
      (deriv (fun τ => vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (F e i s₀)) (F e l₂ τ))) τ₂)
      < 0 := by
  have ns : ∀ {l l' : Fin n} {τ τ' : ℝ}, F e l' τ' 2 < F e l τ 2 → ¬ SameParam l l' τ τ' :=
    fun hlt hsp => (ne_of_gt hlt) (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
      (PlaneDiagram.link_apply_eq_of_sameParam (F e) hsp))
  have hx : vertProj (F e l₁ τ₁) = vertProj (F e i s₀) :=
    he.eq_of_triple l₁ l₂ l₃ τ₁ τ₂ τ₃ e12 e23 (ns hh12) (ns hh23) (ns (hh23.trans hh12))
  -- each of the three points is one of the three points of the event
  have hcase : ∀ (l : Fin n) (τ : ℝ), vertProj (F e l τ) = vertProj (F e i s₀) →
      (SameParam i l s₀ τ ∧ F e l τ 2 = F e i s₀ 2) ∨
        (SameParam j l t₀ τ ∧ F e l τ 2 = F e j t₀ 2) ∨
        (SameParam k l r₀ τ ∧ F e l τ 2 = F e k r₀ 2) := by
    intro l τ h
    rcases he.sameParam_of_eq l τ h with h' | h' | h'
    · exact Or.inl ⟨h', by rw [PlaneDiagram.link_apply_eq_of_sameParam (F e) h']⟩
    · exact Or.inr (Or.inl ⟨h', by rw [PlaneDiagram.link_apply_eq_of_sameParam (F e) h']⟩)
    · exact Or.inr (Or.inr ⟨h', by rw [PlaneDiagram.link_apply_eq_of_sameParam (F e) h']⟩)
  have c₁ := hcase l₁ τ₁ hx
  have c₂ := hcase l₂ τ₂ (e12.symm.trans hx)
  have c₃ := hcase l₃ τ₃ (e23.symm.trans (e12.symm.trans hx))
  have hs₁ : SameParam i l₁ s₀ τ₁ := by
    rcases c₁ with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rcases c₂ with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;>
        rcases c₃ with ⟨-, h''⟩ | ⟨-, h''⟩ | ⟨-, h''⟩ <;> linarith
    · rcases c₂ with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
  have hs₂ : SameParam j l₂ t₀ τ₂ := by
    rcases c₂ with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · rcases c₁ with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
    · exact h
    · rcases c₃ with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
  obtain ⟨rfl, m₁, hm₁⟩ := hs₁
  obtain ⟨rfl, m₂, hm₂⟩ := hs₂
  have hper : ∀ l : Fin n, Function.Periodic
      (fun τ => vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (F e i s₀)) (F e l τ)))
      (2 * Real.pi) := fun l τ => by
    show vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (F e i s₀)) (F e l (τ + 2 * Real.pi))) = _
    rw [(F e).periodic l τ]
  have hcont : ∀ (l : Fin n) (τ : ℝ), ContinuousAt (F e l) τ := fun l τ =>
    ((F e).contDiff l).continuous.continuousAt
  have hd : ∀ (l : Fin n) {a b : ℝ} {m : ℤ}, a - b = m * (2 * Real.pi) →
      deriv (fun τ => vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (F e i s₀)) (F e l τ))) a =
        deriv (fun τ => vertProj (spaceTwist κ₁ κ₂ Real.pi (vertProj (F e i s₀)) (F e l τ))) b :=
    fun l a b m h => by
      rw [show a = b + m * (2 * Real.pi) by linarith]
      exact (Reidemeister.periodic_deriv (hper l)).int_mul m b
  rw [← hd i hm₁, ← hd j hm₂,
    deriv_vertProj_spaceTwist_pi hr₁ hκ₁ hU₁ h1 (hcont i s₀) hz₁,
    deriv_vertProj_spaceTwist_of_mem hU₀ h0 _ _ (hcont j t₀) hz₂]
  have hneg : ∀ u w : EuclideanSpace ℝ (Fin 2), planeDet (-u) w = -planeDet u w := fun u w => by
    simp only [planeDet, PiLp.neg_apply]
    ring
  rw [hneg]
  linarith

/-- **The detour family.**  Let `F` be a smooth family of links with a nondegenerate triple time
`e` at which the upper and the middle branch cross positively, and suppose that for the times
`u` within `δ` of `e` the links `F u` are in position for a twist about a point `Z u` of the
plane that depends smoothly on `u` and is the triple point at the time `e`, and that their
projections are in general position for `u ≠ e`.  Then for `s < e < t` within `δ` of `e` the
twisted links, with the angle of the twist going from `0` to a half-turn and back while the time
goes from `s` to `t`, form a smooth family from `F s` to `F t` without positive triple points. -/
theorem IsTripleTime.exists_detour_of_isTwistable
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    {e δ : ℝ} {i j k : Fin n} {s₀ t₀ r₀ : ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hp₁₂ : 0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
      (deriv (fun t => vertProj (F e j t)) t₀))
    (hκ₁s : ContDiff ℝ ∞ κ₁) (hκ₂s : ContDiff ℝ ∞ κ₂) (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (hr : r₂ < r₃) (hκ₁_one : ∀ d, d < r₁ ^ 2 → κ₁ d = 1)
    (hκ₁_zero : ∀ d, r₂ ^ 2 ≤ d → κ₁ d = 0) (hU₁ : IsOpen U₁) (hU₀ : IsOpen U₀)
    (h1 : ∀ z ∈ U₁, κ₂ z = 1) (h0 : ∀ z ∈ U₀, κ₂ z = 0) (hz₁ : F e i s₀ 2 ∈ U₁)
    (hz₂ : F e j t₀ 2 ∈ U₀) {Z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hZ : ∀ u, |u - e| < δ → ContDiffAt ℝ ∞ Z u) (hZe : Z e = vertProj (F e i s₀))
    (htw : ∀ u, |u - e| < δ →
      IsTwistable (Set.range fun q : Fin n × ℝ => F u q.1 q.2) (Z u) r₃ U₁ U₀)
    (hgen : ∀ u, |u - e| < δ → u ≠ e →
      Reidemeister.IsGeneric (2 * Real.pi) fun l τ => vertProj (F u l τ))
    {s t : ℝ} (hs : e - δ < s) (hse : s < e) (het : e < t) (ht : t < e + δ) :
    ∃ Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 l p.2) ∧ Φ 0 = F s ∧ Φ 1 = F t ∧
        NoPositiveTriple Φ := by
  set uf : ℝ → ℝ := fun v => s + detourStep v * (t - s) with huf
  have huf_mem : ∀ v, |uf v - e| < δ := by
    intro v
    have h1 := detourStep_nonneg v
    have h2 := detourStep_le_one v
    have h3 : s ≤ uf v := by
      simp only [huf]
      nlinarith
    have h4 : uf v ≤ t := by
      simp only [huf]
      nlinarith
    rw [abs_lt]
    constructor <;> linarith
  have huf_s : ContDiff ℝ ∞ uf := contDiff_const.add (contDiff_detourStep.mul contDiff_const)
  have hcen : ContDiff ℝ ∞ fun v => Z (uf v) :=
    contDiff_iff_contDiffAt.2 fun v => (hZ (uf v) (huf_mem v)).comp v huf_s.contDiffAt
  refine ⟨fun v => twistLink hκ₁s hκ₂s (Real.pi * detourBump v) (Z (uf v)) (F (uf v)),
    fun l => ?_, ?_, ?_, ?_⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (Real.pi * detourBump p.1, Z (uf p.1), F (uf p.1) l p.2) :=
      (contDiff_const.mul (contDiff_detourBump.comp contDiff_fst)).prodMk
        ((hcen.comp contDiff_fst).prodMk
          ((hF l).comp ((huf_s.comp contDiff_fst).prodMk contDiff_snd)))
    exact (contDiff_spaceTwist hκ₁s hκ₂s).comp h2
  · refine Knot.Link.ext fun l τ => ?_
    rw [twistLink_apply, detourBump_zero, mul_zero, spaceTwist_zero]
    simp [huf, detourStep_zero]
  · refine Knot.Link.ext fun l τ => ?_
    rw [twistLink_apply, detourBump_one, mul_zero, spaceTwist_zero]
    simp [huf, detourStep_one]
  · intro v _
    have hu := huf_mem v
    have himm : ∀ l τ, deriv (fun τ => vertProj (F (uf v) l τ)) τ ≠ 0 := by
      intro l τ
      by_cases hue : uf v = e
      · rw [hue]
        exact he.deriv_ne_zero l τ
      · exact (hgen (uf v) hu hue).deriv_ne_zero l τ
    have hM := htw (uf v) hu
    have hmem : ∀ l τ, F (uf v) l τ ∈ Set.range fun q : Fin n × ℝ => F (uf v) q.1 q.2 :=
      fun l τ => ⟨(l, τ), rfl⟩
    refine ⟨fun l τ => ?_, ?_⟩
    · exact deriv_vertProj_spaceTwist_ne_zero hκ₁s hr hr₂ hκ₁_zero hU₁ hU₀ h1 h0 _ _
        (((F (uf v)).contDiff l).differentiable (by simp) τ) (hM.loc _ (hmem l τ)) (himm l τ)
    · intro l₁ l₂ l₃ τ₁ τ₂ τ₃ hq12 hq23 hh12 hh23 hdet
      simp only [twistLink_apply, spaceTwist_apply_two] at hh12 hh23
      obtain ⟨e12, e23⟩ := vertProj_eq_of_vertProj_spaceTwist_eq hr hr₂ hκ₁_zero h1 h0 _ hM
        (hmem l₁ τ₁) (hmem l₂ τ₂) (hmem l₃ τ₃) hq12 hq23 (ne_of_gt hh12) (ne_of_gt hh23)
        (ne_of_gt (hh23.trans hh12))
      by_cases hue : uf v = e
      · have hstep : detourStep v * (t - s) = e - s := by
          have := hue
          simp only [huf] at this
          linarith
        have hb : detourBump v = 1 := by
          refine detourBump_eq_one (fun h => ?_) (fun h => ?_)
          · rw [h, zero_mul] at hstep
            linarith
          · rw [h, one_mul] at hstep
            linarith
        rw [hue] at e12 e23 hh12 hh23
        have hneg := he.planeDet_spaceTwist_neg h₁₂ h₂₃ hp₁₂ hr₁ hκ₁_one hU₁ hU₀ h1 h0 hz₁ hz₂
          e12 e23 hh12 hh23
        have h3 := hdet.1
        simp only [twistLink_apply, hb, mul_one, hue, hZe] at h3
        linarith
      · rcases (hgen (uf v) hu hue).no_triple l₁ l₂ l₃ τ₁ τ₂ τ₃ e12 e23 with h | h | h
        · exact (ne_of_gt hh12) (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
            (PlaneDiagram.link_apply_eq_of_sameParam (F (uf v)) h))
        · exact (ne_of_gt hh23) (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
            (PlaneDiagram.link_apply_eq_of_sameParam (F (uf v)) h))
        · exact (ne_of_gt (hh23.trans hh12)) (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
            (PlaneDiagram.link_apply_eq_of_sameParam (F (uf v)) h))

end Assembly

section Position

/-- A continuous function of two real variables is close to its value at a point on a small
square round the point. -/
theorem exists_pos_forall_dist_lt_of_continuous {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ × ℝ → Y} (hf : Continuous f) (e p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u τ, |u - e| < η → |τ - p| < η → dist (f (u, τ)) (f (e, p)) < ε := by
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hf.continuousAt ε hε
  refine ⟨η, hη, fun u τ hu hτ => h ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt hu hτ

/-- Near a parameter at which a curve of a smooth family is immersed, the curves of the family
at nearby times are injective on a small parameter interval. -/
theorem exists_pos_forall_injOn {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2) {e p : ℝ} (h : deriv (γ e) p ≠ 0) :
    ∃ η > 0, ∀ η', 0 < η' → η' ≤ η → ∀ u, |u - e| < η' →
      Set.InjOn (γ u) (Set.Icc (p - η') (p + η')) := by
  have hV : Continuous fun z : ℝ × ℝ => deriv (fun x => γ z.1 x) z.2 :=
    Reidemeister.continuous_deriv_curve (h := fun q : ℝ × ℝ => γ q.1 q.2) (hγ.of_le (by simp))
  set m : ℝ := ‖deriv (γ e) p‖ / 2 with hm_def
  have hm : 0 < m := half_pos (norm_pos_iff.2 h)
  obtain ⟨η, hη, hclose⟩ := exists_pos_forall_dist_lt_of_continuous hV e p (ε := m / 8)
    (by positivity)
  have hclose' : ∀ u τ, |u - e| < η → |τ - p| < η →
      ‖deriv (γ u) τ - deriv (γ e) p‖ < m / 8 := fun u τ hu hτ => by
    have := hclose u τ hu hτ
    rwa [dist_eq_norm] at this
  refine ⟨η / 2, half_pos hη, fun η' hη' hle u hu t ht t' ht' heq => ?_⟩
  have hη'lt : η' < η := by linarith
  have hin : ∀ w ∈ Set.uIcc t t', |w - p| < η := by
    intro w hw
    have hw' := Set.uIcc_subset_Icc ht ht' hw
    rw [abs_lt]
    constructor <;> linarith [hw'.1, hw'.2]
  have het : |e - e| < η := by simpa using hη
  have hdiff : ∀ w, DifferentiableAt ℝ (γ u) w := fun w =>
    ((hγ.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (γ u)).differentiable
      (by simp)) w
  refine eq_of_apply_eq_of_deriv_close (γ := γ e) (P := γ u) hm ?_ ?_ ?_ heq
  · have h1 := hclose' e t het (hin t Set.left_mem_uIcc)
    have h2 : ‖deriv (γ e) p‖ = 2 * m := by rw [hm_def]; ring
    have h3 := norm_sub_norm_le (deriv (γ e) p) (deriv (γ e) t)
    rw [norm_sub_rev] at h1
    linarith
  · intro w hw
    have h1 := hclose' e w het (hin w hw)
    have h2 := hclose' e t het (hin t Set.left_mem_uIcc)
    have h3 : deriv (γ e) w - deriv (γ e) t =
        (deriv (γ e) w - deriv (γ e) p) - (deriv (γ e) t - deriv (γ e) p) := by abel
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith)
  · intro w hw
    refine ⟨hdiff w, ?_⟩
    have h1 := hclose' u w (lt_trans hu hη'lt) (hin w hw)
    have h2 := hclose' e w het (hin w hw)
    have h3 : deriv (γ u) w - deriv (γ e) w =
        (deriv (γ u) w - deriv (γ e) p) - (deriv (γ e) w - deriv (γ e) p) := by abel
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith)

/-- **Position for the twist near a triple time.**  Near a nondegenerate triple time `e` of a
smooth family of links `F` there are a radius `R` and a point `Z u` of the plane, depending
smoothly on the time `u`, the crossing of the projections of the middle and the lower branch,
such that the links `F u` are in position for a twist about `Z u` of radius `R` that acts at
the heights within `g` of the height of the upper branch and not at the heights more than `2 g`
below it; here `4 g` is at most the difference of the heights of consecutive branches at the
triple point.  At the time `e` the point `Z e` is the triple point, and at the other times near
`e` the projection is in general position. -/
theorem IsTripleTime.exists_isTwistable
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    {e : ℝ} {i j k : Fin n} {s₀ t₀ r₀ : ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    {g : ℝ} (hg : 0 < g) (hg₁ : 4 * g ≤ F e i s₀ 2 - F e j t₀ 2)
    (hg₂ : 4 * g ≤ F e j t₀ 2 - F e k r₀ 2) :
    ∃ δ > 0, ∃ R > 0, ∃ Z : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ u, |u - e| < δ → ContDiffAt ℝ ∞ Z u) ∧ Z e = vertProj (F e i s₀) ∧
      (∀ u, |u - e| < δ → IsTwistable (Set.range fun q : Fin n × ℝ => F u q.1 q.2) (Z u) R
        (Set.Ioo (F e i s₀ 2 - g) (F e i s₀ 2 + g)) (Set.Iio (F e i s₀ 2 - 2 * g))) ∧
      ∀ u, |u - e| < δ → u ≠ e →
        Reidemeister.IsGeneric (2 * Real.pi) fun l τ => vertProj (F u l τ) := by
  classical
  have hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => vertProj (F p.1 l p.2) := fun l =>
    contDiff_vertProj.comp (hF l)
  have hper : ∀ u l, Function.Periodic (fun τ => vertProj (F u l τ)) (2 * Real.pi) :=
    fun u l τ => by
      show vertProj (F u l (τ + 2 * Real.pi)) = _
      rw [(F u).periodic l τ]
  have hgen := he.eventually_isGeneric hc hper
  -- the crossing of the middle and the lower branch
  obtain ⟨zf, zf', hzfe, -, -, ρ₁, hρ₁, hzf⟩ := Reidemeister.Smooth.exists_crossing_family
    (c₁ := fun u τ => vertProj (F u j τ)) (c₂ := fun u τ => vertProj (F u k τ)) (hc j) (hc k)
    he.eq₂₃ (he.transversal j k t₀ r₀ he.eq₂₃ he.not_sameParam₂₃)
  -- the three branches and their parameter windows
  set κ : Fin 3 → Fin n := ![i, j, k] with hκ
  set τ₀ : Fin 3 → ℝ := ![s₀, t₀, r₀] with hτ₀
  have hheight : ∀ l, Continuous fun q : ℝ × ℝ => F q.1 l q.2 2 := fun l =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3)) (n := 0)).continuous.comp
      (hF l).continuous
  have hQ : ∀ b : Fin 3, ∃ η > 0, ∀ η', 0 < η' → η' ≤ η →
      (∀ u, |u - e| < η' →
        Set.InjOn (fun τ => vertProj (F u (κ b) τ)) (Set.Icc (τ₀ b - η') (τ₀ b + η'))) ∧
      ∀ u τ, |u - e| < η' → |τ - τ₀ b| < η' → |F u (κ b) τ 2 - F e (κ b) (τ₀ b) 2| < g := by
    intro b
    obtain ⟨η₁, hη₁, h1⟩ := exists_pos_forall_injOn (γ := fun u τ => vertProj (F u (κ b) τ))
      (hc (κ b)) (he.deriv_ne_zero (κ b) (τ₀ b))
    obtain ⟨η₂, hη₂, h2⟩ := exists_pos_forall_dist_lt_of_continuous (hheight (κ b)) e (τ₀ b) hg
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η' hη' hle =>
      ⟨h1 η' hη' (hle.trans (min_le_left _ _)), fun u τ hu hτ => ?_⟩⟩
    have h3 := h2 u τ (lt_of_lt_of_le hu (hle.trans (min_le_right _ _)))
      (lt_of_lt_of_le hτ (hle.trans (min_le_right _ _)))
    rwa [Real.dist_eq] at h3
  obtain ⟨ηa, hηa, ha⟩ := hQ 0
  obtain ⟨ηb, hηb, hb⟩ := hQ 1
  obtain ⟨ηc, hηc, hc'⟩ := hQ 2
  set η : ℝ := min (min ηa ηb) (min ηc ρ₁) with hη_def
  have hη : 0 < η := lt_min (lt_min hηa hηb) (lt_min hηc hρ₁)
  have hηρ : η ≤ ρ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hwin : ∀ b : Fin 3,
      (∀ u, |u - e| < η →
        Set.InjOn (fun τ => vertProj (F u (κ b) τ)) (Set.Icc (τ₀ b - η) (τ₀ b + η))) ∧
      ∀ u τ, |u - e| < η → |τ - τ₀ b| < η → |F u (κ b) τ 2 - F e (κ b) (τ₀ b) 2| < g := by
    intro b
    fin_cases b
    · exact ha η hη ((min_le_left _ _).trans (min_le_left _ _))
    · exact hb η hη ((min_le_left _ _).trans (min_le_right _ _))
    · exact hc' η hη ((min_le_right _ _).trans (min_le_left _ _))
  -- the parameters near the triple point
  have hxloc : ∀ l τ, vertProj (F e l τ) = vertProj (F e i s₀) →
      ∃ b, SameParam (κ b) l (τ₀ b) τ := by
    intro l τ h
    rcases he.sameParam_of_eq l τ h with h' | h' | h'
    · exact ⟨0, h'⟩
    · exact ⟨1, h'⟩
    · exact ⟨2, h'⟩
  obtain ⟨R, hR, hloc⟩ := exists_pos_forall_mem_closedBall_near
    (γ := fun l τ => vertProj (F e l τ))
    (fun l => (contDiff_vertProj.comp ((F e).contDiff l)).continuous) (hper e)
    (vertProj (F e i s₀)) κ τ₀ hxloc hη
  obtain ⟨η₂, hη₂, hcen⟩ := exists_pos_forall_dist_lt_of_continuous (hc j).continuous e t₀
    (ε := R / 4) (by positivity)
  set η₃ : ℝ := min η₂ η with hη₃_def
  have hη₃ : 0 < η₃ := lt_min hη₂ hη
  obtain ⟨δa, hδa, hza⟩ := hzf η hη hηρ
  obtain ⟨δb, hδb, hzb⟩ := hzf η₃ hη₃ ((min_le_right _ _).trans hηρ)
  have hclose : ∀ᶠ u in 𝓝 e, ∀ l τ, dist (vertProj (F u l τ)) (vertProj (F e l τ)) < R / 4 :=
    eventually_all.2 fun l => Reidemeister.eventually_forall_dist_lt Real.two_pi_pos
      (h := fun q : ℝ × ℝ => vertProj (F q.1 l q.2)) (hc l).continuous (fun u => hper u l) e
      (by positivity)
  obtain ⟨δc, hδc, hclose'⟩ := Metric.eventually_nhds_iff.1 hclose
  obtain ⟨δg, hδg, hgen'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hgen)
  set δ : ℝ := min (min δa δb) (min (min δc δg) η₃) with hδ_def
  have hδ : 0 < δ := lt_min (lt_min hδa hδb) (lt_min (lt_min hδc hδg) hη₃)
  have hδa' : δ ≤ δa := (min_le_left _ _).trans (min_le_left _ _)
  have hδb' : δ ≤ δb := (min_le_left _ _).trans (min_le_right _ _)
  have hδc' : δ ≤ δc := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδg' : δ ≤ δg := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδη₃ : δ ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η := hδη₃.trans (min_le_right _ _)
  have hδη₂ : δ ≤ η₂ := hδη₃.trans (min_le_left _ _)
  set Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => vertProj (F u j (zf u).1) with hZ_def
  -- the centre is close to the triple point
  have hZx : ∀ u, |u - e| < δ → dist (Z u) (vertProj (F e i s₀)) < R / 4 := by
    intro u hu
    obtain ⟨hz1, -, -, -⟩ := hzb u (lt_of_lt_of_le hu hδb')
    have h1 : |(zf u).1 - t₀| < η₂ := by
      rw [abs_lt]
      constructor <;> linarith [hz1.1, hz1.2, min_le_left η₂ η]
    have h2 := hcen u (zf u).1 (lt_of_lt_of_le hu hδη₂) h1
    rw [he.eq₁₂]
    exact h2
  -- the points of the link over the disc round the centre lie on the three branches
  have hL : ∀ u, |u - e| < δ → ∀ l τ, sqDist (Z u) (vertProj (F u l τ)) < (R / 2) ^ 2 →
      ∃ b : Fin 3, ∃ τ', F u l τ = F u (κ b) τ' ∧ |τ' - τ₀ b| < η ∧
        |F u l τ 2 - F e (κ b) (τ₀ b) 2| < g := by
    intro u hu l τ hd
    rw [sqDist_eq] at hd
    have hd' : dist (vertProj (F u l τ)) (Z u) < R / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hd
    have h1 : vertProj (F e l τ) ∈ Metric.closedBall (vertProj (F e i s₀)) R := by
      rw [Metric.mem_closedBall]
      have h2 : dist (vertProj (F u l τ)) (vertProj (F e l τ)) < R / 4 :=
        hclose' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hu hδc') l τ
      have h3 := dist_triangle (vertProj (F e l τ)) (vertProj (F u l τ)) (vertProj (F e i s₀))
      have h4 := dist_triangle (vertProj (F u l τ)) (Z u) (vertProj (F e i s₀))
      rw [dist_comm] at h2
      linarith [hZx u hu]
    obtain ⟨b, hb, m, hm⟩ := hloc l τ h1
    subst hb
    have hper' : F u (κ b) τ = F u (κ b) (τ + m * (2 * Real.pi)) :=
      (((F u).periodic (κ b)).int_mul m τ).symm
    refine ⟨b, τ + m * (2 * Real.pi), hper', hm, ?_⟩
    rw [hper']
    exact (hwin b).2 u _ (lt_of_lt_of_le hu hδη) hm
  have hsame : ∀ u, |u - e| < δ → ∀ (b : Fin 3) (τa τb : ℝ), |τa - τ₀ b| < η →
      |τb - τ₀ b| < η → vertProj (F u (κ b) τa) = vertProj (F u (κ b) τb) → τa = τb := by
    intro u hu b τa τb hτa hτb h
    have hmem : ∀ τ', |τ' - τ₀ b| < η → τ' ∈ Set.Icc (τ₀ b - η) (τ₀ b + η) := fun τ' h' => by
      rw [abs_lt] at h'
      exact ⟨by linarith, by linarith⟩
    exact (hwin b).1 u (lt_of_lt_of_le hu hδη) (hmem τa hτa) (hmem τb hτb) h
  refine ⟨δ, hδ, R / 2, half_pos hR, Z, ?_, ?_, ?_, ?_⟩
  · -- smoothness of the centre
    intro u hu
    obtain ⟨hz1, hz2, hzc, hzu⟩ := hza u (lt_of_lt_of_le hu hδa')
    have hli : LinearIndependent ℝ ![deriv (fun τ => vertProj (F u j τ)) (zf u).1,
        deriv (fun τ => vertProj (F u k τ)) (zf u).2] := by
      refine linearIndependent_of_planeDet_ne_zero ?_
      by_cases hue : u = e
      · rw [hue, hzfe]
        exact he.transversal j k t₀ r₀ he.eq₂₃ he.not_sameParam₂₃
      · have hG := hgen' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hu hδg') hue
        refine hG.transversal j k (zf u).1 (zf u).2 ⟨hzc, fun hsp => ?_⟩
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
          (PlaneDiagram.link_apply_eq_of_sameParam (F u) hsp)
        have hw1 : |(zf u).1 - t₀| < η := by
          rw [abs_lt]
          exact ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
        have hw2 : |(zf u).2 - r₀| < η := by
          rw [abs_lt]
          exact ⟨by linarith [hz2.1], by linarith [hz2.2]⟩
        have h2 := (hwin 1).2 u (zf u).1 (lt_of_lt_of_le hu hδη) hw1
        have h3 := (hwin 2).2 u (zf u).2 (lt_of_lt_of_le hu hδη) hw2
        change |F u j (zf u).1 2 - F e j t₀ 2| < g at h2
        change |F u k (zf u).2 2 - F e k r₀ 2| < g at h3
        rw [abs_lt] at h2 h3
        simp only at h1
        linarith
    obtain ⟨ψ, hψu, hψs, hψc⟩ := exists_contDiffAt_crossing
      (G := fun u l τ => vertProj (F u l τ)) hc hzc hli
    have hψbox : ∀ᶠ u' in 𝓝 u, ψ u' ∈ Set.Ioo (t₀ - η) (t₀ + η) ×ˢ Set.Ioo (r₀ - η) (r₀ + η) := by
      refine hψs.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_)
      rw [hψu]
      exact ⟨hz1, hz2⟩
    have hnear : ∀ᶠ u' in 𝓝 u, |u' - e| < δ :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hu
    have heq : zf =ᶠ[𝓝 u] ψ := by
      filter_upwards [hψc, hψbox, hnear] with u' h1 h2 h3
      obtain ⟨-, -, -, hu'⟩ := hza u' (lt_of_lt_of_le h3 hδa')
      exact (hu' (ψ u').1 (Set.Ioo_subset_Icc_self h2.1) (ψ u').2 (Set.Ioo_subset_Icc_self h2.2)
        h1).symm
    have hzs : ContDiffAt ℝ ∞ zf u := hψs.congr_of_eventuallyEq heq
    have hcomp : ContDiffAt ℝ ∞ (fun u' => vertProj (F u' j (zf u').1)) u :=
      ContDiffAt.comp (f := fun u' => (u', (zf u').1))
        (g := fun p : ℝ × ℝ => vertProj (F p.1 j p.2)) u (hc j).contDiffAt
        (contDiffAt_id.prodMk (contDiffAt_fst.comp u hzs))
    exact hcomp
  · show vertProj (F e j (zf e).1) = vertProj (F e i s₀)
    rw [hzfe]
    exact he.eq₁₂.symm
  · intro u hu
    obtain ⟨hz1, hz2, hzc, hzu⟩ := hza u (lt_of_lt_of_le hu hδa')
    have hb_top : ∀ (b : Fin 3) (h : ℝ), |h - F e (κ b) (τ₀ b) 2| < g →
        h ∈ Set.Ioo (F e i s₀ 2 - g) (F e i s₀ 2 + g) → b = 0 := by
      intro b h hband hmem
      rw [abs_lt] at hband
      fin_cases b
      · rfl
      · exfalso
        change -g < h - F e j t₀ 2 ∧ h - F e j t₀ 2 < g at hband
        linarith [hmem.1, hband.2]
      · exfalso
        change -g < h - F e k r₀ 2 ∧ h - F e k r₀ 2 < g at hband
        linarith [hmem.1, hband.2]
    have hb_low : ∀ (b : Fin 3) (h : ℝ), |h - F e (κ b) (τ₀ b) 2| < g →
        h ∈ Set.Iio (F e i s₀ 2 - 2 * g) → b = 1 ∨ b = 2 := by
      intro b h hband hmem
      rw [abs_lt] at hband
      fin_cases b
      · exfalso
        change -g < h - F e i s₀ 2 ∧ h - F e i s₀ 2 < g at hband
        have := Set.mem_Iio.1 hmem
        linarith [hband.1]
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨⟨l, τ⟩, rfl⟩ hd
      obtain ⟨b, τ', -, -, hband⟩ := hL u hu l τ hd
      rw [abs_lt] at hband
      fin_cases b
      · left
        change -g < F u l τ 2 - F e i s₀ 2 ∧ F u l τ 2 - F e i s₀ 2 < g at hband
        exact ⟨by linarith [hband.1], by linarith [hband.2]⟩
      · right
        change -g < F u l τ 2 - F e j t₀ 2 ∧ F u l τ 2 - F e j t₀ 2 < g at hband
        rw [Set.mem_Iio]
        linarith [hband.2]
      · right
        change -g < F u l τ 2 - F e k r₀ 2 ∧ F u l τ 2 - F e k r₀ 2 < g at hband
        rw [Set.mem_Iio]
        linarith [hband.2]
    · rintro p ⟨⟨l, τ⟩, rfl⟩ p' ⟨⟨l', τ''⟩, rfl⟩ hd hu₁ hu₁' hproj
      replace hproj : vertProj (F u l τ) = vertProj (F u l' τ'') := hproj
      have hd' : sqDist (Z u) (vertProj (F u l' τ'')) < (R / 2) ^ 2 := by
        rw [← hproj]
        exact hd
      obtain ⟨b, τa, heqa, hτa, hbanda⟩ := hL u hu l τ hd
      obtain ⟨b', τb, heqb, hτb, hbandb⟩ := hL u hu l' τ'' hd'
      obtain rfl := hb_top b _ hbanda hu₁
      obtain rfl := hb_top b' _ hbandb hu₁'
      have h1 : τa = τb := hsame u hu 0 τa τb hτa hτb (by rw [← heqa, ← heqb]; exact hproj)
      show F u l τ 2 = F u l' τ'' 2
      rw [heqa, heqb, h1]
    · rintro p ⟨⟨l, τ⟩, rfl⟩ p' ⟨⟨l', τ''⟩, rfl⟩ hd hu₀ hu₀' hproj
      replace hproj : vertProj (F u l τ) = vertProj (F u l' τ'') := hproj
      have hd' : sqDist (Z u) (vertProj (F u l' τ'')) < (R / 2) ^ 2 := by
        rw [← hproj]
        exact hd
      obtain ⟨b, τa, heqa, hτa, hbanda⟩ := hL u hu l τ hd
      obtain ⟨b', τb, heqb, hτb, hbandb⟩ := hL u hu l' τ'' hd'
      have hmem : ∀ (b : Fin 3) (τ' : ℝ), |τ' - τ₀ b| < η →
          τ' ∈ Set.Icc (τ₀ b - η) (τ₀ b + η) := fun b τ' h' => by
        rw [abs_lt] at h'
        exact ⟨by linarith, by linarith⟩
      rcases hb_low b _ hbanda hu₀ with rfl | rfl <;> rcases hb_low b' _ hbandb hu₀' with rfl | rfl
      · left
        have h1 : τa = τb := hsame u hu 1 τa τb hτa hτb (by rw [← heqa, ← heqb]; exact hproj)
        show F u l τ 2 = F u l' τ'' 2
        rw [heqa, heqb, h1]
      · right
        have h1 : vertProj (F u j τa) = vertProj (F u k τb) := by
          have := hproj
          rw [heqa, heqb] at this
          exact this
        have h2 := hzu τa (hmem 1 τa hτa) τb (hmem 2 τb hτb) h1
        show vertProj (F u l τ) = vertProj (F u j (zf u).1)
        rw [heqa, ← h2]
        rfl
      · right
        have h1 : vertProj (F u j τb) = vertProj (F u k τa) := by
          have := hproj.symm
          rw [heqa, heqb] at this
          exact this
        have h2 := hzu τb (hmem 1 τb hτb) τa (hmem 2 τa hτa) h1
        show vertProj (F u l τ) = vertProj (F u j (zf u).1)
        rw [hproj, heqb, ← h2]
        rfl
      · left
        have h1 : τa = τb := hsame u hu 2 τa τb hτa hτb (by rw [← heqa, ← heqb]; exact hproj)
        show F u l τ 2 = F u l' τ'' 2
        rw [heqa, heqb, h1]
  · intro u hu hue
    exact hgen' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hu hδg') hue

end Position

section Detour

/-- The detour at a triple point whose upper and middle branch cross positively, in particular
at a triple point with three positive crossings.  Let `F` be a smooth family of links with a
nondegenerate triple time `e` of the projections, the three branches at decreasing heights, the
upper one crossing the middle one positively.  Then for `s < e < t` close to `e` there is a
smooth family of links from `F s` to `F t` whose projections have no triple point with three
positive crossings: the links `F u`, for `u` from `s` to `t`, twisted about the vertical axis
through the crossing of the middle and the lower branch at the height of the upper branch, by an
angle going from `0` to a half-turn and back. -/
theorem IsTripleTime.exists_detour
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    {e : ℝ} {i j k : Fin n} {s₀ t₀ r₀ : ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hp₁₂ : 0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
      (deriv (fun t => vertProj (F e j t)) t₀)) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∃ Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 l p.2) ∧ Φ 0 = F s ∧ Φ 1 = F t ∧
          NoPositiveTriple Φ := by
  set z₁ : ℝ := F e i s₀ 2 with hz₁
  set g : ℝ := min (z₁ - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2) / 4 with hg_def
  have hg : 0 < g := by
    have : 0 < min (z₁ - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2) :=
      lt_min (sub_pos.2 h₁₂) (sub_pos.2 h₂₃)
    positivity
  have hg₁ : 4 * g ≤ z₁ - F e j t₀ 2 := by
    have := min_le_left (z₁ - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2)
    rw [hg_def]
    linarith
  have hg₂ : 4 * g ≤ F e j t₀ 2 - F e k r₀ 2 := by
    have := min_le_right (z₁ - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2)
    rw [hg_def]
    linarith
  obtain ⟨δ, hδ, R, hR, Z, hZ, hZe, htw, hgen⟩ := he.exists_isTwistable F hF hg hg₁ hg₂
  refine ⟨δ, hδ, fun s t hs hse het ht => ?_⟩
  -- the radial and the height profile of the twist
  set κ₁ : ℝ → ℝ := fun d =>
    Real.smoothTransition (((R / 2) ^ 2 - d) / ((R / 2) ^ 2 - (R / 4) ^ 2)) with hκ₁
  set κ₂ : ℝ → ℝ := fun z =>
    Real.smoothTransition ((4 * g ^ 2 - (z - z₁) ^ 2) / (3 * g ^ 2)) with hκ₂
  have hden : 0 < (R / 2) ^ 2 - (R / 4) ^ 2 := by nlinarith
  have hκ₁s : ContDiff ℝ ∞ κ₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hκ₂s : ContDiff ℝ ∞ κ₂ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  have hκ₁_one : ∀ d, d < (R / 4) ^ 2 → κ₁ d = 1 := by
    intro d hd
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hden]
    linarith
  have hκ₁_zero : ∀ d, (R / 2) ^ 2 ≤ d → κ₁ d = 0 := by
    intro d hd
    refine Real.smoothTransition.zero_of_nonpos ?_
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have h1 : ∀ z ∈ Set.Ioo (z₁ - g) (z₁ + g), κ₂ z = 1 := by
    intro z hz
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hz.1, hz.2]
  have h0 : ∀ z ∈ Set.Iio (z₁ - 2 * g), κ₂ z = 0 := by
    intro z hz
    refine Real.smoothTransition.zero_of_nonpos ?_
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have := Set.mem_Iio.1 hz
    nlinarith
  exact he.exists_detour_of_isTwistable F hF h₁₂ h₂₃ hp₁₂ hκ₁s hκ₂s (r₁ := R / 4) (r₂ := R / 2)
    (r₃ := R) (by positivity) (by positivity) (by linarith) hκ₁_one hκ₁_zero isOpen_Ioo isOpen_Iio
    h1 h0 ⟨by linarith, by linarith⟩ (Set.mem_Iio.2 (by linarith)) hZ hZe htw hgen hs hse het ht

end Detour

end Diagram

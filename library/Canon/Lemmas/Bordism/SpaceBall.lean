/-
The closed unit ball of Euclidean 3-space, and the ball with two balls removed, as bordisms
between spheres.
-/
import Canon.Lemmas.CGP.Pants.Bordism
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The 3-ball and the 3-ball with two balls removed

The closed unit ball of `ℝ³` and the closed ball of radius `4` minus two open unit balls are
bordisms of the three-dimensional theory, given by coordinates `(x, y, z)`.  This file reads
them in the Euclidean space `EuclideanSpace ℝ (Fin 3)`, the second one scaled by `1 / 4`, and
shows that the maps to Euclidean space are smooth domains: smoothness of a map into the
bordism is detected in the ambient space, in the interior by a smooth retraction and near each
boundary sphere by the radial collar.

## Main results

* `BordismB.exists_spaceBall`: a bordism from the empty surface to `S²` with an
  orientation-preserving smooth domain map onto the closed unit ball of `ℝ³`, the outgoing
  sphere being the unit sphere.
* `BordismB.exists_spaceBallMinusTwoBalls`: a bordism from `S² ⊔ S²` to `S²` with an
  orientation-preserving smooth domain map onto the closed unit ball of `ℝ³` minus the open
  balls of radius `1 / 4` about `(-1 / 2, 0, 0)` and `(1 / 2, 0, 0)`, the incoming spheres
  being `z ↦ (∓1 / 2, 0, 0) + z / 4` and the outgoing sphere the unit sphere.
-/

open Set Metric
open scoped Manifold ContDiff
open Knot (coords3)

noncomputable section

namespace Skein

/-- The square of the norm of the point of Euclidean 3-space with coordinates `p`. -/
theorem norm_sq_ofCoords3 (p : ℝ × ℝ × ℝ) :
    ‖ofCoords3 p‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  rw [Knot.norm_sq_eq_sum_three, ofCoords3_apply]
  rfl

/-- The square of the distance from the point with coordinates `p` to a point of the first
axis. -/
theorem norm_sq_ofCoords3_sub_single (p : ℝ × ℝ × ℝ) (c : ℝ) :
    ‖ofCoords3 p - EuclideanSpace.single 0 c‖ ^ 2 = (p.1 - c) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  rw [Knot.norm_sq_eq_sum_three, ofCoords3_apply]
  simp

/-- The point of Euclidean 3-space whose coordinates are those of `z` multiplied by `c`. -/
theorem ofCoords3_mul (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ofCoords3 (c * z 0, c * z 1, c * z 2) = c • z := by
  have h : ((c * z 0, c * z 1, c * z 2) : ℝ × ℝ × ℝ) = c • coords3 z := rfl
  rw [h, map_smul, ofCoords3_coords3]

/-- The point of Euclidean 3-space whose coordinates are those of `z` multiplied by `d`, moved
by `c` along the first axis. -/
theorem ofCoords3_add_mul (c d : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ofCoords3 (c + d * z 0, d * z 1, d * z 2) = EuclideanSpace.single 0 c + d • z := by
  rw [ofCoords3_apply]
  ext i
  fin_cases i <;> simp

end Skein

namespace BordismB

open Skein (ofCoords3 norm_sq_ofCoords3 norm_sq_ofCoords3_sub_single ofCoords3_mul
  ofCoords3_add_mul)

/-- The closed unit ball of Euclidean 3-space is a bordism from the empty surface to the
sphere: there are a bordism and an orientation-preserving smooth domain map from it onto the
closed unit ball which carries the outgoing sphere to the unit sphere by the inclusion. -/
theorem exists_spaceBall :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (2 + 1))),
      Manifold.IsSmoothDomain (𝓡∂ (2 + 1)) ι ∧
      W.orientation.Preserves (Manifold.Orientation.euclidean (2 + 1)) ι ∧
      Set.range ι = Metric.closedBall 0 1 ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
        ι (W.outCollar (Manifold.halfLineMk 0, z)) = z := by
  obtain ⟨W, ι, σ, ⟨hsm, hinj, hrange, hor⟩, hcol, hσι, hσsm, -⟩ :=
    CGP.UnitBall.exists_ballBordism
  have hle : ∀ w, (ι w).1 ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 ≤ 1 := fun w => by
    have h : ι w ∈ range ι := mem_range_self w
    rw [hrange] at h
    exact h
  have hinj' : Function.Injective fun w => ofCoords3 (ι w) := by
    intro w w' h
    apply hinj
    have h' := congrArg coords3 h
    simpa using h'
  refine ⟨W, fun w => ofCoords3 (ι w), ⟨hinj', ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (ofCoords3.contMDiff (n := ∞)).comp hsm
  · intro E _ _ H _ J X _ _ f x hf
    have hf' : ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ι ∘ f) x := by
      have h1 := (coords3.contMDiff (n := ∞)).contMDiffAt.comp x hf
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp
    by_cases hx : (ι (f x)).1 ^ 2 + (ι (f x)).2.1 ^ 2 + (ι (f x)).2.2 ^ 2 < 1
    · have hcont : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        fun_prop
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
        isOpen_lt hcont continuous_const
      have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ (ι (f x)) :=
        hσsm.contMDiffAt (hopen.mem_nhds hx)
      have h2 := hσ.comp x hf'
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp [hσι]
    · have heq : (ι (f x)).1 ^ 2 + (ι (f x)).2.1 ^ 2 + (ι (f x)).2.2 ^ 2 = 1 :=
        le_antisymm (hle _) (not_lt.mp hx)
      refine Manifold.contMDiffAt_of_radial_collar (c := W.outCollar)
        W.isLocalDiffeomorph_outCollar.contMDiff hinj' (a := 0) (R := 1) (s := -1)
        (ε := 1 / 8) one_pos (by norm_num) (by norm_num) ?_ ?_ J f x ?_ hf
      · intro u z hu
        refine (congrArg ofCoords3 (hcol u hu z)).trans ?_
        rw [ofCoords3_mul, zero_add]
        congr 1
        simp only [Manifold.halfLineCoord]
        ring
      · intro w
        have h1 : ‖ofCoords3 (ι w)‖ ≤ 1 := by
          have h2 := norm_sq_ofCoords3 (ι w)
          have h3 := hle w
          nlinarith [norm_nonneg (ofCoords3 (ι w))]
        rw [sub_zero]
        exact div_nonneg_of_nonpos (by linarith) (by norm_num)
      · have h1 : ‖ofCoords3 (ι (f x))‖ ^ 2 = 1 := by rw [norm_sq_ofCoords3, heq]
        rw [sub_zero]
        nlinarith [norm_nonneg (ofCoords3 (ι (f x)))]
  · intro w
    have h1 := RibbonGraphB.preserves_ofCoords3 (ι w)
    exact Manifold.Orientation.PreservesAt.comp h1 (hor w)
      ((ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  · ext v
    simp only [mem_range, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨w, rfl⟩
      have h2 := norm_sq_ofCoords3 (ι w)
      have h3 := hle w
      nlinarith [norm_nonneg (ofCoords3 (ι w))]
    · intro hv
      have h1 : coords3 v ∈ range ι := by
        rw [hrange]
        have h2 := norm_sq_ofCoords3 (coords3 v)
        rw [Skein.ofCoords3_coords3] at h2
        show (coords3 v).1 ^ 2 + (coords3 v).2.1 ^ 2 + (coords3 v).2.2 ^ 2 ≤ 1
        nlinarith [norm_nonneg v]
      obtain ⟨w, hw⟩ := h1
      exact ⟨w, by rw [hw, Skein.ofCoords3_coords3]⟩
  · intro z
    have h0 : (Manifold.halfLineMk 0).1 0 < 1 / 8 := by
      have : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) < 1 / 8
      rw [this]; norm_num
    have hz0 : (Manifold.halfLineMk 0).1 0 = 0 := by
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
      simp
    refine (congrArg ofCoords3 (hcol _ h0 z)).trans ?_
    rw [ofCoords3_mul, hz0, sub_zero, one_smul]

/-- The closed unit ball of Euclidean 3-space minus the open balls of radius `1 / 4` about
`(-1 / 2, 0, 0)` and `(1 / 2, 0, 0)` is a bordism from two spheres to the sphere: there are a
bordism and an orientation-preserving smooth domain map from it onto that set which carries
the two incoming spheres to the spheres about the holes by `z ↦ (∓1 / 2, 0, 0) + z / 4` and
the outgoing sphere to the unit sphere by the inclusion. -/
theorem exists_spaceBallMinusTwoBalls :
    ∃ (W : BordismB ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))
        (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (2 + 1))),
      Manifold.IsSmoothDomain (𝓡∂ (2 + 1)) ι ∧
      W.orientation.Preserves (Manifold.Orientation.euclidean (2 + 1)) ι ∧
      Set.range ι = Metric.closedBall 0 1 \
        (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
          Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4)) ∧
      (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
        ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) =
          EuclideanSpace.single 0 (-(1 / 2)) +
            (1 / 4 : ℝ) • (z : EuclideanSpace ℝ (Fin (2 + 1)))) ∧
      (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
        ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr z)) =
          EuclideanSpace.single 0 (1 / 2) +
            (1 / 4 : ℝ) • (z : EuclideanSpace ℝ (Fin (2 + 1)))) ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
        ι (W.outCollar (Manifold.halfLineMk 0, z)) = z := by
  obtain ⟨W, ι, σ, hsm, hinj, hrange, hor, hcol, hσι, hσsm, -⟩ :=
    CGP.Pants.exists_pantsBordism
  set P : W.carrier → EuclideanSpace ℝ (Fin 3) := fun w => ofCoords3 (ι w) with hP
  have hmem : ∀ w, (ι w).1 ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 ≤ 4 ^ 2 ∧
      1 ≤ ((ι w).1 + 2) ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 ∧
      1 ≤ ((ι w).1 - 2) ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 := fun w => by
    have h : ι w ∈ range ι := mem_range_self w
    rw [hrange] at h
    exact h
  have hn0 : ∀ w, ‖P w‖ ^ 2 = (ι w).1 ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 := fun w =>
    norm_sq_ofCoords3 _
  have hnm : ∀ w, ‖P w - EuclideanSpace.single 0 (-2)‖ ^ 2 =
      ((ι w).1 + 2) ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 := fun w => by
    rw [hP, norm_sq_ofCoords3_sub_single]
    ring
  have hnp : ∀ w, ‖P w - EuclideanSpace.single 0 2‖ ^ 2 =
      ((ι w).1 - 2) ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 := fun w =>
    norm_sq_ofCoords3_sub_single _ _
  have hPinj : Function.Injective P := by
    intro w w' h
    apply hinj
    have h' := congrArg coords3 h
    simpa [hP] using h'
  have hdetect : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
      [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X]
      [ChartedSpace H X] (f : X → W.carrier) (x : X),
      ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞ (P ∘ f) x →
        ContMDiffAt J (𝓡∂ (2 + 1)) ∞ f x := by
    intro E _ _ H _ J X _ _ f x hf
    obtain ⟨h0, hm, hp⟩ := hmem (f x)
    by_cases hx0 : (ι (f x)).1 ^ 2 + (ι (f x)).2.1 ^ 2 + (ι (f x)).2.2 ^ 2 < 4 ^ 2
    swap
    · have heq := le_antisymm h0 (not_lt.mp hx0)
      refine Manifold.contMDiffAt_of_radial_collar (c := W.outCollar)
        W.isLocalDiffeomorph_outCollar.contMDiff hPinj (a := 0) (R := 4) (s := -1)
        (ε := 1 / 32) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ J f x ?_ hf
      · intro u z hu
        refine (congrArg ofCoords3 (hcol u hu z).2.2).trans ?_
        rw [ofCoords3_mul, zero_add]
        congr 1
        simp only [Manifold.halfLineCoord]
        ring
      · intro w
        have h1 : ‖P w‖ ≤ 4 := by nlinarith [hn0 w, (hmem w).1, norm_nonneg (P w)]
        rw [sub_zero]
        exact div_nonneg_of_nonpos (by linarith) (by norm_num)
      · rw [sub_zero]
        nlinarith [hn0 (f x), norm_nonneg (P (f x))]
    by_cases hxm : 1 < ((ι (f x)).1 + 2) ^ 2 + (ι (f x)).2.1 ^ 2 + (ι (f x)).2.2 ^ 2
    swap
    · have heq := le_antisymm (not_lt.mp hxm) hm
      refine Manifold.contMDiffAt_of_radial_collar
        (c := fun q : EuclideanHalfSpace 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => W.inCollar (q.1, Sum.inl q.2))
        (W.isLocalDiffeomorph_inCollar.contMDiff.comp
          (contMDiff_fst.prodMk (ContMDiff.inl.comp contMDiff_snd)))
        hPinj (a := EuclideanSpace.single 0 (-2)) (R := 1) (s := 1) (ε := 1 / 32) one_pos
        one_ne_zero (by norm_num) ?_ ?_ J f x ?_ hf
      · intro u z hu
        refine (congrArg ofCoords3 (hcol u hu z).1).trans ?_
        rw [ofCoords3_add_mul]
        congr 2
        simp only [Manifold.halfLineCoord]
        ring
      · intro w
        rw [div_one]
        nlinarith [hnm w, (hmem w).2.1, norm_nonneg (P w - EuclideanSpace.single 0 (-2))]
      · nlinarith [hnm (f x), norm_nonneg (P (f x) - EuclideanSpace.single 0 (-2))]
    by_cases hxp : 1 < ((ι (f x)).1 - 2) ^ 2 + (ι (f x)).2.1 ^ 2 + (ι (f x)).2.2 ^ 2
    swap
    · have heq := le_antisymm (not_lt.mp hxp) hp
      refine Manifold.contMDiffAt_of_radial_collar
        (c := fun q : EuclideanHalfSpace 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => W.inCollar (q.1, Sum.inr q.2))
        (W.isLocalDiffeomorph_inCollar.contMDiff.comp
          (contMDiff_fst.prodMk (ContMDiff.inr.comp contMDiff_snd)))
        hPinj (a := EuclideanSpace.single 0 2) (R := 1) (s := 1) (ε := 1 / 32) one_pos
        one_ne_zero (by norm_num) ?_ ?_ J f x ?_ hf
      · intro u z hu
        refine (congrArg ofCoords3 (hcol u hu z).2.1).trans ?_
        rw [ofCoords3_add_mul]
        congr 2
        simp only [Manifold.halfLineCoord]
        ring
      · intro w
        rw [div_one]
        nlinarith [hnp w, (hmem w).2.2, norm_nonneg (P w - EuclideanSpace.single 0 2)]
      · nlinarith [hnp (f x), norm_nonneg (P (f x) - EuclideanSpace.single 0 2)]
    · have hf' : ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ι ∘ f) x := by
        have h1 := (coords3.contMDiff (n := ∞)).contMDiffAt.comp x hf
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
        simp [hP]
      have hc0 : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        fun_prop
      have hcm : Continuous fun p : ℝ × ℝ × ℝ => (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        fun_prop
      have hcp : Continuous fun p : ℝ × ℝ × ℝ => (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        fun_prop
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 ∧
          1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
          1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} :=
        (isOpen_lt hc0 continuous_const).inter
          ((isOpen_lt continuous_const hcm).inter (isOpen_lt continuous_const hcp))
      have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ (ι (f x)) :=
        hσsm.contMDiffAt (hopen.mem_nhds ⟨hx0, hxm, hxp⟩)
      have h2 := hσ.comp x hf'
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp [hσι]
  have hcm : EuclideanSpace.single (0 : Fin 3) (-(1 / 2) : ℝ) =
      (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (-2 : ℝ) := by
    ext i
    fin_cases i <;> simp
    norm_num
  have hcp : EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ) =
      (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (2 : ℝ) := by
    ext i
    fin_cases i <;> simp
    norm_num
  have hι' : ∀ w, ofCoords3 ((1 / 4 : ℝ) • ι w) = (1 / 4 : ℝ) • P w := fun w => map_smul _ _ _
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
    simp
  have h0' : (Manifold.halfLineMk 0).1 0 < 1 / 32 := by rw [h0]; norm_num
  refine ⟨W, fun w => ofCoords3 ((1 / 4 : ℝ) • ι w), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro w w' h
    apply hPinj
    have h' : (1 / 4 : ℝ) • P w = (1 / 4 : ℝ) • P w' := by rw [← hι', ← hι']; exact h
    exact smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) h'
  · exact (ofCoords3.contMDiff (n := ∞)).comp ((contDiff_const_smul (1 / 4 : ℝ)).contMDiff.comp hsm)
  · intro E _ _ H _ J X _ _ f x hf
    refine hdetect J f x ?_
    have h1 := ((contDiff_const_smul (4 : ℝ)).contMDiff (n := ∞)
      (E := EuclideanSpace ℝ (Fin 3))).contMDiffAt.comp x hf
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply]
    rw [hι', smul_smul]
    norm_num
  · intro w
    have h1 := hor w
    have h2 := CGP.Pants.preservesAt_smul_space (R := 1 / 4) (by norm_num) (ι w)
    have h3 := RibbonGraphB.preserves_ofCoords3 ((1 / 4 : ℝ) • ι w)
    have d2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun p : ℝ × ℝ × ℝ => (1 / 4 : ℝ) • p) (ι w) :=
      ((contDiff_const_smul (1 / 4 : ℝ)).contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have h4 := Manifold.Orientation.PreservesAt.comp h2 h1 d2 (hsm.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp h3 h4
      ((ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      (d2.comp w (hsm.mdifferentiableAt (by simp)))
  · ext v
    simp only [mem_range, Set.mem_sdiff, mem_union, mem_closedBall, mem_ball, dist_zero_right,
      not_or, not_lt]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hmem w
      rw [hι', hcm, hcp, dist_eq_norm, dist_eq_norm, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
        norm_smul]
      have e : ‖(1 / 4 : ℝ)‖ = 1 / 4 := by rw [Real.norm_eq_abs]; norm_num
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [hn0 w, norm_nonneg (P w)]
      · nlinarith [hnm w, norm_nonneg (P w - EuclideanSpace.single 0 (-2))]
      · nlinarith [hnp w, norm_nonneg (P w - EuclideanSpace.single 0 2)]
    · rintro ⟨h1, h2, h3⟩
      rw [hcm, dist_eq_norm] at h2
      rw [hcp, dist_eq_norm] at h3
      have e4 : ∀ c : ℝ, (4 : ℝ) • v - EuclideanSpace.single (0 : Fin 3) c =
          (4 : ℝ) • (v - (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) c) := by
        intro c
        rw [smul_sub, smul_smul]
        norm_num
      have hv : coords3 ((4 : ℝ) • v) ∈ range ι := by
        rw [hrange]
        have k0 := norm_sq_ofCoords3 (coords3 ((4 : ℝ) • v))
        have km := norm_sq_ofCoords3_sub_single (coords3 ((4 : ℝ) • v)) (-2)
        have kp := norm_sq_ofCoords3_sub_single (coords3 ((4 : ℝ) • v)) 2
        rw [Skein.ofCoords3_coords3] at k0 km kp
        rw [norm_smul] at k0
        rw [e4, norm_smul] at km kp
        have e : ‖(4 : ℝ)‖ = 4 := by rw [Real.norm_eq_abs]; norm_num
        rw [e] at k0 km kp
        refine ⟨?_, ?_, ?_⟩
        · nlinarith [norm_nonneg v]
        · have := norm_nonneg (v - (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (-2 : ℝ))
          nlinarith
        · have := norm_nonneg (v - (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (2 : ℝ))
          nlinarith
      obtain ⟨w, hw⟩ := hv
      refine ⟨w, ?_⟩
      rw [hw]
      show ofCoords3 ((1 / 4 : ℝ) • coords3 ((4 : ℝ) • v)) = v
      rw [map_smul, Skein.ofCoords3_coords3, smul_smul]
      norm_num
  · intro z
    refine (congrArg (fun p => ofCoords3 ((1 / 4 : ℝ) • p)) (hcol _ h0' z).1).trans ?_
    rw [map_smul, ofCoords3_add_mul, h0, hcm, smul_add, add_zero, one_smul]
  · intro z
    refine (congrArg (fun p => ofCoords3 ((1 / 4 : ℝ) • p)) (hcol _ h0' z).2.1).trans ?_
    rw [map_smul, ofCoords3_add_mul, h0, hcp, smul_add, add_zero, one_smul]
  · intro z
    refine (congrArg (fun p => ofCoords3 ((1 / 4 : ℝ) • p)) (hcol _ h0' z).2.2).trans ?_
    rw [map_smul, ofCoords3_mul, h0, sub_zero, smul_smul]
    norm_num

end BordismB

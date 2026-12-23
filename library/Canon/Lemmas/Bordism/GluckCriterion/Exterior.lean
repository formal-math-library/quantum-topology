/-
The exterior of the small tube inside the product of a sphere with the plane.
-/
import Canon.Lemmas.Bordism.GluckCriterion.Pieces
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The exterior of the small tube is `S² × D²` less a ball

The model map of the surgery on a circle, read at scale `8`, carries the four-ball less the open
small tube onto `S² × D²` less a ball about the missing point.  It reverses the orientation of
`S² × ℝ²`, so the ball at the missing point is positive.

## Main definitions

* `Manifold.CircleSurgery.exteriorMap R`: the model map read at scale `8` in `S² × ℝ²`.
* `Manifold.CircleSurgery.exteriorPole R`: the same map read at infinity.

## Main results

* `BordismB.IsTubeExterior.exists_sphereDisc`: the exterior of the small tube is `S² × D²` less a
  positive ball, with the opposite orientation.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.CircleSurgery

variable (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))

/-- `S² × S²` without a sphere read in `S² × ℝ²`, the first factor through the inverse of `R`. -/
def exteriorPlane (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  (sphereEquiv R.symm p.1, toPlane p.2)

/-- The model map read at scale `8` in `S² × ℝ²`. -/
def exteriorMap (x : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  exteriorPlane R (modelMap ((8 : ℝ) • x))

/-- The map at the pole read at scale `1 / 8` in `S² × ℝ²`. -/
def exteriorPole (v : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  exteriorPlane R (poleMap ((1 / 8 : ℝ) • v))

/-- Off the removed sphere the reading in `S² × ℝ²` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_exteriorPlane
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : (p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
      (exteriorPlane R) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨sphereEquiv R.symm, (contMDiff_sphereEquiv (n := 2) _).of_le le_top,
      (contMDiff_sphereEquiv (n := 2) R.symm.symm).of_le le_top⟩
  exact IsLocalDiffeomorphAt.prodMap (d.isLocalDiffeomorph p.1) (isLocalDiffeomorphAt_toPlane hp)

/-- Off the removed sphere the reading in `S² × ℝ²` is injective. -/
theorem injOn_exteriorPlane :
    InjOn (exteriorPlane R) {p | (p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1} := fun p hp q hq e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  refine Prod.ext ((sphereEquiv R.symm).injective e1) ?_
  rw [← toSphere_toPlane hp, ← toSphere_toPlane hq]
  exact congrArg toSphere e2

/-- The model map at scale `8` is a local diffeomorphism off the small circle. -/
theorem isLocalDiffeomorphAt_exteriorMap {x : EuclideanSpace ℝ (Fin 4)}
    (hx : axisCoord ((8 : ℝ) • x) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ (exteriorMap R) x :=
  IsLocalDiffeomorphAt.comp (g := exteriorPlane R)
    (f := modelMap ∘ fun y : EuclideanSpace ℝ (Fin 4) => (8 : ℝ) • y) _ _
    (IsLocalDiffeomorphAt.comp _ _
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 4))
        (Units.mk0 (8 : ℝ) (by norm_num))).toDiffeomorph.isLocalDiffeomorph x)
      (isLocalDiffeomorphAt_modelMap hx))
    (isLocalDiffeomorphAt_exteriorPlane R (modelMap_mem hx).1)

/-- The model map at scale `8` is injective off the small circle. -/
theorem injOn_exteriorMap : InjOn (exteriorMap R) {x | axisCoord ((8 : ℝ) • x) ≠ 0} :=
  fun _ hx _ hy e => smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by norm_num : (8 : ℝ) ≠ 0)
    (injOn_modelMap hx hy
      (injOn_exteriorPlane R (modelMap_mem hx).1 (modelMap_mem hy).1 e))

/-- The model map at scale `8` after inversion is the map at the pole. -/
theorem exteriorMap_inversion {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0)
    (h : axisCoord ((1 / 8 : ℝ) • v) ≠ 0) :
    exteriorMap R (EuclideanGeometry.inversion 0 1 v) = exteriorPole R v := by
  rw [exteriorMap, exteriorPole, ← modelMap_inversion (smul_ne_zero (by norm_num) hv) h]
  refine congrArg (exteriorPlane R ∘ modelMap) ?_
  rw [inversion_fin_four, inversion_fin_four, norm_smul, smul_smul, smul_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), mul_pow, mul_inv]
  congr 1
  ring

/-- The model map at scale `8` exchanges the meridians of the small tube and inverts the new
one. -/
theorem exteriorMap_smallTube {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) (θ : Circle) :
    exteriorMap R (smallTube R (a, θ)) =
      (Schoenflies.sphereRetraction 2 a, ‖a‖⁻¹ • circleVector θ) := by
  have ha' : R a ≠ 0 := (map_ne_zero_iff R R.injective).2 ha
  have hc : circleVector θ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_circleVector]
    exact one_ne_zero
  have h8 : (8 : ℝ) • smallTube R (a, θ) = torusChart (R a, θ) := by
    rw [smallTube, smul_smul]
    norm_num
  rw [exteriorMap, h8, modelMap_torusChart ha']
  refine Prod.ext (Subtype.ext ?_) ?_
  · show R.symm (Schoenflies.sphereRetraction 2 (R a) : EuclideanSpace ℝ (Fin 3)) = _
    rw [Schoenflies.coe_sphereRetraction ha', Schoenflies.coe_sphereRetraction ha, map_smul,
      R.symm_apply_apply, R.norm_map]
  · show toPlane (flipSphere 2 (toSphere (‖R a‖ • circleVector θ))) = _
    rw [← flipSphere_toSphere (smul_ne_zero (norm_ne_zero_iff.2 ha') hc), flipSphere_flipSphere,
      toPlane_toSphere, R.norm_map, norm_smul, norm_norm, norm_circleVector, mul_one, smul_smul,
      sq, mul_inv, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha), mul_one]

/-- The second coordinate of the map at the pole has size at most `2 |y| / (1 - |y|²)`,
`y = v / 8`. -/
theorem norm_exteriorPole_snd_mul_le (v : EuclideanSpace ℝ (Fin 4)) :
    ‖(exteriorPole R v).2‖ * (1 - (‖v‖ / 8) ^ 2) ≤ ‖v‖ / 4 := by
  set y : EuclideanSpace ℝ (Fin 4) := (1 / 8 : ℝ) • v with hy
  have hny : ‖y‖ = ‖v‖ / 8 := by
    rw [hy, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    ring
  have hp : ‖planeCoord y‖ ≤ 2 * ‖y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_sq_fin_two, mul_pow, norm_sq_fin_four]
    simp [planeCoord]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have ha : 1 - ‖y‖ ^ 2 ≤ ‖axisCoord y‖ := by
    have h := PiLp.norm_apply_le (axisCoord y) 0
    simp [axisCoord] at h ⊢
    linarith [neg_abs_le (‖y‖ ^ 2 - 1)]
  show ‖toPlane (toSphere (‖axisCoord y‖⁻¹ • planeCoord y))‖ * _ ≤ _
  rw [toPlane_toSphere, norm_smul, norm_inv, norm_norm, ← hny]
  calc ‖axisCoord y‖⁻¹ * ‖planeCoord y‖ * (1 - ‖y‖ ^ 2)
      ≤ ‖axisCoord y‖⁻¹ * ‖planeCoord y‖ * ‖axisCoord y‖ :=
        mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ ‖planeCoord y‖ := by
        rcases eq_or_ne ‖axisCoord y‖ 0 with h | h
        · simp [h]
        · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
    _ ≤ ‖v‖ / 4 := by linarith

/-- The complement of the small circle is preconnected. -/
theorem isPreconnected_axisCoord_smul_ne :
    IsPreconnected {x : EuclideanSpace ℝ (Fin 4) | axisCoord ((8 : ℝ) • x) ≠ 0} := by
  have e : {x : EuclideanSpace ℝ (Fin 4) | axisCoord ((8 : ℝ) • x) ≠ 0} =
      (fun z => (8 : ℝ)⁻¹ • z) '' {z | axisCoord z ≠ 0} := by
    ext x
    refine ⟨fun hx => ⟨(8 : ℝ) • x, hx, inv_smul_smul₀ (by norm_num) x⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    simpa [smul_inv_smul₀ (by norm_num : (8 : ℝ) ≠ 0)] using hz
  rw [e]
  exact isPreconnected_axisCoord_ne.image _ (continuous_const_smul _).continuousOn

/-- For a positive small tube the model map at scale `8` reverses orientation. -/
theorem preservesAt_exteriorMap
    (hR : ((Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Orientation.euclidean 4) (smallTube R))
    {x : EuclideanSpace ℝ (Fin 4)} (hx : axisCoord ((8 : ℝ) • x) ≠ 0) :
    (Orientation.euclidean 4).PreservesAt
      (-(sphereOrientation 2).prod (Orientation.euclidean 2)) (exteriorMap R) x := by
  let p : EuclideanSpace ℝ (Fin 3) × Circle := (EuclideanSpace.single 0 1, 1)
  have hp : p.1 ≠ 0 := by simp [p]
  have hU : axisCoord ((8 : ℝ) • smallTube R p) ≠ 0 := by
    rw [smallTube, smul_smul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_smul, Ne,
      axisCoord_torusChart_eq_zero_iff]
    exact (map_ne_zero_iff R R.injective).2 hp
  refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_axisCoord_smul_ne (fun y hy => isLocalDiffeomorphAt_exteriorMap R hy) hU ?_ hx
  let S : EuclideanSpace ℝ (Fin 3) × Circle →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) := fun q =>
    (Schoenflies.sphereRetraction 2 q.1, ‖q.1‖ • circleVector q.2)
  have hS : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      S p :=
    ((((contMDiffAt_sphereRetraction hp).comp p contMDiffAt_fst).prodMk
      ((((contDiffAt_norm ℝ hp).contMDiffAt).comp p contMDiffAt_fst).smul
        (contMDiff_circleVector.contMDiffAt.comp p contMDiffAt_snd))).mdifferentiableAt (n := ∞)
      (by simp))
  have hw : (S p).2 ≠ 0 := by
    rw [← norm_ne_zero_iff]
    simpa [S, norm_smul, norm_circleVector] using hp
  have hI : ((sphereOrientation 2).prod (Orientation.euclidean 2)).PreservesAt
      (-(sphereOrientation 2).prod (Orientation.euclidean 2))
      (Prod.map id (EuclideanGeometry.inversion 0 1)) (S p) := by
    rw [← Orientation.prod_neg]
    exact Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _)
      (Orientation.preservesAt_neg_inversion _ hw) mdifferentiableAt_id
      (mdifferentiableAt_inversion hw)
  refine Orientation.PreservesAt.of_comp_right (hR p)
    ((Orientation.PreservesAt.comp hI (preservesAt_meridianSwap hp)
      (mdifferentiableAt_id.prodMap (mdifferentiableAt_inversion hw)) hS).congr_of_eventuallyEq ?_)
    ((isLocalDiffeomorphAt_exteriorMap R hU).contMDiffAt.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_smallTube R p).contMDiffAt.mdifferentiableAt (by simp))
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with q hq
  refine Eq.trans ?_ (exteriorMap_smallTube R hq q.2).symm
  refine Prod.ext rfl ?_
  show EuclideanGeometry.inversion 0 1 (‖q.1‖ • circleVector q.2) = _
  rw [EuclideanGeometry.inversion]
  simp only [dist_eq_norm, sub_zero, norm_smul, norm_norm, norm_circleVector, mul_one, vsub_eq_sub,
    vadd_eq_add, add_zero, smul_smul, one_div, sq]
  rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq), mul_one]

/-- A point outside the open small tube is off the small circle. -/
theorem axisCoord_smul_ne_zero_of_notMem {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∉ smallTube R '' {p | ‖p.1‖ < 1}) : axisCoord ((8 : ℝ) • x) ≠ 0 := fun h0 => by
  obtain ⟨p, hp⟩ := mem_range_of_axisCoord_eq_zero h0
  have hp1 : p.1 = 0 := axisCoord_torusChart_eq_zero_iff.1 (hp ▸ h0)
  refine hx ⟨(R.symm p.1, p.2), by simp [hp1], ?_⟩
  rw [smallTube, R.apply_symm_apply, Prod.mk.eta, hp, smul_smul]
  norm_num

/-- A point outside the open small tube goes to `S² × D²`. -/
theorem norm_exteriorMap_snd_le {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∉ smallTube R '' {p | ‖p.1‖ < 1}) : ‖(exteriorMap R x).2‖ ≤ 1 := by
  by_cases hz : planeCoord ((8 : ℝ) • x) = 0
  · show ‖toPlane (toSphere _)‖ ≤ 1
    rw [toPlane_toSphere, hz, smul_zero, norm_zero]
    exact zero_le_one
  · obtain ⟨a, θ, e⟩ : ∃ a θ, torusInv ((8 : ℝ) • x) = (a, θ) := ⟨_, _, rfl⟩
    have hxe : smallTube R (R.symm a, θ) = x := by
      rw [smallTube, R.apply_symm_apply, ← e, torusChart_torusInv hz, smul_smul]
      norm_num
    have ha : 1 ≤ ‖R.symm a‖ := le_of_not_gt fun h => hx ⟨(R.symm a, θ), h, hxe⟩
    have hne : R.symm a ≠ 0 := by rw [← norm_pos_iff]; linarith
    rw [← hxe, exteriorMap_smallTube R hne θ, norm_smul, norm_inv, norm_norm, norm_circleVector,
      mul_one]
    exact inv_le_one_of_one_le₀ ha

/-- The images of the ball at the pole and of the unit ball are disjoint. -/
theorem exteriorPole_ne_exteriorMap {v x : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ < 1) (hx : ‖x‖ ≤ 1)
    (h8x : axisCoord ((8 : ℝ) • x) ≠ 0) : exteriorPole R v ≠ exteriorMap R x := fun e => by
  rcases eq_or_ne v 0 with rfl | h0
  · have h1 := injOn_exteriorPlane R (toSphere_third_ne _) (modelMap_mem h8x).1 e
    rw [smul_zero] at h1
    exact (mem_modelTarget_iff.1 (modelMap_mem h8x)).2 h1.symm
  · have h : axisCoord ((1 / 8 : ℝ) • v) ≠ 0 := axisCoord_ne_zero (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      linarith)
    rw [← exteriorMap_inversion R h0 h] at e
    have hn : 1 < ‖EuclideanGeometry.inversion 0 1 v‖ := by
      rw [inversion_fin_four, norm_smul, norm_inv, norm_pow, norm_norm, sq, mul_inv,
        mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), mul_one]
      exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 hv
    have h8 : axisCoord ((8 : ℝ) • EuclideanGeometry.inversion 0 1 v) ≠ 0 :=
      axisCoord_ne_zero (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        linarith)
    rw [injOn_exteriorMap R h8 h8x e] at hn
    exact (not_le.2 hn) hx

/-- Every point of `S² × D²` outside the ball at the pole comes from the exterior of the small
tube. -/
theorem exists_exteriorMap_eq
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)} (hq : ‖q.2‖ ≤ 1)
    (hqj : q ∉ exteriorPole R '' ball 0 1) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ smallTube R '' {p | ‖p.1‖ < 1},
      exteriorMap R x = q := by
  set p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (sphereEquiv R q.1, toSphere q.2)
  have hpq : exteriorPlane R p = q :=
    Prod.ext (Subtype.ext (R.symm_apply_apply _)) (toPlane_toSphere q.2)
  have hpT : p ∈ modelTarget := mem_modelTarget_iff.2 ⟨toSphere_third_ne _, fun e =>
    hqj ⟨0, mem_ball_self one_pos, by rw [exteriorPole, smul_zero, ← e, hpq]⟩⟩
  set x : EuclideanSpace ℝ (Fin 4) := (8 : ℝ)⁻¹ • modelInv p
  have h8 : (8 : ℝ) • x = modelInv p := smul_inv_smul₀ (by norm_num) _
  have hFx : exteriorMap R x = q := by
    rw [exteriorMap, h8, modelMap_modelInv hpT, hpq]
  refine ⟨x, ⟨mem_closedBall_zero_iff.2 (le_of_not_gt fun hgt => ?_), ?_⟩, hFx⟩
  · have h0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hgt)
    have hv : ‖EuclideanGeometry.inversion 0 1 x‖ < 1 := by
      rw [inversion_fin_four, norm_smul, norm_inv, norm_pow, norm_norm, sq, mul_inv,
        mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), mul_one]
      exact inv_lt_one_of_one_lt₀ hgt
    refine hqj ⟨_, mem_ball_zero_iff.2 hv, ?_⟩
    rw [← exteriorMap_inversion R
        (fun e => h0 ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e))
        (axisCoord_ne_zero (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
          linarith)),
      EuclideanGeometry.inversion_inversion 0 one_ne_zero, hFx]
  · rintro ⟨⟨a, θ⟩, (ha : ‖a‖ < 1), e⟩
    have hne : a ≠ 0 := fun e0 => by
      have h := axisCoord_modelInv hpT
      rw [← h8, ← e, smallTube, smul_smul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_smul,
        Ne, axisCoord_torusChart_eq_zero_iff] at h
      exact h (by simp [e0])
    rw [← e, exteriorMap_smallTube R hne θ] at hFx
    rw [← hFx, norm_smul, norm_inv, norm_norm, norm_circleVector, mul_one] at hq
    linarith [(one_lt_inv₀ (norm_pos_iff.2 hne)).2 ha]

/-- The four-ball less the open small tube goes onto `S² × D²` less the ball at the pole. -/
theorem image_exteriorMap :
    exteriorMap R '' (closedBall 0 1 \ smallTube R '' {p | ‖p.1‖ < 1}) =
      (univ ×ˢ closedBall 0 1) \ exteriorPole R '' ball 0 1 := by
  refine subset_antisymm ?_ fun q ⟨⟨_, hq⟩, hqj⟩ =>
    exists_exteriorMap_eq R (mem_closedBall_zero_iff.1 hq) hqj
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
  refine ⟨⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_exteriorMap_snd_le R hx2)⟩, ?_⟩
  rintro ⟨v, hv, e⟩
  exact exteriorPole_ne_exteriorMap R (mem_ball_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hx1)
    (axisCoord_smul_ne_zero_of_notMem R hx2) e

end Manifold.CircleSurgery

namespace BordismB

open Manifold.CircleSurgery

variable {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Q : BordismB SphereCircle.manifold (ClosedOrientedManifold.sphere 3)}
  {ι : Q.carrier → EuclideanSpace ℝ (Fin 4)}

/-- The exterior of the small tube is `S² × D²` less a positive ball, with the opposite
orientation, the tube being carried to the outer boundary. -/
theorem IsTubeExterior.exists_sphereDisc
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R)) (hQ : IsTubeExterior R Q ι) :
    ∃ (κ : Q.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (j : EuclideanSpace ℝ (Fin 4) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ j ∧
        Injective j ∧
        (Manifold.Orientation.euclidean 4).Preserves
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) j ∧
        (∀ v, ‖(j v).2‖ < 3 / 4) ∧ (∀ v, ‖v‖ ≤ 1 → ‖(j v).2‖ < 1 / 2) ∧
        IsDomain (-(Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) Q κ ∧
        range κ = (univ ×ˢ closedBall 0 1) \ j '' ball 0 1 ∧
        (∀ y, κ (Q.inEnd y) = SphereDiscModel.collar (0, y)) ∧
        ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          κ (Q.outEnd z) = j (z : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨hdom, hrange, hin, hout⟩ := hQ
  have hsub : range ι ⊆ {x | axisCoord ((8 : ℝ) • x) ≠ 0} := fun x hx =>
    axisCoord_smul_ne_zero_of_notMem R (hrange.subset hx).2
  obtain ⟨σ, hσd, hσi, -, hσn, hσid⟩ := Manifold.exists_ballShrink (n := 3)
  let j : EuclideanSpace ℝ (Fin 4) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    exteriorPole R ∘ σ
  have hy : ∀ v, axisCoord ((1 / 8 : ℝ) • σ v) ≠ 0 := fun v => axisCoord_ne_zero (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    linarith [hσn v])
  have hthird : ∀ v, ((poleMap ((1 / 8 : ℝ) • σ v)).2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 :=
    fun v => toSphere_third_ne _
  have hjd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ j := fun v =>
    IsLocalDiffeomorphAt.comp (g := exteriorPlane R)
      (f := poleMap ∘ (fun y : EuclideanSpace ℝ (Fin 4) => (1 / 8 : ℝ) • y) ∘ σ) _ _
      (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (hσd v)
          ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 4))
            (Units.mk0 (1 / 8 : ℝ) (by norm_num))).toDiffeomorph.isLocalDiffeomorph _))
        (isLocalDiffeomorphAt_poleMap (hy v)))
      (isLocalDiffeomorphAt_exteriorPlane R (hthird v))
  have hji : Injective j := fun v w e =>
    hσi (smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by norm_num : (1 / 8 : ℝ) ≠ 0)
      (injOn_poleMap (hy v) (hy w) (injOn_exteriorPlane R (hthird v) (hthird w) e)))
  -- inside the unit ball the ball at the pole is the model map after inversion
  have hjF : ∀ v, ‖v‖ ≤ 1 → v ≠ 0 → j v = exteriorMap R (EuclideanGeometry.inversion 0 1 v) :=
    fun v hv h0 => by
      have h := hy v
      rw [hσid v hv] at h
      rw [exteriorMap_inversion R h0 h]
      show exteriorPole R (σ v) = _
      rw [hσid v hv]
  have hjo : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) j := by
    let v₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 / 2)
    have hn : ‖v₀‖ = 1 / 2 := by simp [v₀]
    have h0 : v₀ ≠ 0 := by rw [← norm_ne_zero_iff, hn]; norm_num
    have hU : axisCoord ((8 : ℝ) • EuclideanGeometry.inversion 0 1 v₀) ≠ 0 :=
      axisCoord_ne_zero (by
        rw [inversion_fin_four, norm_smul, norm_smul, norm_inv, norm_pow, norm_norm, hn]
        norm_num)
    refine Manifold.Orientation.preserves_of_connected hjd (x₀ := v₀) ?_
    have h := Manifold.Orientation.PreservesAt.comp (preservesAt_exteriorMap R hR hU).neg
      (Manifold.Orientation.preservesAt_neg_inversion _ h0)
      ((isLocalDiffeomorphAt_exteriorMap R hU).contMDiffAt.mdifferentiableAt (by simp))
      (Manifold.mdifferentiableAt_inversion h0)
    rw [Manifold.Orientation.neg_neg] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds
      (show v₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 by rw [mem_ball_zero_iff, hn]; norm_num),
      isOpen_compl_singleton.mem_nhds (show v₀ ∈ ({0}ᶜ : Set _) from h0)] with v hv hv0
    exact (hjF v (mem_ball_zero_iff.1 hv).le hv0).symm
  refine ⟨exteriorMap R ∘ ι, j, hjd, hji, hjo, fun v => ?_, fun v hv => ?_, ?_, ?_, fun y => ?_,
    fun z => ?_⟩
  · have h := norm_exteriorPole_snd_mul_le R (σ v)
    show ‖(exteriorPole R (σ v)).2‖ < _
    nlinarith [hσn v, mul_le_mul_of_nonneg_left (show (15 / 16 : ℝ) ≤ 1 - (‖σ v‖ / 8) ^ 2 by
      nlinarith [hσn v, norm_nonneg (σ v)]) (norm_nonneg (exteriorPole R (σ v)).2)]
  · have h := norm_exteriorPole_snd_mul_le R (σ v)
    rw [hσid v hv] at h
    show ‖(exteriorPole R (σ v)).2‖ < _
    rw [hσid v hv]
    nlinarith [mul_le_mul_of_nonneg_left (show (63 / 64 : ℝ) ≤ 1 - (‖v‖ / 8) ^ 2 by
      nlinarith [norm_nonneg v]) (norm_nonneg (exteriorPole R v).2)]
  · exact IsDomain.comp_left_on hdom
      (isOpen_axisCoord_ne.preimage (continuous_const_smul (8 : ℝ))) hsub (injOn_exteriorMap R)
      fun x hx => ⟨isLocalDiffeomorphAt_exteriorMap R hx, preservesAt_exteriorMap R hR hx⟩
  · rw [range_comp, hrange, image_exteriorMap R]
    congr 1
    refine image_congr fun v hv => ?_
    show _ = exteriorPole R (σ v)
    rw [hσid v (mem_ball_zero_iff.1 hv).le]
  · show exteriorMap R (ι (Q.inEnd y)) = _
    rw [hin, torusCollar_zero, exteriorMap_smallTube R (ne_zero_of_mem_unit_sphere _) _,
      SphereDiscModel.collar_eq (by norm_num), retraction_coe, norm_eq_of_mem_sphere, inv_one,
      add_zero]
  · show exteriorMap R (ι (Q.outEnd z)) = _
    have hz := norm_eq_of_mem_sphere z
    rw [hout, hjF _ hz.le (ne_zero_of_mem_unit_sphere z)]
    refine congrArg (exteriorMap R) ?_
    rw [inversion_fin_four, hz]
    simp

end BordismB

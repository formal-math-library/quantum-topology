/-
The zero-framed tubes about the branch circle of the double cover of the trefoil.
-/
import Canon.Lemmas.CassonGordon.Trefoil.LiftTube
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftTube
import Canon.Lemmas.CassonGordon.ZeroSurgery.ParallelClass
import Canon.Lemmas.Knot.CharacterPair
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Zero-framed tubes about the branch circle

The tube of inner radius, its disc turned over or not, is a zero-framed tube about the branch
circle: its longitude has constant phase of the root, and it is a multiple of the meridian, on
which this phase turns once, so it bounds away from the circle.

## Main definitions

* `Knot.CassonGordon.Hex.coverProj`, `Knot.CassonGordon.Hex.tubeFlip`,
  `Knot.CassonGordon.Hex.frameMap`, `Knot.CassonGordon.Hex.frameTube`.

## Main results

* `Knot.CassonGordon.Hex.exists_isZeroFramedTube`: one of the two tubes is zero-framed for any
  orientation making the projection a branched cover.
-/

open Set Filter Topology Metric AlgebraicTopology SingularHomology
open Knot.IsZeroSurgeryOfLift _root_.CassonGordon
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The projection of the double cover. -/
def coverProj : Cover → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := cutOut.proj 2

theorem preimage_carrier :
    coverProj ⁻¹' knot.carrier = {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 = 0} :=
  Set.ext fun x => cutOut.proj_mem_carrier_iff 2 x

theorem mem_preimage_carrier_compl {x : Cover} :
    x ∈ (coverProj ⁻¹' knot.carrier)ᶜ ↔ (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0 := by
  rw [preimage_carrier]
  rfl

/-- The disc, turned over or not. -/
def tubeFlip (b : Bool) : ℂ ≃L[ℝ] ℂ :=
  if b then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ

theorem norm_tubeFlip (b : Bool) (c : ℂ) : ‖tubeFlip b c‖ = ‖c‖ := by
  cases b <;> simp [tubeFlip]

/-- The direction of the time. -/
def timeDegree (b : Bool) : ℤ := if b then -1 else 1

theorem timeDegree_mul_self (b : Bool) : timeDegree b * timeDegree b = 1 := by
  cases b <;> rfl

theorem tubeFlip_circleExp (b : Bool) (θ : ℝ) :
    tubeFlip b (Circle.exp θ : ℂ) = rotation ((timeDegree b : ℝ) * θ) := by
  cases b
  · simp [tubeFlip, timeDegree, rotation, Circle.coe_exp]
  · simp [tubeFlip, timeDegree, rotation, Circle.coe_exp, ← Complex.exp_conj]

theorem tubeFlip_coe_circle (b : Bool) (v : Circle) :
    tubeFlip b (v : ℂ) = ((v ^ timeDegree b : Circle) : ℂ) := by
  cases b
  · simp [tubeFlip, timeDegree]
  · simp [tubeFlip, timeDegree, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- The disc coordinate of the tube of inner radius. -/
def frameDisc (b : Bool) : ℂ ≃L[ℝ] ℂ :=
  (tubeFlip b).trans (ContinuousLinearEquiv.smulLeft (Units.mk0 innerRadius innerRadius_pos.ne'))

theorem frameDisc_apply (b : Bool) (c : ℂ) : frameDisc b c = innerRadius • tubeFlip b c := rfl

theorem norm_frameDisc (b : Bool) (c : ℂ) : ‖frameDisc b c‖ = innerRadius * ‖c‖ := by
  rw [frameDisc_apply, norm_smul, norm_tubeFlip, Real.norm_of_nonneg innerRadius_pos.le]

theorem norm_frameDisc_lt_two {b : Bool} {c : ℂ} (hc : ‖c‖ < 1) : ‖frameDisc b c‖ < 2 := by
  rw [norm_frameDisc]
  nlinarith [innerRadius_lt_one, innerRadius_pos, norm_nonneg c]

/-- The tube of inner radius on the unit disc. -/
def frameMap (b : Bool) (q : Circle × ℂ) : Cover := liftPoint (q.1, frameDisc b q.2)

theorem frameMap_snd_eq_zero_iff {b : Bool} {q : Circle × ℂ} (hq : ‖q.2‖ < 1) :
    (frameMap b q : EuclideanSpace ℝ (Fin 4) × ℂ).2 = 0 ↔ q.2 = 0 := by
  rw [frameMap, liftPoint_snd_eq_zero_iff (q := (q.1, frameDisc b q.2)) (norm_frameDisc_lt_two hq)]
  exact (frameDisc b).map_eq_zero_iff

theorem exists_frameTube (b : Bool) :
    ∃ ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) Cover ∞,
      ν.source = (univ : Set Circle) ×ˢ ball (0 : ℂ) 1 ∧
        ν.target = frameMap b '' ((univ : Set Circle) ×ˢ ball (0 : ℂ) 1) ∧
          (ν : Circle × ℂ → Cover) = frameMap b := by
  refine Manifold.exists_partialDiffeomorph_of_injOn (fun q hq => ?_) (fun q hq q' hq' h => ?_)
    (isOpen_univ.prod isOpen_ball)
  · exact IsLocalDiffeomorphAt.comp _ _ (g := liftPoint) (f := Prod.map id (frameDisc b))
      (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap
        (frameDisc b).toDiffeomorph.isLocalDiffeomorph) q)
      (isLocalDiffeomorphAt_liftPoint (q := Prod.map id (frameDisc b) q)
        (norm_frameDisc_lt_two (mem_ball_zero_iff.1 hq.2)))
  · have h' := injOn_liftPoint
      ⟨mem_univ _, mem_ball_zero_iff.2 (norm_frameDisc_lt_two (mem_ball_zero_iff.1 hq.2))⟩
      ⟨mem_univ _, mem_ball_zero_iff.2 (norm_frameDisc_lt_two (mem_ball_zero_iff.1 hq'.2))⟩ h
    exact Prod.ext (congrArg Prod.fst h' :) ((frameDisc b).injective (congrArg Prod.snd h'))

/-- The tube of inner radius as a partial diffeomorphism. -/
def frameTube (b : Bool) : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) Cover ∞ :=
  (exists_frameTube b).choose

theorem frameTube_source (b : Bool) :
    (frameTube b).source = (univ : Set Circle) ×ˢ ball (0 : ℂ) 1 :=
  (exists_frameTube b).choose_spec.1

theorem coe_frameTube (b : Bool) : (frameTube b : Circle × ℂ → Cover) = frameMap b :=
  (exists_frameTube b).choose_spec.2.2

/-- The line and disc of the tube. -/
def frameCoord (b : Bool) (y : EuclideanSpace ℝ (Fin 3)) : Cover :=
  frameMap b (Circle.exp (y 0), (y 1 : ℂ) + y 2 * Complex.I)

/-- The reversal of the last coordinate. -/
def mirrorLast : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (IsZeroFramedTube.lineDiscCoord.trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE)).trans
      IsZeroFramedTube.lineDiscCoord.symm

theorem mirrorLast_apply (y : EuclideanSpace ℝ (Fin 3)) : mirrorLast y = !₂[y 0, y 1, -y 2] := by
  apply IsZeroFramedTube.lineDiscCoord.injective
  simp [mirrorLast]
  simp [IsZeroFramedTube.lineDiscCoord]

theorem frameCoord_mirrorLast (y : EuclideanSpace ℝ (Fin 3)) :
    frameCoord false (mirrorLast y) = frameCoord true y := by
  simp [frameCoord, frameMap, frameDisc_apply, tubeFlip, mirrorLast_apply]

theorem preservesAt_mirrorLast (y : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      mirrorLast y := by
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    (D := (mirrorLast : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (by rw [mfderiv_eq_fderiv]; exact mirrorLast.fderiv) ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, mirrorLast_apply]

/-- The region of the coordinates. -/
def frameRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun y => (IsZeroFramedTube.lineDiscCoord y).2) ⁻¹' ball (0 : ℂ) 1

theorem isOpen_frameRegion : IsOpen frameRegion :=
  isOpen_ball.preimage (continuous_snd.comp IsZeroFramedTube.lineDiscCoord.continuous)

theorem isPreconnected_frameRegion : IsPreconnected frameRegion :=
  ((convex_ball (0 : ℂ) 1).is_linear_preimage
    (IsLinearMap.mk (fun x y => by simp) fun r x => by simp)).isPreconnected

theorem isLocalDiffeomorphAt_frameCoord (b : Bool) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ frameRegion) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (frameCoord b) y := by
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
    IsZeroFramedTube.lineDiscCoord.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (frameDisc b))
  have h : frameCoord b = liftCurve ∘ A := rfl
  rw [h]
  exact IsLocalDiffeomorphAt.comp _ _ (A.toDiffeomorph.isLocalDiffeomorph y)
    (isLocalDiffeomorphAt_liftCurve (q := A y) (norm_frameDisc_lt_two (mem_ball_zero_iff.1 hy)))

/-- One of the two tubes has the orientation of the cover along the whole core. -/
theorem exists_flip (o : Manifold.Orientation (𝓡 3) Cover) : ∃ b : Bool, ∀ s : ℝ,
    (Manifold.Orientation.euclidean 3).PreservesAt o (frameCoord b)
      (EuclideanSpace.single (0 : Fin 3) s) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ frameRegion := by simp [frameRegion]
  obtain ⟨b, hb⟩ : ∃ b, (Manifold.Orientation.euclidean 3).PreservesAt o (frameCoord b) 0 := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
      ((isLocalDiffeomorphAt_frameCoord false h0).bijective_mfderiv (by simp)) with h | h
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      have h' : (-Manifold.Orientation.euclidean 3).PreservesAt o (frameCoord false)
          (mirrorLast (0 : EuclideanSpace ℝ (Fin 3))) := by
        rw [map_zero]
        refine Manifold.Orientation.preservesAt_neg_neg_iff.1 ?_
        rwa [Manifold.Orientation.neg_neg]
      rw [show frameCoord true = frameCoord false ∘ mirrorLast from
        funext fun y => (frameCoord_mirrorLast y).symm]
      exact h'.comp (preservesAt_mirrorLast 0)
        ((isLocalDiffeomorphAt_frameCoord false (by rwa [map_zero])).contMDiffAt.mdifferentiableAt
          (by simp)) mirrorLast.differentiableAt.mdifferentiableAt
  exact ⟨b, fun s => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
    isOpen_frameRegion isPreconnected_frameRegion
    (fun y hy => (isLocalDiffeomorphAt_frameCoord b hy).contMDiffAt.contMDiffWithinAt.of_le
      (by simp))
    (fun y hy => (isLocalDiffeomorphAt_frameCoord b hy).bijective_mfderiv (by simp)) h0 hb
    (by simp [frameRegion, IsZeroFramedTube.lineDiscCoord])⟩

/-- The phase of the root off the branch circle. -/
def rootPhase : C(↥((coverProj ⁻¹' knot.carrier)ᶜ), Circle) :=
  ⟨fun x => ⟨(x : Cover).1.2 / ‖(x : Cover).1.2‖, mem_sphere_zero_iff_norm.2 (by
      simp [mem_preimage_carrier_compl.1 x.2])⟩,
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).div
      (Complex.continuous_ofReal.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).norm)
      fun x => by simpa using mem_preimage_carrier_compl.1 x.2).subtype_mk _⟩

theorem exists_snd_liftPoint {q : Circle × ℂ} (hq : ‖q.2‖ < 2) :
    ∃ m : ℝ, 0 < m ∧ (liftPoint q : EuclideanSpace ℝ (Fin 4) × ℂ).2 = (m : ℂ) * q.2 :=
  ⟨_, mul_pos (mul_pos (Real.sqrt_pos.2 (weight_pos _)) (pow_pos
    (scale_pos (.inr (liftW_ne_zero (Circle.coe_ne_zero q.1)
      (liftEta_mem (q := ((q.1 : ℂ), q.2)) (Circle.norm_coe _) hq)))) 3))
    (pow_pos tubeScale_pos 3), by rw [coe_liftPoint hq]; rfl⟩

theorem rootPhase_frameMap {b : Bool} {u v : Circle} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : frameMap b (u, r • (v : ℂ)) ∈ (coverProj ⁻¹' knot.carrier)ᶜ) :
    rootPhase ⟨_, h⟩ = v ^ timeDegree b := by
  refine Circle.ext ?_
  show (frameMap b (u, r • (v : ℂ)) : EuclideanSpace ℝ (Fin 4) × ℂ).2 /
    (‖(frameMap b (u, r • (v : ℂ)) : EuclideanSpace ℝ (Fin 4) × ℂ).2‖ : ℂ) = _
  have hd : frameDisc b (r • (v : ℂ)) =
      ((innerRadius * r : ℝ) : ℂ) * ((v ^ timeDegree b : Circle) : ℂ) := by
    rw [frameDisc_apply, map_smul, tubeFlip_coe_circle, smul_smul, Complex.real_smul]
  obtain ⟨m, hm, he⟩ := exists_snd_liftPoint (q := (u, frameDisc b (r • (v : ℂ))))
    (norm_frameDisc_lt_two (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
      exact hr1))
  simp only [frameMap] at he ⊢
  rw [he, hd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe,
    mul_one, Real.norm_of_nonneg hm.le, Real.norm_of_nonneg (mul_nonneg innerRadius_pos.le hr.le)]
  have h1 := Complex.ofReal_ne_zero.2 hm.ne'
  have h2 := Complex.ofReal_ne_zero.2 hr.ne'
  have h3 := Complex.ofReal_ne_zero.2 innerRadius_pos.ne'
  push_cast
  field_simp

theorem squeezedTube_frameTube_mem_iff (b : Bool) (q : Circle × ℂ) :
    squeezedTube (frameTube b).toOpenPartialHomeomorph (frameTube_source b) q ∈
      (coverProj ⁻¹' knot.carrier)ᶜ ↔ q.2 ≠ 0 := by
  rw [mem_preimage_carrier_compl]
  refine not_congr ?_
  show ((frameTube b (q.1, OpenPartialHomeomorph.univUnitBall q.2) : Cover) :
    EuclideanSpace ℝ (Fin 4) × ℂ).2 = 0 ↔ _
  rw [coe_frameTube, frameMap_snd_eq_zero_iff, univUnitBall_eq_zero_iff]
  exact mem_ball_zero_iff.1
    (OpenPartialHomeomorph.univUnitBall.map_source (x := q.2) (mem_univ _))

theorem mem_range_squeezedTube_frameTube (b : Bool) {x : Cover}
    (hx : x ∉ (coverProj ⁻¹' knot.carrier)ᶜ) :
    x ∈ range (squeezedTube (frameTube b).toOpenPartialHomeomorph (frameTube_source b)) := by
  rw [mem_preimage_carrier_compl, not_not] at hx
  obtain ⟨u, rfl⟩ := exists_liftPoint_zero_eq hx
  refine ⟨(u, 0), ?_⟩
  show frameTube b (u, OpenPartialHomeomorph.univUnitBall 0) = _
  rw [OpenPartialHomeomorph.univUnitBall_apply_zero, coe_frameTube, frameMap, map_zero]

/-- **The longitude is null off the branch circle.** -/
theorem map_parallelCurve_eq_zero {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 2 knot o coverProj) (b : Bool) :
    integralH1.map (parallelCurve (squeezedTube_frameTube_mem_iff b))
      integralH1.circleGenerator = 0 := by
  obtain ⟨k, hk⟩ := h.exists_parallel_eq_zsmul_meridian (isOpenEmbedding_squeezedTube _ _)
    (squeezedTube_frameTube_mem_iff b) fun x hx => mem_range_squeezedTube_frameTube b hx
  have hphase : ∀ (u v : Circle)
      (hm : squeezedTube (frameTube b).toOpenPartialHomeomorph (frameTube_source b) (u, (v : ℂ)) ∈
        (coverProj ⁻¹' knot.carrier)ᶜ), rootPhase ⟨_, hm⟩ = v ^ timeDegree b := by
    intro u v hm
    have he : squeezedTube (frameTube b).toOpenPartialHomeomorph (frameTube_source b) (u, (v : ℂ))
        = frameMap b (u, squeezedRadius • (v : ℂ)) := by
      show frameTube b (u, OpenPartialHomeomorph.univUnitBall (v : ℂ)) = _
      rw [coe_frameTube, univUnitBall_coe_circle]
    rw [show (⟨_, hm⟩ : ↥((coverProj ⁻¹' knot.carrier)ᶜ)) =
      ⟨frameMap b (u, squeezedRadius • (v : ℂ)), (congrArg (· ∈ _) he).mp hm⟩ from Subtype.ext he]
    exact rootPhase_frameMap squeezedRadius_mem_Ioo.1 squeezedRadius_mem_Ioo.2 _
  have hp : rootPhase.comp (parallelCurve (squeezedTube_frameTube_mem_iff b)) =
      ContinuousMap.const Circle (1 : Circle) := ContinuousMap.ext fun u =>
    (hphase u 1 ((squeezedTube_frameTube_mem_iff b (u, ((1 : Circle) : ℂ))).2 (by simp))).trans
      (one_zpow _)
  have hm : rootPhase.comp (meridianCurve (squeezedTube_frameTube_mem_iff b)) =
      Circle.zpowMap (timeDegree b) := ContinuousMap.ext fun v =>
    hphase 1 v ((squeezedTube_frameTube_mem_iff b (1, (v : ℂ))).2 (Circle.coe_ne_zero v))
  have h' := congrArg (integralH1.map rootPhase) hk
  rw [← integralH1.map_comp_apply, hp, integralH1.map_const, LinearMap.zero_apply, map_zsmul,
    ← integralH1.map_comp_apply, hm, integralH1.map_zpowMap_circleGenerator, smul_smul] at h'
  have h'' := congrArg (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)) h'.symm
  rw [map_zsmul, map_zero, integralH1.circleHomologyOneEquiv_circleGenerator, smul_eq_mul,
    mul_one] at h''
  have hk0 : k = 0 := by
    have := congrArg (· * timeDegree b) h''
    simpa [mul_assoc, timeDegree_mul_self] using this
  rw [hk, hk0, zero_zsmul]

/-- **A zero-framed tube.** -/
theorem exists_isZeroFramedTube {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 2 knot o coverProj) :
    ∃ b : Bool, IsZeroFramedTube knot o coverProj (frameTube b) := by
  obtain ⟨b, hb⟩ := exists_flip o
  refine ⟨b, frameTube_source b, fun s => ?_, fun s => ?_, fun q hq hq0 => ?_, ?_⟩
  · rw [coe_frameTube, frameMap, map_zero]
    exact Subtype.ext (congrArg Prod.fst (liftPoint_zero s))
  · rw [coe_frameTube]
    exact hb s
  · rw [coe_frameTube]
    refine mem_preimage_carrier_compl.2 fun h0 => hq0 ?_
    exact (frameMap_snd_eq_zero_iff (mem_ball_zero_iff.1
      ((frameTube_source b).subset hq).2)).1 h0
  have h2 : ‖(2 : ℂ)⁻¹‖ < 1 := by norm_num
  have hmem : ∀ u : Circle,
      frameTube b (u, (2 : ℂ)⁻¹) ∈ (coverProj ⁻¹' knot.carrier)ᶜ := fun u => by
    rw [coe_frameTube]
    exact mem_preimage_carrier_compl.2 fun h0 =>
      inv_ne_zero two_ne_zero ((frameMap_snd_eq_zero_iff h2).1 h0)
  let γ : C(Circle, ↥((coverProj ⁻¹' knot.carrier)ᶜ)) :=
    ⟨fun u => ⟨frameTube b (u, (2 : ℂ)⁻¹), hmem u⟩,
      ((frameTube b).contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun u =>
        (frameTube_source b).symm.subset ⟨mem_univ _, mem_ball_zero_iff.2 h2⟩).subtype_mk hmem⟩
  have h0 : integralH1.map γ integralH1.circleGenerator = 0 := by
    refine Eq.trans ?_ (map_parallelCurve_eq_zero h b)
    refine DFunLike.congr_fun (integralH1.map_eq_of_homotopic ?_) _
    have hseg : ∀ t : unitInterval, (1 - (t : ℝ)) * 2⁻¹ + t * squeezedRadius ∈ Ioo (0 : ℝ) 1 :=
      fun t => by
        have h1 := squeezedRadius_mem_Ioo
        have := t.2.1
        have := t.2.2
        constructor <;> nlinarith [h1.1, h1.2]
    refine ⟨⟨⟨fun z => ⟨frameTube b (z.2,
        (((1 - (z.1 : ℝ)) * 2⁻¹ + z.1 * squeezedRadius : ℝ) : ℂ)), ?_⟩, ?_⟩, fun u => ?_,
          fun u => ?_⟩⟩
    · rw [coe_frameTube]
      refine mem_preimage_carrier_compl.2 fun h0 => ?_
      have h3 := (frameMap_snd_eq_zero_iff (by
        rw [Complex.norm_real, Real.norm_of_nonneg (hseg z.1).1.le]; exact (hseg z.1).2)).1 h0
      exact (hseg z.1).1.ne' (Complex.ofReal_eq_zero.1 h3)
    · refine Continuous.subtype_mk
        ((frameTube b).contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun z =>
          (frameTube_source b).symm.subset ⟨mem_univ _, ?_⟩) _
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hseg z.1).1.le]
      exact (hseg z.1).2
    · exact Subtype.ext (by simp [γ])
    · refine Subtype.ext ?_
      show frameTube b (u, _) =
        frameTube b (u, OpenPartialHomeomorph.univUnitBall ((1 : Circle) : ℂ))
      rw [univUnitBall_coe_circle]
      simp [Complex.real_smul]
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ _) 1
      ((singularChainLinearEquivFinsupp ℤ _ 1).symm (Finsupp.single (circleSimplex γ) 1)) := by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
      singularChainBoundary_circleSimplex, map_zero]
  rw [← integralH1.chainClass_circleSimplex] at h0
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 1 _ hcyc h0
  refine ⟨γ, singularChainLinearEquivFinsupp ℤ _ 2 y, fun u => rfl, ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ _ 1).symm.injective
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
  exact hy

end Knot.CassonGordon.Hex

end

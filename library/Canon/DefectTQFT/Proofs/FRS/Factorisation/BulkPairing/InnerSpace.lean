/-
The balls of the two-point sphere read in the three-sphere.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.CollarLines
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OutsidePoints
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.InnerRadial
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The balls inside the sheets in the three-sphere

Space is carried onto a side of the complement of the shell along the radii, over the sphere
slid as the collar of that side.  Around the origin it is the translation to the centre of the
shell on the upper side and an inversion on the lower one, so that it is a positive injective
local diffeomorphism of all of space, and the unit ball fills the closed side.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.ballReading`: space on a side in the three-sphere.

## Main results

* `DefectTQFT.FRS.SphereSketch.isLocalDiffeomorph_ballReading`,
  `DefectTQFT.FRS.SphereSketch.preserves_ballReading`,
  `DefectTQFT.FRS.SphereSketch.injective_ballReading`.
* `DefectTQFT.FRS.SphereSketch.image_upper_roundBall`,
  `DefectTQFT.FRS.SphereSketch.image_lower_roundBall`: the unit ball.
-/

open Set Function Filter Real RibbonGraphB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near far turnInv sq_sum_pos injective_near compl_range_near
  isLocalDiffeomorph_near isLocalDiffeomorph_far preservesAt_near preservesAt_far)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The sliding of a side at the height of a ball. -/
def innerTurn (above : Bool) : (S2 × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S2 × ℝ) :=
  slideBy above (fun η => innerSlide (side above * η))
    (contDiff_innerSlide.comp (contDiff_const.mul contDiff_id))

/-- A point other than the origin on a side, in space. -/
def innerSpace (above : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (cylinderSpace
    (innerTurn above (ofSpace p, innerHeight above √(sqLength p))))

/-- A point of the lower ball near its centre, from the other pole. -/
def middleInv (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 + 2 * middleRadius * p.1 + middleRadius ^ 2 * sqLength p)⁻¹ •
    (-(p.1 + middleRadius * sqLength p), -p.2.1, p.2.2)

/-- **Space on a side in the three-sphere.** -/
def ballReading (above : Bool) (p : ℝ × ℝ × ℝ) : (BordismB.sphere 2).carrier :=
  if p = 0 then (if above then near (middleRadius, 0, 0) else far 0) else near (innerSpace above p)

theorem sqLength_pos {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) : 0 < sqLength p :=
  sq_sum_pos hp

theorem ballReading_of_ne (above : Bool) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    ballReading above p = near (innerSpace above p) :=
  if_neg hp

theorem coords3_shellCentre : Knot.coords3 shellCentre = (middleRadius, (0 : ℝ), (0 : ℝ)) := by
  simp [shellCentre, Knot.coords3]

theorem coords3_toE3 (p : ℝ × ℝ × ℝ) : Knot.coords3 (toE3 p) = p := by
  simp [toE3_apply, Knot.coords3]

theorem innerTurn_apply (above : Bool) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    innerTurn above (ofSpace p, innerHeight above √(sqLength p)) =
      (translateFun (innerSlide (innerLevel √(sqLength p)) • shift above)
        (sideFlip above (ofSpace p)), innerHeight above √(sqLength p)) := by
  refine Prod.ext ?_ rfl
  show translateFun (innerSlide (side above * innerHeight above √(sqLength p)) • shift above) _ = _
  rw [innerSlide_innerHeight above (sqrt_pos.2 (sqLength_pos hp))]

/-- Near the centre the upper side is a translation. -/
theorem innerSpace_upper_of_le {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) (h : √(sqLength p) ≤ 1 / 50) :
    innerSpace true p = (middleRadius, 0, 0) + p := by
  have hl := sqLength_pos hp
  have hr := sqrt_pos.2 hl
  have hs : innerSlide (innerLevel √(sqLength p)) = 0 := innerSlide_of_le (by
    rw [innerLevel_of_le (by linarith)]
    linarith)
  rw [innerSpace, innerTurn_apply true hp, hs, zero_smul, translateFun_zero]
  show Knot.coords3 (shellCentre + heightRadius _ • (ofSpace p).1) = _
  rw [show heightRadius (innerHeight true √(sqLength p)) = √(sqLength p) by
      rw [heightRadius, exp_innerHeight true hr, if_pos rfl, innerRadial_of_le true h],
    val_ofSpace hl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, map_add, coords3_shellCentre,
    coords3_toE3]

/-- Near the centre the lower side is the inversion. -/
theorem innerSpace_lower_of_le {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) (h : √(sqLength p) ≤ 1 / 50) :
    innerSpace false p =
      (middleRadius, 0, 0) + (sqLength p)⁻¹ • (p.1, -p.2.1, p.2.2) := by
  have hl := sqLength_pos hp
  have hr := sqrt_pos.2 hl
  have hl' : sqLength (p.1, -p.2.1, p.2.2) = sqLength p := by simp [sqLength]
  have hs : innerSlide (innerLevel √(sqLength p)) = 0 := innerSlide_of_le (by
    rw [innerLevel_of_le (by linarith)]
    linarith)
  rw [innerSpace, innerTurn_apply false hp, hs, zero_smul, translateFun_zero]
  show Knot.coords3 (shellCentre + heightRadius _ • (flip (ofSpace p)).1) = _
  rw [show heightRadius (innerHeight false √(sqLength p)) = (√(sqLength p))⁻¹ by
      rw [heightRadius, exp_innerHeight false hr, if_neg (by simp), innerRadial_of_le false h],
    flip_ofSpace hl, val_ofSpace (hl'.symm ▸ hl), hl', smul_smul, map_add, map_smul,
    coords3_shellCentre, coords3_toE3, ← mul_inv, mul_self_sqrt hl.le]

theorem middleInv_den_pos {p : ℝ × ℝ × ℝ} (h : √(sqLength p) ≤ 1 / 50) :
    0 < 1 + 2 * middleRadius * p.1 + middleRadius ^ 2 * sqLength p := by
  obtain ⟨m1, m2⟩ := middleRadius_mem
  have hm : middleRadius < 3 := by
    linarith [exp_le_exp.2 (show (1 / 4 : ℝ) ≤ 1 by norm_num), exp_one_lt_d9]
  have hx : |p.1| ≤ 1 / 50 := by
    refine le_trans ?_ h
    rw [← sqrt_sq_eq_abs]
    refine sqrt_le_sqrt ?_
    simp only [sqLength]
    nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hq : 0 ≤ sqLength p := by simp only [sqLength]; positivity
  nlinarith [mul_nonneg (sq_nonneg middleRadius) hq]

theorem eventually_small : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), √(sqLength p) < 1 / 50 := by
  refine (Continuous.tendsto ?_ 0).eventually (eventually_lt_nhds (by simp [sqLength]))
  simp only [sqLength]
  fun_prop

/-- Around the origin the upper reading is the translation. -/
theorem ballReading_upper_eventuallyEq :
    ballReading true =ᶠ[𝓝 0] near ∘ fun p => (middleRadius, 0, 0) + p := by
  filter_upwards [eventually_small] with p hp
  rcases eq_or_ne p 0 with rfl | h0
  · simp [ballReading]
  · exact (ballReading_of_ne true h0).trans
      (congrArg near (innerSpace_upper_of_le h0 hp.le))

/-- Around the origin the lower reading is the inversion. -/
theorem ballReading_lower_eventuallyEq : ballReading false =ᶠ[𝓝 0] far ∘ middleInv := by
  filter_upwards [eventually_small] with p hp
  rcases eq_or_ne p 0 with rfl | h0
  · simp [ballReading, middleInv, sqLength, Prod.mk_zero_zero]
  rw [ballReading_of_ne false h0, innerSpace_lower_of_le h0 hp.le]
  set q := (middleRadius, (0 : ℝ), (0 : ℝ)) + (sqLength p)⁻¹ • (p.1, -p.2.1, p.2.2) with hq
  have hl := sqLength_pos h0
  have hD := middleInv_den_pos hp.le
  have hsq : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 =
      (1 + 2 * middleRadius * p.1 + middleRadius ^ 2 * sqLength p) / sqLength p := by
    simp only [hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      zero_add]
    field_simp
    rw [sqLength]
    ring
  have hpos : 0 < q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := hsq ▸ div_pos hD hl
  have hq0 : q ≠ 0 := fun e => by simp [e] at hpos
  show near q = far (middleInv p)
  rw [← SpaceDomain.far_turnInv hq0]
  refine congrArg far ?_
  simp only [turnInv, hsq, middleInv]
  simp only [hq, Prod.fst_add, Prod.snd_add, smul_eq_mul, zero_add, Prod.smul_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  all_goals ring

theorem hasFDerivAt_middleInv :
    HasFDerivAt middleInv (frameMap (-1, 0, 0) (0, -1, 0) (0, 0, 1)) 0 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0 :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
    hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
    hasFDerivAt_snd.snd
  have hs : HasFDerivAt sqLength (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) 0 :=
    (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).congr_fderiv (by ext <;> simp)
  have hd := ((h1.const_mul (2 * middleRadius)).const_add 1).add
    (hs.const_mul (middleRadius ^ 2))
  refine (((hasDerivAt_inv (by simp [sqLength])).comp_hasFDerivAt 0 hd).smul
    ((h1.add (hs.const_mul middleRadius)).neg.prodMk (h2.neg.prodMk h3))).congr_fderiv ?_
  ext <;> simp [frameMap_apply, sqLength]

theorem bijective_frameMap_middle :
    Bijective (frameMap ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) (0, -1, 0) (0, 0, 1)) := by
  have h : ∀ v, frameMap ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) (0, -1, 0) (0, 0, 1) v =
      (-v.1, -v.2.1, v.2.2) := fun v => by simp [frameMap_apply]
  exact Involutive.bijective fun v => by simp [h]

theorem eventually_contDiffAt_middleInv :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), ContDiffAt ℝ ∞ middleInv p :=
  eventually_small.mono fun p hp => by
    have hs : ContDiff ℝ ∞ sqLength := by unfold sqLength; fun_prop
    exact (((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).add
      (contDiffAt_const.mul hs.contDiffAt)).inv (middleInv_den_pos hp.le).ne').smul
        ((contDiffAt_fst.add (contDiffAt_const.mul hs.contDiffAt)).neg.prodMk
          (contDiffAt_snd.fst.neg.prodMk contDiffAt_snd.snd))

/-- The heights over the depths of the cylinder along a side. -/
theorem isLocalDiffeomorphAt_innerHeight (above : Bool) (s : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s => innerHeight above (exp ((s + 1) / 8))) s := by
  have hc : ∀ t, ContDiffAt ℝ ∞ (fun s => innerHeight above (exp ((s + 1) / 8))) t := fun t =>
    ((contDiffAt_const.mul (contDiffAt_const.mul ((((contDiff_innerRadial above).comp
      ((contDiff_id.add contDiff_const).div_const 8).exp).contDiffAt).log
        (innerRadial_pos above (exp_pos _)).ne'))).sub contDiffAt_const)
  have hr : HasDerivAt (fun s => exp ((s + 1) / 8)) (exp ((s + 1) / 8) * (1 / 8)) s :=
    (((hasDerivAt_id s).add_const 1).div_const 8).exp
  have hd : HasDerivAt (fun s => innerHeight above (exp ((s + 1) / 8)))
      (side above * (8 * (deriv (innerRadial above) (exp ((s + 1) / 8)) *
        (exp ((s + 1) / 8) * (1 / 8)) / innerRadial above (exp ((s + 1) / 8))))) s :=
    (((((contDiff_innerRadial above).differentiable (by simp) _).hasDerivAt.comp s hr).log
      (innerRadial_pos above (exp_pos _)).ne').const_mul 8 |>.const_mul (side above)).sub_const 1
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun t => (hc t).contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  have hp := innerRadial_pos above (exp_pos ((s + 1) / 8))
  have hd' := deriv_innerRadial_pos above (exp_pos ((s + 1) / 8)).le
  have hne : side above * (8 * (deriv (innerRadial above) (exp ((s + 1) / 8)) *
      (exp ((s + 1) / 8) * (1 / 8)) / innerRadial above (exp ((s + 1) / 8)))) ≠ 0 :=
    mul_ne_zero (by cases above <;> norm_num [side]) (by positivity)
  show Bijective fun y : ℝ => y • (side above * (8 * (deriv (innerRadial above)
    (exp ((s + 1) / 8)) * (exp ((s + 1) / 8) * (1 / 8)) / innerRadial above (exp ((s + 1) / 8)))))
  exact ⟨fun a b e => mul_right_cancel₀ hne e, fun b => ⟨b / _, div_mul_cancel₀ b hne⟩⟩

theorem isLocalDiffeomorphAt_innerSpace (above : Bool) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (innerSpace above) p := by
  set L := ContinuousLinearEquiv.equivOfInverse Skein.ofCoords3 Knot.coords3
    Skein.coords3_ofCoords3 Skein.ofCoords3_coords3
  set T : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toEquiv := Equiv.addLeft shellCentre
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have hne : shellCentre + Skein.ofCoords3 p ≠ shellCentre := by
    simpa using fun e : Skein.ofCoords3 p = 0 =>
      hp ((Skein.coords3_ofCoords3 p).symm.trans (by rw [e, map_zero]))
  have h := (((((L.toDiffeomorph.trans T).isLocalDiffeomorph p).comp _ _
    (isLocalDiffeomorphAt_spaceCylinder hne)).comp _ _
      (((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph _).prodMap
        (isLocalDiffeomorphAt_innerHeight above _))).comp _ _
          ((innerTurn above).isLocalDiffeomorph _)).comp _ _
            (isLocalDiffeomorph_cylinderSpace _)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (h.comp _ _ (L.symm.toDiffeomorph.isLocalDiffeomorph _)) ?_
  filter_upwards [isOpen_ne.mem_nhds hp] with q hq
  have hn : ‖Skein.ofCoords3 q‖ = √(sqLength q) := by
    simp [EuclideanSpace.norm_eq, Skein.ofCoords3_apply, Fin.sum_univ_three, sqLength]
  show Knot.coords3 (cylinderSpace (innerTurn above
    (ofSpace (Knot.coords3 (shellCentre + Skein.ofCoords3 q - shellCentre)),
      innerHeight above (exp ((8 * log ‖shellCentre + Skein.ofCoords3 q - shellCentre‖ - 1 + 1)
        / 8))))) = innerSpace above q
  rw [add_sub_cancel_left, Skein.coords3_ofCoords3, hn,
    show (8 * log √(sqLength q) - 1 + 1) / 8 = log √(sqLength q) by ring,
    exp_log (sqrt_pos.2 (sqLength_pos hq))]
  rfl

/-- **The reading is a local diffeomorphism of all of space.** -/
theorem isLocalDiffeomorph_ballReading (above : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ballReading above) := by
  intro p
  rcases eq_or_ne p 0 with rfl | hp
  · cases above
    · have h := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (eventually_contDiffAt_middleInv.mono fun q hq => hq.contMDiffAt)
        (show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) middleInv 0) by
          rw [mfderiv_eq_fderiv, hasFDerivAt_middleInv.fderiv]
          exact bijective_frameMap_middle)
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (h.comp _ _ (isLocalDiffeomorph_far _)) ballReading_lower_eventuallyEq.symm
    · let T : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
        { toEquiv := Equiv.addLeft (middleRadius, (0 : ℝ), (0 : ℝ))
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((T.isLocalDiffeomorph 0).comp _ _ (isLocalDiffeomorph_near _))
        ballReading_upper_eventuallyEq.symm
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((isLocalDiffeomorphAt_innerSpace above hp).comp _ _ (isLocalDiffeomorph_near _))
      ((isOpen_ne.eventually_mem hp).mono fun q hq => (ballReading_of_ne above hq).symm)

/-- **The reading keeps the orientation.** -/
theorem preserves_ballReading (above : Bool) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (BordismB.sphere 2).orientation (ballReading above) := by
  refine Manifold.Orientation.preserves_of_connected (x₀ := 0)
    (isLocalDiffeomorph_ballReading above) ?_
  cases above
  · refine ((preservesAt_far _).comp (preservesAt_space_of_det3_pos ?_)
      (isLocalDiffeomorph_far.mdifferentiable (by simp) _)
      hasFDerivAt_middleInv.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
        ballReading_lower_eventuallyEq.symm
    rw [hasFDerivAt_middleInv.fderiv]
    norm_num [frameMap_apply, det3]
  · have hd : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (middleRadius, (0 : ℝ), (0 : ℝ)) + p)
        (ContinuousLinearMap.id ℝ _) 0 := (hasFDerivAt_id _).const_add _
    refine ((preservesAt_near _).comp (preservesAt_space_of_det3_pos ?_)
      (isLocalDiffeomorph_near.mdifferentiable (by simp) _)
      hd.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
        ballReading_upper_eventuallyEq.symm
    rw [hd.fderiv]
    norm_num [det3]

theorem norm_innerSpace (above : Bool) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    ‖Skein.ofCoords3 (innerSpace above p) - shellCentre‖ =
      if above then innerRadial above √(sqLength p) else (innerRadial above √(sqLength p))⁻¹ := by
  rw [innerSpace, Skein.ofCoords3_coords3, innerTurn_apply above hp, norm_cylinderSpace,
    heightRadius, exp_innerHeight above (sqrt_pos.2 (sqLength_pos hp))]

theorem innerSpace_injective (above : Bool) {p q : ℝ × ℝ × ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : innerSpace above p = innerSpace above q) : p = q := by
  have h' := congrArg spaceCylinder (Knot.coords3_injective h)
  rw [spaceCylinder_cylinderSpace, spaceCylinder_cylinderSpace] at h'
  obtain ⟨hd, hh⟩ := Prod.mk.inj ((innerTurn above).injective h')
  have hr : √(sqLength p) = √(sqLength q) :=
    (strictMonoOn_side_innerHeight above).injOn (sqrt_pos.2 (sqLength_pos hp))
      (sqrt_pos.2 (sqLength_pos hq)) (congrArg (side above * ·) hh)
  have hv := congrArg Subtype.val hd
  rw [val_ofSpace (sqLength_pos hp), val_ofSpace (sqLength_pos hq), hr] at hv
  exact toE3_injective
    (smul_right_injective _ (inv_ne_zero (sqrt_pos.2 (sqLength_pos hq)).ne') hv)

/-- **The reading is injective.** -/
theorem injective_ballReading (above : Bool) : Injective (ballReading above) := by
  have h0 : ∀ q, q ≠ 0 → ballReading above 0 ≠ ballReading above q := by
    intro q hq e
    rw [ballReading_of_ne above hq] at e
    simp only [ballReading, if_true] at e
    cases above
    · exact (compl_range_near.ge (mem_singleton (far 0))) ⟨_, e.symm⟩
    · have h' := norm_innerSpace true hq
      rw [← injective_near e, ← coords3_shellCentre, Skein.ofCoords3_coords3, sub_self,
        norm_zero] at h'
      exact (innerRadial_pos true (sqrt_pos.2 (sqLength_pos hq))).ne h'
  intro p q e
  rcases eq_or_ne p 0 with rfl | hp <;> rcases eq_or_ne q 0 with rfl | hq
  · rfl
  · exact absurd e (h0 q hq)
  · exact absurd e.symm (h0 p hp)
  · rw [ballReading_of_ne above hp, ballReading_of_ne above hq] at e
    exact innerSpace_injective above hp hq (injective_near e)

theorem mem_roundBall_iff {above : Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ roundBall ↔
      innerRadial above √(sqLength p) ≤ exp ((1 + side above) / 8) := by
  have he : innerRadial above 1 = exp ((1 + side above) / 8) := by
    rw [innerRadial_of_ge above (by norm_num), innerLevel_of_ge (by norm_num)]
    norm_num
  rw [← he, (strictMonoOn_innerRadial above).le_iff_le (mem_Ici.2 (sqrt_nonneg _))
    (mem_Ici.2 zero_le_one), sqrt_le_one]
  rfl

/-- Every point of space but the centre of the shell comes from a point of a ball. -/
theorem exists_innerSpace (above : Bool) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ shellCentre)
    (h : (if above then ‖v - shellCentre‖ else ‖v - shellCentre‖⁻¹) ≤
      exp ((1 + side above) / 8)) :
    ∃ p, p ≠ 0 ∧ p ∈ roundBall ∧ innerSpace above p = Knot.coords3 v := by
  set ρ := if above then ‖v - shellCentre‖ else ‖v - shellCentre‖⁻¹ with hρ
  have hn : 0 < ‖v - shellCentre‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have hρ0 : 0 < ρ := by
    rw [hρ]
    split_ifs <;> positivity
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : ρ ∈ innerRadial above '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (contDiff_innerRadial above).continuous.continuousOn
      ⟨(innerRadial_of_le above (by norm_num)).trans_le hρ0.le, h.trans_eq ?_⟩
    rw [innerRadial_of_ge above (by norm_num), innerLevel_of_ge (by norm_num)]
    norm_num
  have hrp : 0 < r := hr0.lt_of_ne fun e => by
    rw [← e, innerRadial_of_le above (by norm_num)] at hr
    exact hρ0.ne hr
  obtain ⟨y, hyt⟩ : ∃ y, innerTurn above (y, innerHeight above r) =
      ((spaceCylinder v).1, innerHeight above r) := by
    obtain ⟨⟨y, s⟩, h'⟩ := (innerTurn above).surjective ((spaceCylinder v).1, innerHeight above r)
    obtain rfl : s = innerHeight above r := congrArg Prod.snd h'
    exact ⟨y, h'⟩
  have hl : sqLength (r • spherePos y) = r ^ 2 := by
    have h1 := sqLength_spherePos y
    simp only [sqLength] at h1 ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination r ^ 2 * h1
  have hs : √(sqLength (r • spherePos y)) = r := by rw [hl, sqrt_sq hrp.le]
  have hy : ofSpace (r • spherePos y) = y :=
    (ofSpace_eq_ofSpace (by rw [sqLength_spherePos]; exact one_pos) hrp rfl).trans
      (ofSpace_spherePos y)
  have hp : r • spherePos y ≠ 0 := fun e => by
    rw [e] at hl
    simp [sqLength] at hl
    exact hrp.ne ((pow_eq_zero_iff two_ne_zero).1 hl.symm).symm
  refine ⟨r • spherePos y, hp, ?_, congrArg Knot.coords3 ?_⟩
  · show sqLength _ ≤ 1
    rw [hl]
    exact pow_le_one₀ hr0 hr1
  rw [hy, hs, hyt]
  refine Eq.trans (congrArg cylinderSpace (Prod.ext (y := spaceCylinder v) rfl ?_))
    (cylinderSpace_spaceCylinder hv)
  show innerHeight above r = 8 * log ‖v - shellCentre‖ - 1
  rw [innerHeight, hr, hρ]
  cases above <;> simp [side, log_inv]

/-- **The upper ball is the closed ball about the centre of the shell.** -/
theorem image_upper_roundBall : ballReading true '' roundBall =
    near '' {q | ‖Skein.ofCoords3 q - shellCentre‖ ≤ exp (1 / 4)} := by
  have he : exp ((1 + side true) / 8) = exp (1 / 4) := by norm_num [side]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rcases eq_or_ne p 0 with rfl | h0
    · refine ⟨(middleRadius, 0, 0), ?_, (if_pos rfl).symm⟩
      show ‖Skein.ofCoords3 (middleRadius, 0, 0) - shellCentre‖ ≤ exp (1 / 4)
      rw [← coords3_shellCentre, Skein.ofCoords3_coords3, sub_self, norm_zero]
      exact (exp_pos _).le
    · refine ⟨_, ?_, (ballReading_of_ne true h0).symm⟩
      show ‖_‖ ≤ _
      rw [norm_innerSpace true h0, if_pos rfl, ← he]
      exact mem_roundBall_iff.1 hp
  · rintro _ ⟨q, hq, rfl⟩
    rcases eq_or_ne (Skein.ofCoords3 q) shellCentre with h0 | h0
    · refine ⟨0, by simp [roundBall], (if_pos rfl).trans (congrArg near ?_)⟩
      rw [← coords3_shellCentre, ← h0, Skein.coords3_ofCoords3]
    · obtain ⟨p, hp0, hp, hpq⟩ := exists_innerSpace true h0 (by rw [if_pos rfl, he]; exact hq)
      refine ⟨p, hp, (ballReading_of_ne true hp0).trans (congrArg near ?_)⟩
      rw [hpq, Skein.coords3_ofCoords3]

/-- **The lower ball is the outside of the inner sphere with the point at infinity.** -/
theorem image_lower_roundBall : ballReading false '' roundBall =
    (near '' {q | ‖Skein.ofCoords3 q - shellCentre‖ < 1})ᶜ := by
  have he : exp ((1 + side false) / 8) = 1 := by norm_num [side]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he'⟩
    rcases eq_or_ne p 0 with rfl | h0
    · exact (compl_range_near.ge (mem_singleton (far 0))) ⟨q, he'.trans (if_pos rfl)⟩
    · rw [ballReading_of_ne false h0] at he'
      have h1 := (mem_roundBall_iff (above := false)).1 hp
      rw [injective_near he', mem_ofPred_eq, norm_innerSpace false h0, if_neg (by simp),
        inv_lt_one₀ (innerRadial_pos false (sqrt_pos.2 (sqLength_pos h0)))] at hq
      rw [he] at h1
      exact hq.not_ge h1
  · intro x hx
    by_cases hr : x ∈ range near
    · obtain ⟨q, rfl⟩ := hr
      have hq : 1 ≤ ‖Skein.ofCoords3 q - shellCentre‖ := not_lt.1 fun h => hx ⟨q, h, rfl⟩
      have h0 : Skein.ofCoords3 q ≠ shellCentre := fun e => by
        rw [e, sub_self, norm_zero] at hq
        linarith
      obtain ⟨p, hp0, hp, hpq⟩ := exists_innerSpace false h0
        (by rw [if_neg (by simp), he]; exact inv_le_one_of_one_le₀ hq)
      refine ⟨p, hp, (ballReading_of_ne false hp0).trans (congrArg near ?_)⟩
      rw [hpq, Skein.coords3_ofCoords3]
    · refine ⟨0, by simp [roundBall], ?_⟩
      rw [show x = far 0 from compl_range_near.le hr]
      exact if_pos rfl

end DefectTQFT.FRS.SphereSketch

end

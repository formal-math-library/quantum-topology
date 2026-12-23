/-
The standard double is surgery of the sphere on circles framed in their planes.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Bend
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyModel.Bands

/-!
# The standard double as surgery on `g` circles

The double of the handlebody of genus `g` is the result of surgery of the sphere on the circles
`uCoord = sphereCentre g i` framed in their planes.  The upper half of the sphere goes to the first
copy of the handlebody and the mirror goes to the exchange of the copies.

## Main definitions

* `Canon.DoubleModel.sphereTube`, `Canon.DoubleModel.doublePoint`, `Canon.DoubleModel.beltTube`.

## Main results

* `Canon.DoubleModel.isFramedSurgeryGluing_standardDouble`.
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff

namespace Canon.DoubleModel

open Canon.Manifold HandlebodyProfile RegularFunction

variable (g : ℕ)

/-- The tube about a circle of the sphere. -/
def sphereTube (i : Fin g) : Circle × ℂ → SphereThree :=
  circleTube (sphereCentre g i) (tubeRadius g)

/-- The gluing map onto the double. -/
def doublePoint (q : SphereThree) : (doubleGluing g).Space := unbend g (ofSphere g q)

/-- The solid torus about a belt circle of the double. -/
def beltTube (i : Fin g) (p : Circle × ℂ) : (doubleGluing g).Space := unbend g (modelTube g i p)

/-- The tubes about the circles of the sphere are framed link tubes. -/
theorem isFramedLinkTubes_sphereTube :
    IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube g) :=
  isFramedLinkTubes_circleTube (fun _ => tubeRadius_pos g) abs_sphereCentre_add_tubeRadius_le
    (pairwise_tubeRadius_le g)

/-- The complement of the cores of the tubes is the sphere without the circles. -/
theorem compl_iUnion_coreCircle_sphereTube :
    (⋃ i, coreCircle (sphereTube g i))ᶜ = offCircles g := by
  ext q
  simp [sphereTube, coreCircle_circleTube, offCircles]

/-- The sphere without the circles is connected. -/
theorem isPreconnected_offCircles : IsPreconnected (offCircles g) := by
  rw [← compl_iUnion_coreCircle_sphereTube]
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : ConnectedSpace SphereThree :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  refine isPreconnected_compl_of_subset_curves (I := 𝓡 3) (s := fun _ : Fin g => univ)
    (γ := fun i t => sphereTube g i (Circle.exp t, 0)) (by simp) (fun i t _ => ?_) ?_ ?_
  · have h : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun t : ℝ => (Circle.exp t, (0 : ℂ)) :=
      contMDiff_circleExp.prodMk contMDiff_const
    exact (((contMDiff_circleTube (tubeRadius_pos g)
      (abs_sphereCentre_add_tubeRadius_le i)).comp h) t).of_le (by simp)
  · exact isClosed_iUnion_of_finite fun i => (isCompact_range
      ((contMDiff_circleTube (tubeRadius_pos g) (abs_sphereCentre_add_tubeRadius_le
          i)).continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed
  · refine iUnion_mono fun i => ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨(z : ℂ).arg, mem_univ _, congrArg (fun w => sphereTube g i (w, 0)) (Circle.exp_arg z)⟩

/-- A point of the double is off the belts exactly when its image lies outside every hole. -/
theorem mem_offBelts_bendMap_iff {p : (doubleGluing g).Space} :
    bendMap g p ∈ offBelts g ↔ ∀ i, 0 < holeGap g i (bendMap g p).1 :=
  ⟨fun h => h.2, fun h => ⟨bendMap_mem g p, h⟩⟩

/-- The points of the double off the belts form an open set. -/
theorem isOpen_offBelts_preimage : IsOpen (bendMap g ⁻¹' offBelts g) := by
  rw [show bendMap g ⁻¹' offBelts g = ⋂ i, {p | 0 < holeGap g i (bendMap g p).1} by
    ext p; simp [mem_offBelts_bendMap_iff]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((contDiff_holeGap i).continuous.comp (continuous_fst.comp (contMDiff_bendMap g).continuous))

/-- The map to the sphere is smooth off the belts. -/
theorem contMDiffAt_toSphere {p : ℂ × ℂ} (hp : p ∈ offBelts g) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (toSphere g) p := by
  have hz := hp.2
  have hR := two_le_discRadius g
  have hu : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => squeezeHoles g q.1) p :=
    (contDiffAt_squeezeHoles hz).comp p contDiffAt_fst
  have h : ContDiffAt ℝ ∞ (spherePair g) p :=
    (((((contDiffAt_shareRatio hR _).comp p (contDiff_normSq.contDiffAt.comp p hu)).sqrt
      (shareRatio_pos hR _).ne')).smul hu).prodMk
      (((contDiffAt_fibreFactor hz).comp p contDiffAt_fst).smul contDiffAt_snd)
  refine (contMDiffOn_ofModel.contMDiffAt
    ((isOpen_ne_fun contDiff_modelVec.continuous continuous_const).mem_nhds ?_)).comp p
      h.contMDiffAt
  intro h0
  have := norm_modelVec_sq (spherePair g p)
  rw [normSq_spherePair hp, h0, norm_zero] at this
  norm_num at this

/-- The gluing map is smooth off the circles. -/
theorem contMDiffAt_doublePoint {q : SphereThree} (hq : q ∈ offCircles g) :
    ContMDiffAt (𝓡 3) (collarModel 2) ∞ (doublePoint g) q := by
  refine ((contMDiffWithinAt_unbend (ofSphere_mem hq).1).comp q
    (contMDiffAt_ofSphere hq).contMDiffWithinAt (s := offCircles g)
    fun r hr => (ofSphere_mem hr).1).contMDiffAt ((isOpen_offCircles g).mem_nhds hq)

/-- Off the circles the gluing map followed by the bending is the map to the model. -/
theorem bendMap_doublePoint {q : SphereThree} (hq : q ∈ offCircles g) :
    bendMap g (doublePoint g q) = ofSphere g q :=
  bendMap_unbend (ofSphere_mem hq).1

/-- The gluing map is a local diffeomorphism off the circles. -/
theorem isLocalDiffeomorphAt_doublePoint {q : SphereThree} (hq : q ∈ offCircles g) :
    IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (doublePoint g) q :=
  ⟨{ toFun := doublePoint g
     invFun := fun p => toSphere g (bendMap g p)
     source := offCircles g
     target := bendMap g ⁻¹' offBelts g
     map_source' := fun r hr => by
       show bendMap g (doublePoint g r) ∈ offBelts g
       rw [bendMap_doublePoint g hr]
       exact ofSphere_mem hr
     map_target' := fun p hp => toSphere_mem hp
     left_inv' := fun r hr => by rw [bendMap_doublePoint g hr, toSphere_ofSphere hr]
     right_inv' := fun p hp => by
       show unbend g (ofSphere g (toSphere g (bendMap g p))) = p
       rw [ofSphere_toSphere hp, unbend_bendMap]
     open_source := isOpen_offCircles g
     open_target := isOpen_offBelts_preimage g
     contMDiffOn_toFun := fun r hr => (contMDiffAt_doublePoint g hr).contMDiffWithinAt
     contMDiffOn_invFun := fun p hp => ((contMDiffAt_toSphere g hp).comp p
       (contMDiff_bendMap g p)).contMDiffWithinAt },
    hq, fun _ _ => rfl⟩

/-- A point of the model lies over no centre of a hole. -/
theorem fst_ne_holeCentre_of_mem {p : ℂ × ℂ} (hp : p ∈ modelSet g) (i : Fin g) :
    p.1 ≠ holeCentre g i := by
  intro h
  have := (le_of_planeProfile_nonneg (show 0 ≤ planeProfile g p.1 by
    rw [show planeProfile g p.1 = normSq p.2 from hp]; exact normSq_nonneg _)).2 i
  rw [h] at this
  simp [holeGap] at this
  norm_num at this

/-- A belt tube followed by the bending is the tube of the model. -/
theorem bendMap_beltTube (i : Fin g) (p : Circle × ℂ) :
    bendMap g (beltTube g i p) = modelTube g i p :=
  bendMap_unbend (modelTube_mem i p).1

/-- The region of a belt tube is open. -/
theorem isOpen_beltRegion (i : Fin g) : IsOpen (bendMap g ⁻¹' modelTubeRegion g i) := by
  have hc := (contMDiff_bendMap g).continuous
  exact (isOpen_lt ((contDiff_holeGap i).continuous.comp (continuous_fst.comp hc))
    continuous_const).inter (isOpen_lt (continuous_norm.comp (continuous_snd.comp hc))
      continuous_const)

/-- A belt tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_beltTube (i : Fin g) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ (beltTube g i) := fun p => ⟨{
    toFun := beltTube g i
    invFun := fun r => modelTubeInv g i (bendMap g r)
    source := univ
    target := bendMap g ⁻¹' modelTubeRegion g i
    map_source' := fun r _ => by
      show bendMap g (beltTube g i r) ∈ modelTubeRegion g i
      rw [bendMap_beltTube]
      exact (modelTube_mem i r).2
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun r _ => by rw [bendMap_beltTube, modelTubeInv_modelTube]
    right_inv' := fun r hr => by
      show unbend g (modelTube g i (modelTubeInv g i (bendMap g r))) = r
      rw [modelTube_modelTubeInv (bendMap_mem g r) hr, unbend_bendMap]
    open_source := isOpen_univ
    open_target := isOpen_beltRegion g i
    contMDiffOn_toFun := fun r _ => (contMDiffWithinAt_unbend (modelTube_mem i r).1).comp r
      ((contMDiff_modelTube i r).contMDiffWithinAt) fun s _ => (modelTube_mem i s).1
    contMDiffOn_invFun := fun r hr => ((contMDiffAt_modelTubeInv
      (fst_ne_holeCentre_of_mem g (bendMap_mem g r) i) hr.2).comp r
        (contMDiff_bendMap g r)).contMDiffWithinAt },
    mem_univ p, fun _ _ => rfl⟩

/-- A belt tube is an open embedding. -/
theorem isOpenEmbedding_beltTube (i : Fin g) : IsOpenEmbedding (beltTube g i) :=
  (isLocalDiffeomorph_beltTube g i).isLocalHomeomorph.isOpenEmbedding_of_injective
    fun p q h => by
      rw [← modelTubeInv_modelTube i p, ← modelTubeInv_modelTube i q, ← bendMap_beltTube,
        ← bendMap_beltTube, h]

/-! ### The orientation -/

/-- The orientation of the double. -/
abbrev doubleOrientation : ManifoldOrientation (collarModel 2) (doubleGluing g).Space :=
  (standardFilling g).compOrientation (standardFilling g).reverse

/-- The chart of the sphere about the point on the axis of the fibre, read in space. -/
def axisChart (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pairSpace (ofSphere g (toSphereThree v))

/-- The base point. -/
def axisPoint : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The base point is on the axis of the fibre. -/
theorem uCoord_axisPoint : uCoord (toSphereThree axisPoint) = 0 := by
  refine Complex.ext ?_ ?_ <;>
    simp [uCoord, axisPoint, toSphereThree, SphereThree.mk', sqLength]

/-- The base point is off the circles. -/
theorem axisPoint_mem : toSphereThree axisPoint ∈ offCircles g := fun i h => by
  rw [uCoord_axisPoint] at h
  exact (sphereCentre_pos i).ne (ofReal_inj.1 (ofReal_zero.trans h))

/-- The share of the sphere in the middle of the disc, inverted. -/
def middlePoint (u : ℂ) : ℂ := √(discRadius g ^ 2 + 1) • u

/-- In the middle of the disc, away from the holes, the map to the model is a rescaling in each
coordinate. -/
theorem ofSphere_of_middle {q : SphereThree}
    (h1 : normSq (middlePoint g (uCoord q)) < discRadius g ^ 2 - 1 / 2)
    (h2 : ∀ i, 1 / 2 < holeGap g i (middlePoint g (uCoord q))) :
    ofSphere g q = (middlePoint g (uCoord q),
      (√((1 - normSq (uCoord q)) / edge))⁻¹ • fibreCoord q) := by
  set z := middlePoint g (uCoord q)
  have hC : (0 : ℝ) < discRadius g ^ 2 + 1 := by positivity
  have hs : sphereShare (discRadius g) (normSq z) = normSq (uCoord q) := by
    rw [sphereShare, shareRatio_of_le h1.le]
    simp only [z, middlePoint, normSq_smul, Real.sq_sqrt hC.le]
    field_simp
  have hp : planePoint g (uCoord q) = z := by
    rw [planePoint, ← hs, shareInv_sphereShare (by linarith), shareRatio_of_le h1.le, one_div,
      Real.sqrt_inv, inv_inv]
    rfl
  have hfar : ∀ i, 3 / 8 ≤ holeGap g i z := fun i => by linarith [h2 i]
  have hprof : planeProfile g z = edge := HandlebodyProfile.profile_eq_edge fun k => by
    cases k with
    | none => rw [factor_none]; linarith
    | some i => rw [factor_some]; exact (h2 i).le
  rw [ofSphere, hp, unsqueezeHoles_of_far hfar,
    fibreFactor_of_pos (by rw [hprof]; exact edge_pos), squeezeHoles_of_far hfar, hs, hprof]

/-- The derivative of the chart at the base point has negative determinant. -/
theorem det_fderiv_axisChart_neg :
    LinearMap.det (fderiv ℝ (axisChart g) axisPoint).toLinearMap < 0 := by
  set c := √(discRadius g ^ 2 + 1) with hcdef
  have hc : 0 < c := sqrt_scale_pos g
  set u : EuclideanSpace ℝ (Fin 3) → ℂ := fun v => uCoord (toSphereThree v) with hudef
  have hucont : Continuous u := continuous_uCoord.comp contMDiff_toSphereThree.continuous
  have hu0 : u axisPoint = 0 := uCoord_axisPoint
  have hm : Continuous fun v => middlePoint g (u v) := hucont.const_smul c
  have hnear : ∀ᶠ v in 𝓝 axisPoint, normSq (middlePoint g (u v)) < discRadius g ^ 2 - 1 / 2 ∧
      ∀ i, 1 / 2 < holeGap g i (middlePoint g (u v)) := by
    refine Filter.Eventually.and ((isOpen_lt (continuous_normSq.comp hm) continuous_const).mem_nhds
        ?_)
      (eventually_all.2 fun i => (isOpen_lt continuous_const
        ((contDiff_holeGap i).continuous.comp hm)).mem_nhds ?_)
    · show normSq (middlePoint g (u axisPoint)) < _
      rw [hu0, middlePoint, smul_zero, map_zero]
      nlinarith [two_le_discRadius g]
    · show 1 / 2 < holeGap g i (middlePoint g (u axisPoint))
      rw [hu0, middlePoint, smul_zero, holeGap, zero_sub, normSq_neg, normSq_ofReal]
      have h3 : (3 : ℝ) ≤ holeCentre g i := by
        simp only [holeCentre]; linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
      nlinarith
  set k : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => (√((1 - normSq (u v)) / edge))⁻¹ with hkdef
  have heq : axisChart g =ᶠ[𝓝 axisPoint] fun v =>
      !₂[c * (2 * v 0) * (sqLength v + 1)⁻¹, c * (sqLength v - 1) * (sqLength v + 1)⁻¹,
        k v * (2 * v 1 * (sqLength v + 1)⁻¹)] := by
    filter_upwards [hnear] with v hv
    rw [axisChart, ofSphere_of_middle g hv.1 hv.2]
    change pairSpace (middlePoint g (uCoord (toSphereThree v)),
      k v • fibreCoord (toSphereThree v)) = _
    generalize k v = κ
    ext i
    fin_cases i <;>
      simp [pairSpace, middlePoint, uCoord, fibreCoord, toSphereThree, SphereThree.mk', hcdef,
        div_eq_mul_inv] <;> ring
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) axisPoint := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hS : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => sqLength v)
      ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) axisPoint := by
    refine (((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)).congr_fderiv
      ?_).congr_of_eventuallyEq (.of_forall fun v => by simp [sqLength])
    ext v
    simp [axisPoint]
  have hS0 : sqLength axisPoint = 1 := by simp [axisPoint, sqLength]
  have hinv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (sqLength v + 1)⁻¹) _ axisPoint :=
    (hasDerivAt_inv (by rw [hS0]; norm_num)).comp_hasFDerivAt axisPoint (hS.add_const 1)
  have hu : DifferentiableAt ℝ u axisPoint :=
    mdifferentiableAt_iff_differentiableAt.1
      ((contMDiff_uCoord.comp contMDiff_toSphereThree).mdifferentiableAt (by simp))
  have hk0 : k axisPoint = √edge := by
    simp [hkdef, hu0]
  have hk : DifferentiableAt ℝ k axisPoint := by
    have hn : DifferentiableAt ℝ (fun v => (1 - normSq (u v)) / edge) axisPoint := by
      have h2 : DifferentiableAt ℝ (fun v => normSq (u v)) axisPoint :=
        (contDiff_normSq.differentiable (by simp) _).comp axisPoint hu
      simpa only [div_eq_mul_inv] using (h2.const_sub 1).fun_mul (differentiableAt_const edge⁻¹)
    refine (hn.sqrt ?_).inv ?_ <;> simp [hu0, edge_pos.ne', (Real.sqrt_pos.2 edge_pos).ne']
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[c * v 0, c * v 2, √edge * v 1]
        map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have hL : HasFDerivAt (axisChart g) L axisPoint := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((((hcoord 0).const_mul 2).const_mul c).mul hinv).congr_fderiv ?_
      ext v
      simp [L, axisPoint, sqLength]
      ring
    · refine (((hS.sub_const 1).const_mul c).mul hinv).congr_fderiv ?_
      ext v
      simp [L, axisPoint, sqLength]
      ring
    · refine (hk.hasFDerivAt.mul (((hcoord 1).const_mul 2).mul hinv)).congr_fderiv ?_
      ext v
      rw [hk0]
      simp [L, axisPoint, sqLength]
      left
      ring
  rw [hL.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [L, LinearMap.toMatrix_apply]
  have := Real.sqrt_pos.2 edge_pos
  positivity

/-- The gluing map preserves the orientation off the circles. -/
theorem preservesOrientationAt_doublePoint {q : SphereThree} (hq : q ∈ offCircles g) :
    PreservesOrientationAt (ManifoldOrientation.sphere 3) (doubleOrientation g)
      (doublePoint g) q := by
  refine PreservesOrientationAt.of_isPreconnected (isPreconnected_offCircles g)
    (fun r hr => (contMDiffAt_doublePoint g hr).of_le (by simp))
    (fun r hr => bijective_differential (isLocalDiffeomorphAt_doublePoint g hr) (by simp))
    (axisPoint_mem g) ?_ hq
  have hs := isLocalDiffeomorphAt_doublePoint g (axisPoint_mem g)
  have hsd : MDifferentiableAt (𝓡 3) (collarModel 2) (doublePoint g) (toSphereThree axisPoint) :=
    hs.mdifferentiableAt (by simp)
  refine (preservesOrientationAt_toSphereThree axisPoint).of_comp_right ?_ hsd
    (contMDiff_toSphereThree.mdifferentiableAt (by simp))
  -- near the point the gluing map is the inclusion of the first copy
  have hofc : ContinuousAt (fun v => ofSphere g (toSphereThree v)) axisPoint :=
    ((contMDiffAt_ofSphere (axisPoint_mem g)).comp axisPoint
      (contMDiff_toSphereThree _)).continuousAt
  have hmem : ∀ᶠ v in 𝓝 axisPoint, toSphereThree v ∈ offCircles g :=
    (contMDiff_toSphereThree.continuous.continuousAt).preimage_mem_nhds
      ((isOpen_offCircles g).mem_nhds (axisPoint_mem g))
  have hmid := ofSphere_of_middle g (q := toSphereThree axisPoint)
    (by rw [middlePoint, uCoord_axisPoint, smul_zero, map_zero]
        nlinarith [two_le_discRadius g])
    (fun i => by
      rw [middlePoint, uCoord_axisPoint, smul_zero, holeGap, zero_sub, normSq_neg, normSq_ofReal]
      have h3 : (3 : ℝ) ≤ holeCentre g i := by
        simp only [holeCentre]; linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
      nlinarith)
  rw [middlePoint, uCoord_axisPoint, smul_zero, map_zero, sub_zero] at hmid
  have him : 0 < (ofSphere g (toSphereThree axisPoint)).2.im := by
    rw [hmid]
    simp [fibreCoord, axisPoint, toSphereThree, SphereThree.mk', sqLength, edge_pos]
  have hrd : collarLevel g 2 < rounded g (pairSpace (ofSphere g (toSphereThree axisPoint))) := by
    have e := mem_modelSet_iff.1 (ofSphere_mem (axisPoint_mem g)).1
    rw [e, hmid]
    simp [fibreCoord, axisPoint, toSphereThree, SphereThree.mk', sqLength]
    norm_num [mul_pow, Real.sq_sqrt edge_pos.le]
    obtain ⟨y, -, hy⟩ := StandardCollar.exists_climb_eq g (Classical.arbitrary (Surface g))
      (collarLevel_mem g 3).1 (collarLevel_mem g 3).2
    have h3 : collarLevel g 3 = rounded g (StandardCollar.normalMap g y) :=
      (congrArg Prod.snd hy).symm
    refine ((strictMono_collarLevel g) (show (2 : ℝ) < 3 by norm_num)).trans_le (h3.trans_le ?_)
    exact (sub_le_self _ (sq_nonneg _)).trans (profile_le_edge g _)
  have hev : ∀ᶠ v in 𝓝 axisPoint, (doublePoint g ∘ toSphereThree) v =
      upperCopy g ((handlebodyDomain g).retract (axisChart g v)) ∧
      collarLevel g 2 < rounded g (axisChart g v) := by
    filter_upwards [hmem, hofc.preimage_mem_nhds
      ((isOpen_lt continuous_const (continuous_im.comp continuous_snd)).mem_nhds him),
      hofc.preimage_mem_nhds ((isOpen_lt continuous_const
        ((contDiff_rounded g).continuous.comp contDiff_pairSpace.continuous)).mem_nhds hrd)]
      with v hv h1 h2
    exact ⟨eq_unbend_upper (ofSphere_mem hv).1 h2 h1, h2⟩
  have hax : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (axisChart g) axisPoint :=
    (contDiff_pairSpace.contMDiff _).comp axisPoint
      ((contMDiffAt_ofSphere (axisPoint_mem g)).comp axisPoint (contMDiff_toSphereThree _))
  have hhalf := level_half_lt_collarLevel_two.trans hrd
  have hret : ContMDiffAt (𝓡 3) (collarModel 2) ∞
      ((handlebodyDomain g).retract ∘ axisChart g) axisPoint :=
    (eventually_retract hhalf).comp axisPoint hax
  have hin : (handlebodyDomain g).val ((handlebodyDomain g).retract (axisChart g axisPoint)) =
      axisChart g axisPoint := (handlebodyDomain g).val_retract hhalf.le
  have hz := mem_away_of_lt (g := g) (z := (handlebodyDomain g).retract (axisChart g axisPoint))
    (by rw [hin]; exact hhalf)
  have : IsManifold ((𝓡 2).prod (𝓡∂ 1)) 1 (handlebodyDomain g).Space :=
    IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by simp)
  have hneg : PreservesOrientationAt (standardOrientation 3)
      (-(handlebodyDomain g).orientation)
      ((handlebodyDomain g).retract ∘ axisChart g) axisPoint := by
    refine PreservesOrientationAt.of_comp_left (g := (handlebodyDomain g).val)
      (o'' := -standardOrientation 3)
      (preservesOrientationAt_neg_neg_iff.2 ((handlebodyDomain g).isOrientationPreserving_val _))
      (PreservesOrientationAt.congr ?_ (f := axisChart g) ?_)
      (((handlebodyDomain g).contMDiff_val _).mdifferentiableAt (by simp))
      (hret.mdifferentiableAt (by simp))
    · rw [← preservesOrientationAt_neg_left_iff]
      have e : (ManifoldOrientation.ofVectorSpace (-euclideanOrientation 3) :
          ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = -standardOrientation 3 := by
        ext x; rfl
      rw [← e]
      exact preservesOrientationAt_neg_standard_of_det_neg (det_fderiv_axisChart_neg g)
    · filter_upwards [hev] with v hv
      exact (handlebodyDomain g).val_retract (level_half_lt_collarLevel_two.trans hv.2).le
  have : IsManifold (collarModel 2) 1 (standardFilling g).carrier :=
    IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by simp)
  have hcomp : PreservesOrientationAt (standardOrientation 3) (doubleOrientation g)
      (upperCopy g ∘ ((handlebodyDomain g).retract ∘ axisChart g)) axisPoint :=
    PreservesOrientationAt.comp (N := (standardFilling g).carrier) (g := upperCopy g)
      ((doubleGluing g).preservesOrientationAt_inl hz.1) hneg
      (((doubleGluing g).isLocalDiffeomorphAt_inl hz.1).mdifferentiableAt (by simp))
      (hret.mdifferentiableAt (by simp))
  exact hcomp.congr (hev.mono fun v hv => hv.1)

/-! ### The surgery -/

/-- The standard double is surgery of the sphere on the circles framed in their planes. -/
theorem isFramedSurgeryGluing_standardDouble :
    IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (standardDouble g).orientation
      (sphereTube g) (beltTube g) (doublePoint g) where
  link := isFramedLinkTubes_sphereTube g
  newTube_isOpenEmbedding := isOpenEmbedding_beltTube g
  newTube_isLocalDiffeomorph := isLocalDiffeomorph_beltTube g
  newTube_disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have h := congrArg (bendMap g) hz'
    simp only [bendMap_beltTube] at h
    exact disjoint_left.1 (disjoint_modelTubeRegion hij) (modelTube_mem i (z, 0)).2
      (h ▸ (modelTube_mem j (z', 0)).2)
  contMDiffOn := by
    rw [compl_iUnion_coreCircle_sphereTube]
    exact fun q hq => (contMDiffAt_doublePoint g hq).contMDiffWithinAt
  injOn := by
    rw [compl_iUnion_coreCircle_sphereTube]
    intro p hp q hq h
    rw [← toSphere_ofSphere hp, ← bendMap_doublePoint g hp, h, bendMap_doublePoint g hq,
      toSphere_ofSphere hq]
  image_compl := by
    rw [compl_iUnion_coreCircle_sphereTube]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩ hm
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
      refine notMem_offBelts_modelTube_zero i z ?_
      rw [← bendMap_beltTube, show beltTube g i (z, 0) = doublePoint g q from hz,
        bendMap_doublePoint g hq]
      exact ofSphere_mem hq
    · intro hp
      have hb : bendMap g p ∈ offBelts g := by
        by_contra hb
        obtain ⟨i, z, hz⟩ := exists_modelTube_zero_eq (bendMap_mem g p) hb
        refine hp (mem_iUnion.2 ⟨i, z, ?_⟩)
        show unbend g (modelTube g i (z, 0)) = p
        rw [hz]
        exact unbend_bendMap g p
      refine ⟨toSphere g (bendMap g p), toSphere_mem hb, ?_⟩
      show unbend g (ofSphere g _) = p
      rw [ofSphere_toSphere hb]
      exact unbend_bendMap g p
  orientation p hp := preservesOrientationAt_doublePoint g (by
    rw [← compl_iUnion_coreCircle_sphereTube]
    exact fun hm => by obtain ⟨i, hi⟩ := mem_iUnion.1 hm; exact hp i hi)
  gluing i z x hx := congrArg (unbend g) (ofSphere_circleTube i hx)

end Canon.DoubleModel

end

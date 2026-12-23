/-
The pair of pants with the twist along a boundary circle.
-/
import Canon.Lemmas.HomologyCylinder.DiscModel
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TripleReading
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Manifold.Orientation.Euclidean
import Canon.Surface.JohnsonHomomorphism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# A surface without a Johnson homomorphism

The pair of pants is a smooth surface with three boundary circles.  The twist along the circle
through the base point fixes the boundary and acts trivially on the first homology, of rank two,
but moves a loop by the commutator of the two generators.  As `Λ³H = 0` no homomorphism is a
Johnson homomorphism.

## Main results

* `FiniteTypeFoundations.PantsTwist.isOfType_pants`: the type `(0, 3, 0)`.
* `FiniteTypeFoundations.PantsTwist.not_isJohnsonHomomorphism`: there is no Johnson homomorphism.
-/

open Set Filter Topology Metric Manifold Module
open scoped Manifold ContDiff commutatorElement Real

noncomputable section

namespace FiniteTypeFoundations.PantsTwist

open HomologyCylinder.Disc (rotVec rotVec_zero rotVec_rotVec norm_rotVec continuous_rotVec)
open Surface.PointPush (twicePuncturedPlane mem_twicePuncturedPlane pantsBase pantsLoopZero
  pantsLoopOne exists_mulEquiv_freeGroup_pantsLoop)

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The centre of the hole off the origin. -/
def centre : Plane := !₂[1, 0]

/-- The pair of pants: the disc of radius three without the open discs of radius `1 / 2` about
`(0, 0)` and of radius `1 / 4` about `(1, 0)`. -/
def pants : Set Plane := {v | 1 / 2 ≤ ‖v‖ ∧ 1 / 4 ≤ ‖v - centre‖ ∧ ‖v‖ ≤ 3}

/-- The square of the norm in the plane. -/
theorem norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The norm of the centre. -/
theorem norm_centre : ‖centre‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_sq_plane]
  simp [centre]

/-- Near a circle that bounds it the pair of pants is a regular sublevel set. -/
theorem exists_domainChart_of_circle {p v : Plane} {σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r)
    (hv : ‖v - p‖ = r) {O : Set Plane} (hO : IsOpen O) (hvO : v ∈ O)
    (hK : ∀ y ∈ O, y ∈ pants ↔ 0 ≤ σ * (‖y - p‖ ^ 2 - r ^ 2)) :
    ∃ c : DomainChart (𝓡∂ 2) pants, v ∈ c.source := by
  have hd : HasFDerivAt (fun y : Plane => σ * (‖y - p‖ ^ 2 - r ^ 2))
      (σ • (2 • (innerSL ℝ (v - p)).comp (ContinuousLinearMap.id ℝ Plane))) v :=
    ((((hasFDerivAt_id v).sub_const p).norm_sq).sub_const _).const_mul σ
  refine DomainChart.exists_of_regular finrank_euclideanSpace_fin hO hvO
    (F := fun y => σ * (‖y - p‖ ^ 2 - r ^ 2)) ?_ ?_ hK
  · exact (contDiff_const.mul (((contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const)).sub contDiff_const)).contDiffOn
  · intro h0
    rw [hd.fderiv] at h0
    have h1 := DFunLike.congr_fun h0 (v - p)
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      zero_apply, hv, smul_eq_mul, nsmul_eq_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1 | h1
    · exact hσ h1
    · norm_num at h1
    · exact (pow_ne_zero 2 hr.ne') h1

/-- Points off the three circles are interior. -/
theorem mem_interior_pants {v : Plane} (h0 : 1 / 2 < ‖v‖) (h1 : 1 / 4 < ‖v - centre‖)
    (h2 : ‖v‖ < 3) : v ∈ interior pants :=
  interior_maximal (fun y (hy : 1 / 2 < ‖y‖ ∧ 1 / 4 < ‖y - centre‖ ∧ ‖y‖ < 3) =>
      (⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩ : y ∈ pants))
    ((isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isOpen_lt continuous_norm continuous_const))) ⟨h0, h1, h2⟩

/-- The pair of pants is a smooth domain. -/
theorem exists_domainChart (x : pants) :
    ∃ c : DomainChart (𝓡∂ 2) pants, (x : Plane) ∈ c.source := by
  obtain ⟨h0, h1, h2⟩ := x.2
  have tri := norm_sub_norm_le (x : Plane) centre
  have tri' := norm_sub_norm_le centre (x : Plane)
  rw [norm_centre] at tri tri'
  rw [norm_sub_rev centre] at tri'
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact DomainChart.exists_of_mem_interior finrank_euclideanSpace_fin
          (mem_interior_pants h0 h1 h2)
      · refine exists_domainChart_of_circle (p := 0) (σ := -1) (r := 3) (by norm_num) (by norm_num)
          (by rwa [sub_zero]) (O := {y | 1 / 2 < ‖y‖ ∧ 1 / 4 < ‖y - centre‖})
          ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const
            (continuous_norm.comp (continuous_id.sub continuous_const)))) ⟨h0, h1⟩ fun y hy => ?_
        rw [sub_zero]
        constructor
        · intro h
          nlinarith [h.2.2, norm_nonneg y]
        · exact fun h => ⟨hy.1.le, hy.2.le, by nlinarith [norm_nonneg y]⟩
    · refine exists_domainChart_of_circle (p := centre) (σ := 1) (r := 1 / 4) one_ne_zero
        (by norm_num) h1.symm (O := {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 3})
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)) ⟨h0, by linarith⟩ fun y hy => ?_
      constructor
      · intro h
        nlinarith [h.2.1, norm_nonneg (y - centre)]
      · exact fun h => ⟨hy.1.le, by nlinarith [norm_nonneg (y - centre)], hy.2.le⟩
  · refine exists_domainChart_of_circle (p := 0) (σ := 1) (r := 1 / 2) one_ne_zero (by norm_num)
      (by rw [sub_zero]; exact h0.symm) (O := {y | 1 / 4 < ‖y - centre‖ ∧ ‖y‖ < 3})
      ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isOpen_lt continuous_norm continuous_const)) ⟨by linarith, by linarith⟩ fun y hy => ?_
    rw [sub_zero]
    constructor
    · intro h
      nlinarith [h.1, norm_nonneg y]
    · exact fun h => ⟨by nlinarith [norm_nonneg y], hy.1.le, hy.2.le⟩

instance : ChartedSpace (EuclideanHalfSpace 2) pants :=
  DomainChart.chartedSpace exists_domainChart

instance : IsManifold (𝓡∂ 2) ∞ pants :=
  DomainChart.isManifold exists_domainChart

/-- The orientation of the pair of pants. -/
def orientation : Manifold.Orientation (𝓡∂ 2) pants :=
  (Manifold.Orientation.euclidean 2).comap Subtype.val
    ((DomainChart.contMDiff_val exists_domainChart).of_le (by simp))
    (DomainChart.bijective_mfderiv_val exists_domainChart rfl)

/-- The pair of pants has genus zero and three boundary circles. -/
theorem isOfType_pants : Surface.IsOfType pants 0 3 0 := by
  let a : Fin 2 → Plane := ![0, (1 / 3 : ℝ) • centre]
  let r : Fin 2 → ℝ := ![1 / 6, 1 / 12]
  have hc : ‖(1 / 3 : ℝ) • centre‖ = 1 / 3 := by
    rw [norm_smul, norm_centre, mul_one, Real.norm_of_nonneg (by norm_num)]
  have h := Surface.isOfType_closedBall_diff_balls (k := 2) a r
    (fun i => by fin_cases i <;> norm_num [r])
    (fun i => by
      refine closedBall_subset_ball' ?_
      rw [dist_zero_right]
      fin_cases i <;> norm_num [a, r, hc])
    (fun i j hij => by
      refine closedBall_disjoint_closedBall ?_
      rw [dist_eq_norm]
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | norm_num [a, r, hc, norm_centre, norm_smul, norm_neg])
  refine h.of_homeomorph ((Homeomorph.smulOfNeZero (3 : ℝ) three_ne_zero).subtype fun v => ?_)
  have e : ‖(3 : ℝ) • v - centre‖ = 3 * ‖v - (1 / 3 : ℝ) • centre‖ := by
    rw [show (3 : ℝ) • v - centre = (3 : ℝ) • (v - (1 / 3 : ℝ) • centre) by
      rw [smul_sub, smul_smul]; norm_num, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have e' : ‖(3 : ℝ) • v‖ = 3 * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  simp only [Homeomorph.smulOfNeZero_apply, pants, mem_ofPred_eq, e, e', Set.mem_sdiff,
    mem_closedBall, mem_iUnion, mem_ball, dist_eq_norm, sub_zero, not_exists, not_lt,
    Fin.forall_fin_two, a, r, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The angle of the turning of parameter `t`: `2π t` up to radius `1 / 2`, none beyond `5 / 8`. -/
def turnAngle (t : ℝ) (v : Plane) : ℝ :=
  2 * π * t * Real.smoothTransition (((5 / 8) ^ 2 - ‖v‖ ^ 2) / ((5 / 8) ^ 2 - (1 / 2) ^ 2))

/-- The turning of the plane. -/
def turn (t : ℝ) (v : Plane) : Plane := rotVec (turnAngle t v) v

/-- Up to radius one half the turning is the rotation by `2π t`. -/
theorem turn_of_norm_le (t : ℝ) {v : Plane} (hv : ‖v‖ ≤ 1 / 2) :
    turn t v = rotVec (2 * π * t) v := by
  have h : 1 ≤ ((5 / 8) ^ 2 - ‖v‖ ^ 2) / ((5 / 8 : ℝ) ^ 2 - (1 / 2) ^ 2) := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [norm_nonneg v]
  rw [turn, turnAngle, Real.smoothTransition.one_of_one_le h, mul_one]

/-- Beyond radius `5 / 8` nothing moves. -/
theorem turn_of_le_norm (t : ℝ) {v : Plane} (hv : 5 / 8 ≤ ‖v‖) : turn t v = v := by
  have h : ((5 / 8) ^ 2 - ‖v‖ ^ 2) / ((5 / 8 : ℝ) ^ 2 - (1 / 2) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)
  rw [turn, turnAngle, Real.smoothTransition.zero_of_nonpos h, mul_zero, rotVec_zero]

/-- Turnings add their parameters. -/
theorem turn_turn (s t : ℝ) (v : Plane) : turn s (turn t v) = turn (s + t) v := by
  simp only [turn, turnAngle, norm_rotVec, rotVec_rotVec]
  congr 1
  ring

/-- The turning of parameter zero is the identity. -/
theorem turn_zero (v : Plane) : turn 0 v = v := by simp [turn, turnAngle, rotVec_zero]

/-- The turnings keep the pair of pants. -/
theorem turn_mem (t : ℝ) {v : Plane} (hv : v ∈ pants) : turn t v ∈ pants := by
  obtain ⟨h0, h1, h2⟩ := hv
  rcases le_or_gt (5 / 8) ‖v‖ with h | h
  · rw [turn_of_le_norm t h]
    exact ⟨h0, h1, h2⟩
  · refine ⟨by rwa [turn, norm_rotVec], ?_, by rwa [turn, norm_rotVec]⟩
    have h3 := norm_sub_norm_le centre (turn t v)
    rw [norm_centre, turn, norm_rotVec, norm_sub_rev] at h3
    rw [turn]
    linarith

/-- The turnings are smooth. -/
theorem contDiff_turn (t : ℝ) : ContDiff ℝ ∞ (turn t) := by
  have hn : ContDiff ℝ ∞ fun v : Plane => turnAngle t v :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [turn, rotVec] <;> fun_prop

/-- The turnings form a continuous family. -/
theorem continuous_turn : Continuous fun p : ℝ × Plane => turn p.1 p.2 := by
  have hn : Continuous fun p : ℝ × Plane => turnAngle p.1 p.2 := by
    unfold turnAngle
    exact (continuous_const.mul continuous_fst).mul
      (Real.smoothTransition.continuous.comp (by fun_prop))
  have hr := continuous_rotVec
  unfold turn
  generalize turnAngle = A at hn ⊢
  generalize rotVec = R at hr ⊢
  exact hr.comp (hn.prodMk continuous_snd)

/-- The turning of the pair of pants. -/
def collarTurn (t : ℝ) : pants ≃ₜ pants where
  toFun v := ⟨turn t v, turn_mem t v.2⟩
  invFun v := ⟨turn (-t) v, turn_mem (-t) v.2⟩
  left_inv v := Subtype.ext (by simp [turn_turn, turn_zero])
  right_inv v := Subtype.ext (by simp [turn_turn, turn_zero])
  continuous_toFun :=
    (continuous_turn.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_turn.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- The turnings of the pair of pants are smooth. -/
theorem contMDiff_collarTurn (t : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (collarTurn t) ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (collarTurn t).symm :=
  ⟨fun x => DomainChart.contMDiffWithinAt_of_comp_val exists_domainChart _ _ _ x
      ((contDiff_turn t).contMDiff.comp (DomainChart.contMDiff_val exists_domainChart) x),
    fun x => DomainChart.contMDiffWithinAt_of_comp_val exists_domainChart _ _ _ x
      ((contDiff_turn (-t)).contMDiff.comp (DomainChart.contMDiff_val exists_domainChart) x)⟩

/-- A boundary point lies on one of the three circles. -/
theorem not_interior_of_mem_boundary {x : pants} (hx : x ∈ (𝓡∂ 2).boundary pants) :
    ¬ (1 / 2 < ‖(x : Plane)‖ ∧ 1 / 4 < ‖(x : Plane) - centre‖ ∧ ‖(x : Plane)‖ < 3) := by
  rintro ⟨h0, h1, h2⟩
  refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 ?_ hx
  obtain ⟨c, hc⟩ := exists_domainChart x
  rw [DomainChart.isInteriorPoint_iff exists_domainChart c x hc]
  have hU : IsOpen (interior pants ∩ c.source) := isOpen_interior.inter c.isOpen_source
  have hz : c.coord x ∈ c.domain := (c.coord_mem x ⟨x.2, hc⟩).1
  have hs : interior pants ∩ c.source ∈ 𝓝 (x : Plane) :=
    hU.mem_nhds ⟨mem_interior_pants h0 h1 h2, hc⟩
  have hmem : ∀ᶠ y in 𝓝 (x : Plane), c.coord y ∈ range (𝓡∂ 2) :=
    eventually_of_mem hs fun y hy => (c.coord_mem y ⟨interior_subset hy.1, hy.2⟩).2
  rw [range_modelWithCornersEuclideanHalfSpace] at hmem ⊢
  rw [interior_halfSpace]
  by_contra hne
  have h00 : c.coord x 0 = 0 := le_antisymm (not_lt.1 hne) hmem.self_of_nhds
  have hcd : HasFDerivAt c.coord (fderiv ℝ c.coord x) x :=
    ((c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hc)).differentiableAt
      (by simp)).hasFDerivAt
  have hpd : HasFDerivWithinAt c.param (fderiv ℝ c.param (c.coord x)) univ (c.coord x) :=
    ((c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hcomp : HasFDerivAt (c.param ∘ c.coord) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id (x : Plane)).congr_of_eventuallyEq
      (eventually_of_mem hs fun y hy => c.param_coord y ⟨interior_subset hy.1, hy.2⟩)
  have hid := hcomp.unique ((hasFDerivWithinAt_univ.1 hpd).comp _ hcd)
  have hsurj : Function.Surjective (fderiv ℝ c.coord x) := by
    refine (LinearMap.injective_iff_surjective (f := (fderiv ℝ c.coord x).toLinearMap)).1 ?_
    intro a b hab
    have := congrArg (fderiv ℝ c.param (c.coord x)) hab
    have ha := DFunLike.congr_fun hid a
    have hb := DFunLike.congr_fun hid b
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at ha hb
    exact ha.trans (this.trans hb.symm)
  have hmin : IsLocalMin (fun y => c.coord y 0) (x : Plane) :=
    hmem.mono fun y hy => by beta_reduce; rw [h00]; exact hy
  have hd : HasFDerivAt (fun y => c.coord y 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ c.coord x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp _ hcd
  obtain ⟨w, hw⟩ := hsurj (EuclideanSpace.single 0 1)
  have := DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero hd) w
  simp [hw] at this

/-- The whole turn fixes the boundary. -/
theorem collarTurn_one_mem_fixing :
    collarTurn 1 ∈ Homeomorph.fixing ((𝓡∂ 2).boundary pants) := by
  intro x hx
  refine Subtype.ext ?_
  change turn 1 x = x
  rcases le_or_gt ‖(x : Plane)‖ (1 / 2) with h | h
  · rw [turn_of_norm_le 1 h]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [rotVec]
  · refine turn_of_le_norm 1 (le_of_not_gt fun h' => not_interior_of_mem_boundary hx
      ⟨h, ?_, by linarith⟩)
    have h3 := norm_sub_norm_le centre (x : Plane)
    rw [norm_centre, norm_sub_rev] at h3
    linarith

/-- The whole turn keeps the orientation. -/
theorem preserves_collarTurn_one : orientation.Preserves orientation (collarTurn 1) := by
  intro x
  let D : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) pants pants ∞ :=
    { toEquiv := (collarTurn 1).toEquiv
      contMDiff_toFun := (contMDiff_collarTurn 1).1
      contMDiff_invFun := (contMDiff_collarTurn 1).2 }
  have hn : ‖(!₂[0, 2] : Plane)‖ = 2 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_two two_ne_zero, norm_sq_plane]
    simp
  have hc' : (!₂[0, 2] : Plane) ∈ pants := by
    refine ⟨by rw [hn]; norm_num, ?_, by rw [hn]; norm_num⟩
    have h3 := norm_sub_norm_le (!₂[0, 2] : Plane) centre
    rw [norm_centre, hn] at h3
    linarith
  have h₁ : orientation.PreservesAt orientation (collarTurn 1) ⟨_, hc'⟩ := by
    refine (orientation.preservesAt_id _).congr_of_eventuallyEq (eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).preimage
        continuous_subtype_val).mem_nhds (show (5 / 8 : ℝ) < ‖(!₂[0, 2] : Plane)‖ by
          rw [hn]; norm_num)) fun p hp => ?_)
    exact Subtype.ext (turn_of_le_norm 1 (le_of_lt hp)).symm
  have := isOfType_pants.connectedSpace
  exact h₁.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => D.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

/-- The twist along the circle about the origin. -/
def twist : Surface.diffeoGroup orientation (∅ : Set pants) :=
  ⟨collarTurn 1, ⟨⟨(contMDiff_collarTurn 1).1, (contMDiff_collarTurn 1).2,
    preserves_collarTurn_one⟩, collarTurn_one_mem_fixing⟩, image_empty _⟩

/-- The twist acts trivially on the homology. -/
theorem twist_mem_torelliGroup :
    (QuotientGroup.mk twist : Surface.Mod orientation (∅ : Set pants)) ∈
      Surface.torelliGroup orientation := by
  change Surface.torelliGroup.diffeoAction orientation twist = 1
  ext : 1
  refine (AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic _ _ ⟨{
    toFun := fun p => collarTurn (1 - (p.1 : ℝ)) p.2
    continuous_toFun := (continuous_turn.comp (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun q => ?_
    map_one_left := fun q => ?_ }⟩).trans (Surface.torelliGroup.homology.map_id _)
  · simp [twist]
    rfl
  · exact Subtype.ext (by simp [collarTurn, turn_zero])

/-- The coordinates of the plane as a complex number. -/
def toComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The coordinates of a point. -/
theorem toComplex_apply (v : Plane) : toComplex v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  rw [toComplex, ← (Complex.orthonormalBasisOneI).sum_repr_symm, Fin.sum_univ_two]
  simp [Complex.real_smul]

/-- A complex number as a point of the plane. -/
theorem toComplex_mk (z : ℂ) : toComplex !₂[z.re, z.im] = z := by
  rw [toComplex_apply]
  simp [Complex.re_add_im]

/-- The inclusion in the plane without `0` and `1`. -/
def toPunctured : C(pants, twicePuncturedPlane) :=
  ⟨fun v => ⟨toComplex v, mem_twicePuncturedPlane.2 ⟨fun h => by
      have := v.2.1
      rw [← toComplex.norm_map, h, norm_zero] at this
      norm_num at this, fun h => by
      have := v.2.2.1
      rw [← toComplex.norm_map, map_sub, h, toComplex_apply centre] at this
      norm_num [centre] at this⟩⟩,
    (toComplex.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The base point. -/
def base : pants :=
  ⟨!₂[1 / 2, 0], by
    have h : ‖(!₂[1 / 2, 0] : Plane)‖ = 1 / 2 := by
      rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero, norm_sq_plane]
      simp
    refine ⟨h.ge, ?_, by rw [h]; norm_num⟩
    have h3 := norm_sub_norm_le centre (!₂[1 / 2, 0] : Plane)
    rw [norm_centre, norm_sub_rev, h] at h3
    linarith⟩

/-- The base point is a boundary point. -/
theorem base_mem : base ∈ (𝓡∂ 2).boundary pants := by
  by_contra hb
  have hi : (𝓡∂ 2).IsInteriorPoint base :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint base).2 hb
  refine absurd ?_ (Surface.not_isPlanarAt_of_mem_closure_compl base.2
    (Surface.isPlanarAt_euclideanSpace _) ?_)
  · exact Surface.isPlanarAt_of_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin hi
  · refine closure_mono (show ball (0 : Plane) (1 / 2) ⊆ pantsᶜ from
      fun v hv h => (not_lt.2 h.1) (mem_ball_zero_iff.1 hv)) ?_
    rw [closure_ball _ (by norm_num), mem_closedBall_zero_iff]
    refine le_of_eq ?_
    rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero, norm_sq_plane]
    simp [base]

/-- The path of the base point under the turnings. -/
def track : Path base base where
  toFun t := collarTurn t base
  continuous_toFun := (continuous_turn.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (turn_zero _)
  target' := collarTurn_one_mem_fixing base base_mem

/-- The circle of radius `1 / 2` about `1` lies in the pair of pants. -/
theorem one_add_half_mul_mem_pants (u : Circle) :
    (!₂[(1 + (1 / 2 : ℂ) * (u : ℂ)).re, (1 + (1 / 2 : ℂ) * (u : ℂ)).im] : Plane) ∈ pants := by
  set z : ℂ := (1 / 2 : ℂ) * (u : ℂ)
  have hn : ‖z‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe]
    norm_num
  have h1 := norm_sub_norm_le (1 : ℂ) (-z)
  have h2 := norm_add_le (1 : ℂ) z
  rw [norm_one, norm_neg, sub_neg_eq_add, hn] at h1
  rw [norm_one, hn] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← toComplex.norm_map, toComplex_mk]; linarith
  · rw [← toComplex.norm_map, map_sub, toComplex_mk, toComplex_apply centre]
    simp [centre, hn]
    norm_num
  · rw [← toComplex.norm_map, toComplex_mk]; linarith

/-- The loop round the other hole. -/
def otherLoop : Path base base where
  toFun t := ⟨!₂[(1 + (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ)).re,
      (1 + (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ)).im], one_add_half_mul_mem_pants _⟩
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _
  source' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [base] <;> norm_num)
  target' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [base] <;> norm_num)

/-- The inclusion sends the base point to `1 / 2`. -/
theorem toPunctured_base : toPunctured base = pantsBase :=
  Subtype.ext (by
    change toComplex base.1 = _
    rw [toComplex_apply]
    simp [base, pantsBase])

/-- The fundamental group maps to the free group on the two loops. -/
theorem exists_monoidHom :
    ∃ ρ : FundamentalGroup pants base →* FreeGroup (Fin 2),
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk track)) = FreeGroup.of 0 ∧
        ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk otherLoop)) = FreeGroup.of 1 := by
  obtain ⟨e, h0, h1⟩ := exists_mulEquiv_freeGroup_pantsLoop
  refine ⟨e.toMonoidHom.comp (FundamentalGroup.mapOfEq toPunctured toPunctured_base), ?_, ?_⟩
  · rw [← h0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FundamentalGroup.mapOfEq_apply]
    refine congrArg e (congrArg (FundamentalGroup.fromPath ∘ Path.Homotopic.Quotient.mk) ?_)
    refine Path.ext (funext fun t => Subtype.ext ?_)
    change toComplex (turn t base.1) = (1 / 2 : ℂ) * (Circle.loop 0 1 t : ℂ)
    rw [turn_of_norm_le _ (by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_plane]; simp [base]),
      toComplex_apply]
    change _ = (1 / 2 : ℂ) * ((Circle.exp (0 + ((1 : ℤ) : ℝ) * t * (2 * π)) : Circle) : ℂ)
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [rotVec, base, Complex.ext_iff]
    constructor <;> ring_nf
  · rw [← h1, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FundamentalGroup.mapOfEq_apply]
    refine congrArg e (congrArg (FundamentalGroup.fromPath ∘ Path.Homotopic.Quotient.mk) ?_)
    refine Path.ext (funext fun t => Subtype.ext ?_)
    show toComplex (otherLoop t).1 = 1 + (1 / 2 : ℂ) * (Circle.loop Real.pi 1 t : ℂ)
    exact toComplex_mk _

/-- The third exterior power of the homology is zero. -/
theorem subsingleton_exteriorPower :
    Subsingleton (⋀[ℤ]^3 (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of pants))) := by
  have := isOfType_pants.pathConnectedSpace
  obtain ⟨eab⟩ := (isOfType_pants : Surface.IsOfType pants 0 (2 + 1) 0).nonempty_addEquiv_abelianization base
  let L : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of pants)) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    ((Hurewicz.hurewiczAddEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)) base).symm.trans
      eab).toIntLinearEquiv
  have h0 : Subsingleton (⋀[ℤ]^3 (Fin 2 → ℤ)) := by
    refine (Module.finrank_eq_zero_iff_of_free ℤ _).1 ?_
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
    rfl
  refine ⟨fun u v => ?_⟩
  have hL : Function.LeftInverse (exteriorPower.map 3 L.symm.toLinearMap)
      (exteriorPower.map 3 L.toLinearMap) := fun u => by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    simp
  exact hL.injective (Subsingleton.elim _ _)

/-- The second diagonal entry vanishes on double commutators and is additive on commutators. -/
theorem reading_d_eq {v w : FreeGroup (Fin 2)}
    (h : v * w⁻¹ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) :
    (tripleReading (R := ℤ) ![1, 0] ![0, 1] 0 v).d =
      (tripleReading (R := ℤ) ![1, 0] ![0, 1] 0 w).d := by
  obtain ⟨ha, -, -, hd, -⟩ :=
    Unitriangular.lowerCentralSeries_two_le (tripleReading_mem (R := ℤ) ![1, 0] ![0, 1] 0 h)
  obtain ⟨u, rfl⟩ : ∃ u, v = u * w := ⟨v * w⁻¹, (inv_mul_cancel_right v w).symm⟩
  rw [mul_inv_cancel_right] at ha hd
  rw [map_mul, Unitriangular.mul_eq]
  simp [ha, hd]

/-- **The pair of pants has no Johnson homomorphism.** -/
theorem not_isJohnsonHomomorphism
    (τ : Surface.torelliGroup orientation →* Multiplicative (⋀[ℤ]^3
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of pants)))) :
    ¬ Surface.IsJohnsonHomomorphism orientation base base_mem τ := by
  rintro ⟨Q, -, h⟩
  have := subsingleton_exteriorPower
  obtain ⟨ρ, ha, hb⟩ := exists_monoidHom
  set B := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk otherLoop)
  obtain ⟨n, y, z, hm, hs⟩ :=
    h ⟨_, twist_mem_torelliGroup⟩ twist rfl (MulOpposite.op B)
  rw [Subsingleton.elim (Multiplicative.toAdd _) 0, Submodule.coe_zero, map_zero] at hs
  have hf : FundamentalGroup.mapOfEq ((twist : pants ≃ₜ pants) : C(pants, pants))
      (twist.2.1.2 base base_mem) B =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk track) * B *
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk track))⁻¹ :=
    Surface.PointPush.mapOfEq_eq_conj_of_isotopy (F := collarTurn)
      ((continuous_turn.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
      (Homeomorph.ext fun q => Subtype.ext (turn_zero q.1))
      (p := track) (fun _ => rfl) _ B
  -- read the opposite group in the free group by inversion
  let Ψ : (FundamentalGroup pants base)ᵐᵒᵖ →* FreeGroup (Fin 2) :=
    ρ.comp (MulEquiv.inv' (FundamentalGroup pants base)).symm.toMonoidHom
  have hΨ : ∀ g, Ψ (MulOpposite.op g) = (ρ g)⁻¹ := fun g => map_inv ρ g
  have hd := reading_d_eq (v := Ψ (MulOpposite.op (FundamentalGroup.mapOfEq
      ((twist : pants ≃ₜ pants) : C(pants, pants)) (twist.2.1.2 base base_mem) B) *
        (MulOpposite.op B)⁻¹))
    (w := Ψ (List.ofFn fun i => ⁅y i, z i⁆).prod) (by
      rw [← map_inv, ← map_mul]
      exact Subgroup.lowerCentralSeries_mono 2 le_top
        ((Subgroup.map_lowerCentralSeries _ Ψ 2).le ⟨_, hm, rfl⟩))
  rw [map_mul Ψ, map_inv Ψ, hΨ, hΨ, hf, map_mul ρ, map_mul ρ, map_inv ρ, ha, hb] at hd
  -- the right-hand side is a linear function of the wedge
  have := isOfType_pants.pathConnectedSpace
  let l : Fin 2 → (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of pants)) →+ ℤ := fun k =>
    (Abelianization.lift ((weightSum (R := ℤ) (Pi.single k 1)).comp ρ)).toAdditiveLeft.comp
      (Hurewicz.hurewiczAddEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
        base).symm.toAddMonoidHom
  let L : Fin 2 → (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of pants)) →ₗ[ℤ] ℤ := fun k =>
    { toFun := l k
      map_add' := map_add (l k)
      map_smul' := fun m x => (congrArg (l k) (int_smul_eq_zsmul _ m x)).trans
        ((map_zsmul (l k) m x).trans (smul_eq_mul _ _)) }
  have hL : ∀ k (q : (FundamentalGroup pants base)ᵐᵒᵖ),
      L k (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) base
        (Additive.ofMul q.unop)) =
        -Multiplicative.toAdd (weightSum (R := ℤ) (Pi.single k 1) (Ψ q)) := fun k q => by
    rw [← Hurewicz.hurewiczAddEquiv_apply]
    simp [L, l, show Ψ q = (ρ q.unop)⁻¹ from hΨ q.unop]
  have h0 := congrArg (fun u => CliffordAlgebra.contractLeft (L 1)
    (CliffordAlgebra.contractLeft (L 0) u)) hs
  simp only [map_sum, map_zero, CliffordAlgebra.contractLeft_ι_mul, map_sub,
    CliffordAlgebra.contractLeft_ι, Algebra.smul_def, CliffordAlgebra.contractLeft_algebraMap_mul,
    CliffordAlgebra.contractLeft_mul_algebraMap] at h0
  rw [map_list_prod, List.map_ofFn] at hd
  simp only [Function.comp_def, map_commutatorElement] at hd
  rw [(tripleReading_de_prod (R := ℤ) ![1, 0] ![0, 1] 0 (fun i => Ψ (y i)) (fun i => Ψ (z i))).1]
    at hd
  have e0 : (![1, 0] : Fin 2 → ℤ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
  have e1 : (![0, 1] : Fin 2 → ℤ) = Pi.single 1 1 := by ext i; fin_cases i <;> rfl
  simp only [hL, ← map_mul, ← map_sub, ← map_sum,
    map_eq_zero_iff _ (ExteriorAlgebra.algebraMap_leftInverse _).injective] at h0
  simp [tripleReading, Unitriangular.mul_eq, Unitriangular.inv_eq, e0, e1, Pi.single_apply] at hd
  rw [← Finset.sum_sub_distrib] at hd
  refine absurd (hd.trans ((Finset.sum_congr rfl fun i _ => ?_).trans h0)) (by norm_num)
  ring

end FiniteTypeFoundations.PantsTwist

end

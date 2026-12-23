/-
The twist about a circle of the standard pair of pants which is parallel to the outer circle.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.RoundBand
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PantsModel
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Primitive

/-!
# A twist on the standard pair of pants

The band of radii between `9/5` and `19/10` of the standard pair of pants, angle first and radius
falling, has the orientation of the plane.  So the twist which turns the inside of the band
clockwise is a left-handed Dehn twist about the circle of radius `37/20`, which is parallel to the
outer circle.

* `Surface.TwistMoveWitness.exists_twist_turn`: this twist, with its formula.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Surface.TwistMoveWitness

open PantsModel Planar

/-- The band: the circle at height `s` has radius `19/10 - s/10`. -/
def band (p : Circle × Icc (0 : ℝ) 1) : Pants :=
  lift ((19 / 10 - (p.2 : ℝ) / 10) • (p.1 : ℂ))

/-- The circle of radius `37/20`. -/
def core : Set Pants := band '' {p | (p.2 : ℝ) = 1 / 2}

theorem norm_band (p : Circle × Icc (0 : ℝ) 1) :
    ‖(19 / 10 - (p.2 : ℝ) / 10) • (p.1 : ℂ)‖ = 19 / 10 - (p.2 : ℝ) / 10 := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
  linarith [p.2.2.2]

/-- Points of norm between `9/5` and `2` lie in the pair of pants. -/
theorem mem_carrier {z : ℂ} (h1 : 9 / 5 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : z ∈ pants.carrier := by
  rw [carrier_eq, holedDisc]
  refine ⟨mem_closedBall_zero_iff.2 h2, ?_⟩
  simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, mem_ball,
    exists_prop, not_exists, not_and, not_lt]
  rintro a (rfl | rfl) <;> rw [dist_eq_norm]
  · have h := norm_sub_norm_le z (-1 : ℂ)
    rw [norm_neg, norm_one] at h
    linarith
  · have h := norm_sub_norm_le z (1 : ℂ)
    rw [norm_one] at h
    linarith

theorem val_band (p : Circle × Icc (0 : ℝ) 1) :
    (band p : ℂ) = (19 / 10 - (p.2 : ℝ) / 10) • (p.1 : ℂ) :=
  val_lift (mem_carrier (by rw [norm_band]; linarith [p.2.2.2])
    (by rw [norm_band]; linarith [p.2.2.1]))

theorem norm_val_band (p : Circle × Icc (0 : ℝ) 1) :
    ‖(band p : ℂ)‖ = 19 / 10 - (p.2 : ℝ) / 10 := by rw [val_band, norm_band]

theorem injective_band : Injective band := by
  intro p q h
  have h1 : (p.2 : ℝ) = q.2 := by
    have h' := congrArg (fun x : Pants => ‖(x : ℂ)‖) h
    simp only [norm_val_band] at h'
    linarith
  have h2 := congrArg (fun x : Pants => (x : ℂ)) h
  simp only [val_band, h1] at h2
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ
    (by linarith [q.2.2.2] : (19 / 10 - (q.2 : ℝ) / 10) ≠ 0) h2)) (Subtype.ext h1)

theorem contMDiff_val_band :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ band) := by
  have hr : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => 19 / 10 - (p.2 : ℝ) / 10 :=
    ((contDiff_const.sub (contDiff_id.div_const 10)).contMDiff.comp
      contMDiff_subtypeVal_Icc).comp contMDiff_snd
  exact (hr.smul (Manifold.contMDiff_circle_coe.comp contMDiff_fst)).congr val_band

theorem contMDiff_band : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ band := fun p =>
  Manifold.contMDiffAt_of_comp_val_halfPlaneChartedSpace pants.charts _ band p
    (contMDiff_val_band p)

theorem isEmbedding_band : Topology.IsEmbedding band :=
  (contMDiff_band.continuous.isClosedEmbedding injective_band).isEmbedding

/-- The differential of the band is invertible: the angle and the radius undo it. -/
theorem bijective_mfderiv_band (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) band p) := by
  let L : ℂ → ℂ × ℝ := fun q => (‖q‖⁻¹ • q, 19 - 10 * ‖q‖)
  have hne : (band p : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [norm_val_band]; linarith [p.2.2.2])
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ L (band p : ℂ) := by
    have hn : ContDiffAt ℝ ∞ (fun q : ℂ => ‖q‖) (band p : ℂ) := contDiffAt_norm ℝ hne
    exact ((hn.inv (norm_ne_zero_iff.2 hne)).smul contDiffAt_id).contMDiffAt.prodMk
      (contDiffAt_const.sub (contDiffAt_const.mul hn)).contMDiffAt
  have hcomp : L ∘ (Subtype.val ∘ band) =
      Prod.map (fun z : Circle => (z : ℂ)) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
    funext q
    have hq : (19 / 10 - (q.2 : ℝ) / 10) ≠ 0 := by linarith [q.2.2.2]
    refine Prod.ext ?_ ?_
    · simp only [L, comp_apply, norm_val_band, Prod.map]
      rw [val_band, inv_smul_smul₀ hq]
    · simp only [L, comp_apply, norm_val_band, Prod.map]
      ring
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.1 :=
    (Manifold.contMDiff_circle_coe (n := ∞)).mdifferentiableAt (by simp)
  have hci : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.1) :=
    haveI := finrank_real_complex_fact'
    injective_mvfderiv_subtypeVal_sphere (E := ℂ) p.1
  have hi : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
  have hii : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2) := by
    have hP : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
      contMDiffOn_projIcc
    have hPd := ((hP p.2 p.2.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hPi := HasMFDerivWithinAt.comp (x := p.2) hPd
      (hasMFDerivWithinAt_univ.2 hi.hasMFDerivAt) (fun t _ => t.2)
    have hid := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 hPi)
      ((hasMFDerivAt_id p.2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => projIcc_val zero_le_one t))
    intro v w hvw
    exact (congrArg (fun f => f v) hid).symm.trans
      ((congrArg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1)
        (p.2 : ℝ)) hvw).trans (congrArg (fun f => f w) hid))
  have h1 := mfderiv_comp p ((hL.mdifferentiableAt (by simp)).comp (band p)
      (pants.contMDiff_val.mdifferentiableAt (by simp)))
    (contMDiff_band.mdifferentiableAt (by simp))
  have hcomp' : (L ∘ Subtype.val) ∘ band =
      Prod.map (fun z : Circle => (z : ℂ)) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := hcomp
  rw [hcomp', mfderiv_prodMap hc hi] at h1
  have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) band p) := by
    intro v w hvw
    have h4 := (congrArg (fun f => f v) h1).trans
      ((congrArg (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (L ∘ (Subtype.val : Pants → ℂ))
        (band p)) hvw).trans
        (congrArg (fun f => f w) h1).symm)
    exact Prod.ext (hci (congrArg Prod.fst h4)) (hii (congrArg Prod.snd h4))
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) band p
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : _ →ₗ[ℝ] _)) hdim).1 hinj⟩

/-- The band has the orientation of the pair of pants. -/
theorem preserves_band : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
    eSurface.orientation band := by
  intro p
  refine (Manifold.Orientation.preservesAt_or_neg (circleOrientation.prod
    (Manifold.Orientation.icc 0 1)) eSurface.orientation
    (bijective_mfderiv_band p)).resolve_right fun h => ?_
  have hv : (-eSurface.orientation).PreservesAt (-CircleDomain.planeOrientation)
      (Subtype.val : Pants → ℂ) (band p) :=
    (Manifold.Orientation.preserves_comap CircleDomain.planeOrientation
      (Subtype.val : Pants → ℂ) (pants.contMDiff_val.of_le (by simp)) pants.bijective_mfderiv_val
      (band p)).neg
  have hneg := hv.comp h (pants.contMDiff_val.mdifferentiableAt (by simp))
    (contMDiff_band.mdifferentiableAt (by simp))
  have hpos : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      CircleDomain.planeOrientation (Subtype.val ∘ band : Circle × Icc (0 : ℝ) 1 → ℂ) p := by
    have e : (Subtype.val ∘ band : Circle × Icc (0 : ℝ) 1 → ℂ) =
        BordismPresentation.Twist.band 0 (9 / 5) (19 / 10) := funext fun q => by
      rw [comp_apply, val_band, BordismPresentation.Twist.band, zero_add]
      congr 1
      ring
    rw [e]
    exact BordismPresentation.Twist.preserves_band 0 (by norm_num : (0 : ℝ) < 9 / 5)
      (by norm_num : (9 / 5 : ℝ) < 19 / 10) p
  exact hpos.not_neg hneg

/-- The left-handed twist about the core rotates the inside clockwise. -/
theorem exists_twist_turn : ∃ g : homeoGroup eSurface.orientation (∅ : Set Pants),
    IsLeftDehnTwist eSurface.orientation core (HomeoMod.mk g) ∧
      ∀ x : Pants, (((g : Pants ≃ₜ Pants) x : Pants) : ℂ) = Circle.exp (-(2 * Real.pi *
        AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖))) * (x : ℂ) := by
  let o := eSurface.orientation
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist o injective_band contMDiff_band
    bijective_mfderiv_band (disjoint_empty (range band))
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := o) (∅ : Set Pants))
  have hd : IsDehnTwist o ∅ core (QuotientGroup.mk f) :=
    ⟨band, f, isEmbedding_band, contMDiff_band, preserves_band, disjoint_empty _, rfl, hfe, hfo,
      rfl⟩
  have hp : IsPositiveDehnTwist o ∅ core (QuotientGroup.mk f⁻¹) := by
    change IsDehnTwist o ∅ core (QuotientGroup.mk f⁻¹)⁻¹
    rwa [QuotientGroup.mk_inv, inv_inv]
  refine ⟨(i f)⁻¹, ⟨1, (i f)⁻¹, f⁻¹, core, rfl, hp, image_id core, by
    rw [one_mul, inv_one, mul_one]⟩, fun x => ?_⟩
  have hform : ∀ y : Pants, (((f : Pants ≃ₜ Pants) y : Pants) : ℂ) =
      Circle.exp (2 * Real.pi * AnnulusTwist.profile (19 - 10 * ‖(y : ℂ)‖)) * (y : ℂ) := by
    intro y
    by_cases hy : y ∈ range band
    · obtain ⟨⟨z, s⟩, rfl⟩ := hy
      rw [hfe, AnnulusTwist.twist_apply, val_band, val_band, norm_band, Circle.coe_mul,
        show 19 - 10 * (19 / 10 - (s : ℝ) / 10) = (s : ℝ) by ring]
      simp only [Complex.real_smul, mul_one]
      ring
    · rw [hfo y hy]
      have hout : ‖(y : ℂ)‖ < 9 / 5 ∨ 19 / 10 < ‖(y : ℂ)‖ := by
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        refine hy ⟨(⟨‖(y : ℂ)‖⁻¹ • (y : ℂ), ?_⟩,
          ⟨19 - 10 * ‖(y : ℂ)‖, by linarith [hn.2], by linarith [hn.1]⟩), Subtype.ext ?_⟩
        · refine mem_sphere_zero_iff_norm.2 ?_
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [hn.1])]
        · rw [val_band, smul_smul, show (19 / 10 - (19 - 10 * ‖(y : ℂ)‖) / 10) * ‖(y : ℂ)‖⁻¹ = 1 by
            rw [show (19 / 10 - (19 - 10 * ‖(y : ℂ)‖) / 10) = ‖(y : ℂ)‖ by ring,
              mul_inv_cancel₀ (by linarith [hn.1])], one_smul]
      rcases hout with h | h
      · simp [AnnulusTwist.profile_of_ge (t := 19 - 10 * ‖(y : ℂ)‖) (by linarith)]
      · simp [AnnulusTwist.profile_of_le (t := 19 - 10 * ‖(y : ℂ)‖) (by linarith)]
  change (((f : Pants ≃ₜ Pants).symm x : Pants) : ℂ) = _
  have h := hform ((f : Pants ≃ₜ Pants).symm x)
  rw [Homeomorph.apply_symm_apply] at h
  have hn := congrArg norm h
  rw [norm_mul, Circle.norm_coe, one_mul] at hn
  rw [hn, h, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, hn.symm]
  simp [hn]

/-- The core and the outer circle cobound an annulus. -/
theorem coboundAnnulus_core : CoboundAnnulus core (lift '' sphere 0 2) := by
  let e : Circle × unitInterval → Pants :=
    fun q => lift ((37 / 20 + 3 * (q.2 : ℝ) / 20) • (q.1 : ℂ))
  have hn : ∀ q : Circle × unitInterval,
      ‖(37 / 20 + 3 * (q.2 : ℝ) / 20) • (q.1 : ℂ)‖ = 37 / 20 + 3 * (q.2 : ℝ) / 20 := fun q => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
    linarith [q.2.2.1]
  have hm : ∀ q : Circle × unitInterval,
      (37 / 20 + 3 * (q.2 : ℝ) / 20) • (q.1 : ℂ) ∈ pants.carrier := fun q =>
    mem_carrier (by rw [hn]; linarith [q.2.2.1]) (by rw [hn]; linarith [q.2.2.2])
  have hc : Continuous e := continuousOn_lift.comp_continuous (by fun_prop) hm
  have hinj : Injective e := by
    intro q r h
    have h' := congrArg (fun x : Pants => (x : ℂ)) h
    simp only [e, val_lift (hm _)] at h'
    have h1 := congrArg norm h'
    rw [hn, hn] at h1
    have h2 : (q.2 : ℝ) = r.2 := by linarith
    rw [h2] at h'
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ
      (by linarith [r.2.2.1] : (37 / 20 + 3 * (r.2 : ℝ) / 20) ≠ 0) h')) (Subtype.ext h2)
  refine ⟨e, (hc.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl : t = 0, rfl⟩
      refine ⟨(z, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
      simp only [band, e, Set.Icc.coe_zero]
      norm_num
    · rintro ⟨⟨z, s⟩, hs : (s : ℝ) = 1 / 2, rfl⟩
      refine ⟨(z, 0), rfl, ?_⟩
      simp only [band, e, hs, Set.Icc.coe_zero]
      norm_num
  · ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl : t = 1, rfl⟩
      refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [hn]
      norm_num
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨(⟨(1 / 2 : ℝ) • z, mem_sphere_zero_iff_norm.2 (by rw [norm_smul, hz]; norm_num)⟩, 1),
        rfl, ?_⟩
      simp only [e, Set.Icc.coe_one, smul_smul]
      norm_num

end Surface.TwistMoveWitness

/-
The shape of the collar of the outgoing end near a rim.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Changes
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# The shape of the collar near a rim

In seam coordinates the collar of the top near a rim is straight next to the rim and agrees with
the vertical one of the cylinder on a ring round it.

## Main definitions

* `DefectTQFT.FRS.CapModel.collarShape η`: the collar in seam coordinates.

## Main results

* `DefectTQFT.FRS.CapModel.isLocalDiffeomorphAt_collarShape`: it is a local diffeomorphism along
  the boundary.
* `DefectTQFT.FRS.CapModel.collarShape_eq`: on the ring it is vertical.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology Manifold

noncomputable section

namespace DefectTQFT.FRS.CapModel

open HalfAngle BordismB

/-- The weight of the vertical collar: `1` where `η / 2 ≤ |y| ≤ 3 η / 4`, `0` near `0`. -/
def ringWeight {η : ℝ} (hη : 0 < η) (y : ℝ) : ℝ :=
  let f : ContDiffBump (5 * η / 8) := ⟨η / 8, 3 * η / 8, by positivity, by linarith⟩
  f y + f (-y)

variable {η : ℝ} (hη : 0 < η)

theorem contDiff_ringWeight : ContDiff ℝ ∞ (ringWeight hη) :=
  (ContDiffBump.contDiff _).add ((ContDiffBump.contDiff _).comp contDiff_neg)

theorem ringWeight_eq_zero {y : ℝ} (hy : |y| < η / 4) : ringWeight hη y = 0 := by
  simp only [ringWeight]
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  rw [ContDiffBump.zero_of_le_dist, ContDiffBump.zero_of_le_dist, add_zero] <;>
    simp only [Real.dist_eq] <;> rw [abs_of_nonpos (by linarith)] <;> linarith

theorem ringWeight_eq_one {y : ℝ} (h1 : η / 2 ≤ |y|) (h2 : |y| ≤ 3 * η / 4) :
    ringWeight hη y = 1 := by
  simp only [ringWeight]
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h1 h2
    rw [ContDiffBump.one_of_mem_closedBall, ContDiffBump.zero_of_le_dist, add_zero]
    · simp only [Real.dist_eq]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> simp only <;> linarith
  · rw [abs_of_neg hy] at h1 h2
    rw [ContDiffBump.zero_of_le_dist, ContDiffBump.one_of_mem_closedBall, zero_add]
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> simp only <;> linarith
    · simp only [Real.dist_eq]
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- The slope of the collar at the point `(u, y)`. -/
def collarSlope (w : ℝ × ℝ) : ℝ :=
  (1 - ringWeight hη w.2) / 2 +
    ringWeight hη w.2 * √(radius w / (2 * (radius w + |w.2|)))

/-- The second coordinate of the collar at the point `(u, y)`. -/
def collarOffset (w : ℝ × ℝ) : ℝ :=
  w.2 + ringWeight hη w.2 * (w.2 / |w.2| * √(radius w * (radius w + |w.2|) / 2) - w.2)

theorem collarSlope_zero (y : ℝ) : collarSlope hη (0, y) = 1 / 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [collarSlope, ringWeight_eq_zero hη (y := 0) (by simpa using div_pos hη four_pos)]
  · have hr : radius (0, y) = |y| := by simp [radius, Real.sqrt_sq_eq_abs]
    simp only [collarSlope, hr]
    rw [show |y| / (2 * (|y| + |y|)) = (1 / 2) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by norm_num)]
    ring

theorem collarOffset_zero (y : ℝ) : collarOffset hη (0, y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [collarOffset]
  · have hr : radius (0, y) = |y| := by simp [radius, Real.sqrt_sq_eq_abs]
    simp only [collarOffset, hr]
    rw [show |y| * (|y| + |y|) / 2 = |y| ^ 2 by ring, Real.sqrt_sq (abs_nonneg y),
      div_mul_cancel₀ _ (abs_ne_zero.2 hy)]
    ring

theorem contDiffAt_collarSlope_and_offset {w : ℝ × ℝ} :
    ContDiffAt ℝ ∞ (collarSlope hη) w ∧ ContDiffAt ℝ ∞ (collarOffset hη) w := by
  have hν : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ringWeight hη z.2) w :=
    (contDiff_ringWeight hη).contDiffAt.comp w contDiffAt_snd
  rcases lt_or_ge |w.2| (η / 4) with h | h
  · have he : ∀ᶠ z : ℝ × ℝ in 𝓝 w, ringWeight hη z.2 = 0 :=
      (continuous_snd.abs.continuousAt.eventually (isOpen_Iio.eventually_mem
        (show |w.2| ∈ Iio (η / 4) from h))).mono fun z hz => ringWeight_eq_zero hη hz
    refine ⟨(contDiffAt_const (c := (1 / 2 : ℝ))).congr_of_eventuallyEq ?_,
      contDiffAt_snd.congr_of_eventuallyEq ?_⟩
    · filter_upwards [he] with z hz
      simp [collarSlope, hz]
    · filter_upwards [he] with z hz
      simp [collarOffset, hz]
  · have hy : w.2 ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at h
      linarith
    have hw : w ≠ 0 := fun h0 => hy (by simp [h0])
    have hr : 0 < radius w :=
      lt_of_le_of_ne (radius_nonneg _) (Ne.symm (radius_eq_zero_iff.not.2 hw))
    have ha : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => |z.2|) w :=
      (contDiffAt_norm ℝ hy).comp w contDiffAt_snd
    have hR := contDiffAt_radius hw
    have hp : 0 < radius w + |w.2| := add_pos_of_pos_of_nonneg hr (abs_nonneg _)
    refine ⟨((contDiffAt_const.sub hν).div_const 2).add (hν.mul ((hR.div
      (contDiffAt_const.mul (hR.add ha)) (mul_pos two_pos hp).ne').sqrt
        (div_pos hr (mul_pos two_pos hp)).ne')), ?_⟩
    exact contDiffAt_snd.add (hν.mul (((contDiffAt_snd.div ha (abs_ne_zero.2 hy)).mul
      (((hR.mul (hR.add ha)).div_const 2).sqrt (div_pos (mul_pos hr hp) two_pos).ne')).sub
        contDiffAt_snd))

/-- On the ring the collar is the half-angle reading of the vertical one. -/
theorem collar_pair_eq {u y : ℝ} (hu : 0 ≤ u) {b : Bool} (hb : 0 ≤ side b * y)
    (h1 : η / 2 ≤ |y|) (h2 : |y| ≤ 3 * η / 4) :
    (u * collarSlope hη (u, y), collarOffset hη (u, y)) = halveAngle b (-|y|, u) := by
  have hr0 : 0 < |y| := by linarith
  have hν := ringWeight_eq_one hη h1 h2
  have hR : radius (-|y|, u) = radius (u, y) := by simp [radius, add_comm]
  have hr : |y| ≤ radius (u, y) := abs_snd_le_radius (u, y)
  have hsq := sq_radius (u, y)
  have hsa := sq_abs y
  have hsgn : y / |y| = side b := by
    have hy : y = side b * |y| := by
      rw [← abs_side_mul b y, abs_of_nonneg hb, side_mul_side_mul]
    nth_rewrite 1 [hy]
    rw [mul_div_assoc, div_self hr0.ne', mul_one]
  simp only [collarSlope, collarOffset, hν, sub_self, zero_div, zero_add, one_mul, halveAngle,
    hR, hsgn]
  refine Prod.ext ?_ (by simp [quadrantSign, side])
  show u * √(radius (u, y) / (2 * (radius (u, y) + |y|))) =
    √(radius (u, y) * (radius (u, y) + -|y|) / 2)
  rw [← Real.sqrt_sq hu, ← Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
  congr 1
  have hne : radius (u, y) + |y| ≠ 0 := by linarith
  field_simp
  simp only at hsq
  linear_combination radius (u, y) * (hsa - hsq)

/-- The collar in seam coordinates, extended to the whole line. -/
def collarExtended (x : ℝ × Plane) : ℝ × Plane :=
  (collarProfile x.1 * collarSlope hη (collarProfile x.1, ‖x.2‖ - 1),
    (1 + collarOffset hη (collarProfile x.1, ‖x.2‖ - 1)) • ‖x.2‖⁻¹ • x.2)

/-- The collar in seam coordinates. -/
def collarShape (x : Model) : Model :=
  (halfLineMk (collarExtended hη (halfLineCoord x.1, x.2)).1,
    (collarExtended hη (halfLineCoord x.1, x.2)).2)

theorem collarShape_zero {v : Plane} (hv : v ≠ 0) :
    collarShape hη (halfLineMk 0, v) = (halfLineMk 0, v) := by
  simp only [collarShape, collarExtended, halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero,
    zero_mul, collarOffset_zero, add_sub_cancel, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- On the ring the collar is the seam coordinate of the vertical one. -/
theorem collarShape_eq {x : Model} {b : Bool} (hb : 0 ≤ side b * (‖x.2‖ - 1))
    (h1 : η / 2 ≤ |‖x.2‖ - 1|) (h2 : |‖x.2‖ - 1| ≤ 3 * η / 4) :
    collarShape hη x = seamCoord (halveAngle b (-|‖x.2‖ - 1|, collarProfile (halfLineCoord x.1)))
      (‖x.2‖⁻¹ • x.2) := by
  rw [← collar_pair_eq hη (collarProfile_nonneg (halfLineCoord_nonneg _)) hb h1 h2]
  rfl

theorem contDiffAt_collarExtended {x : ℝ × Plane} (hu : -(1 / 2) < x.1) (hv : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (collarExtended hη) x := by
  have hn : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => ‖z.2‖) x :=
    (contDiffAt_norm ℝ hv).comp x contDiffAt_snd
  have hp : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => collarProfile z.1) x :=
    (contDiffOn_collarProfile.contDiffAt (isOpen_Ioi.mem_nhds hu)).comp x contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => (collarProfile z.1, ‖z.2‖ - 1)) x :=
    hp.prodMk (hn.sub contDiffAt_const)
  exact (hp.mul ((contDiffAt_collarSlope_and_offset hη).1.comp x hw)).prodMk
    ((contDiffAt_const.add ((contDiffAt_collarSlope_and_offset hη).2.comp x hw)).smul
      ((hn.inv (norm_ne_zero_iff.2 hv)).smul contDiffAt_snd))

theorem bijective_fderiv_collarExtended {v : Plane} (hv : v ≠ 0) :
    Bijective (fderiv ℝ (collarExtended hη) (0, v)) := by
  have hc := contDiffAt_collarExtended hη (x := (0, v)) (by norm_num) hv
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (collarExtended hη) (0, v)
  obtain ⟨d, hd0, hφ⟩ := exists_hasDerivAt_collarProfile (le_refl (0 : ℝ))
  have hφ' : HasFDerivAt (fun z : ℝ × Plane => collarProfile z.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ d).comp (ContinuousLinearMap.fst ℝ ℝ Plane)) (0, v) :=
    HasFDerivAt.comp (g := collarProfile) (f := Prod.fst) ((0 : ℝ), v) hφ.hasFDerivAt hasFDerivAt_fst
  have hg : DifferentiableAt ℝ
      (fun z : ℝ × Plane => collarSlope hη (collarProfile z.1, ‖z.2‖ - 1)) (0, v) := by
    refine ((contDiffAt_collarSlope_and_offset hη).1.differentiableAt (by simp)).comp (0, v) ?_
    exact hφ'.differentiableAt.prodMk
      (((differentiableAt_snd).norm ℝ hv).sub (differentiableAt_const _))
  have hfst := hφ'.mul hg.hasFDerivAt
  have e1 : ∀ p : ℝ × Plane, (D p).1 = d * p.1 / 2 := fun p => by
    have h1 : HasFDerivAt (fun z => (collarExtended hη z).1)
        ((ContinuousLinearMap.fst ℝ ℝ Plane).comp D) (0, v) := hasFDerivAt_fst.comp (0, v) hd
    have h := h1.unique hfst
    have h' := DFunLike.congr_fun h p
    simp only [collarProfile_zero, zero_smul, zero_add, collarSlope_zero,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h'
    linarith
  have e2 : ∀ w : Plane, (D (0, w)).2 = w := fun w => by
    have h2 : HasFDerivAt (fun z : Plane => (collarExtended hη (0, z)).2)
        (((ContinuousLinearMap.snd ℝ ℝ Plane).comp D).comp
          (ContinuousLinearMap.inr ℝ ℝ Plane)) v :=
      (hasFDerivAt_snd.comp (0, v) hd).comp v (hasFDerivAt_prodMk_right 0 v)
    have h3 : HasFDerivAt (fun z : Plane => (collarExtended hη (0, z)).2)
        (ContinuousLinearMap.id ℝ Plane) v := by
      refine (hasFDerivAt_id v).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hv] with z hz
      simp [collarExtended, collarProfile_zero, collarOffset_zero, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hz)]
    simpa using DFunLike.congr_fun (h2.unique h3) w
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun p hp => ?_
    obtain ⟨s, w⟩ := p
    have hs : s = 0 := by
      have := e1 (s, w)
      rw [hp] at this
      simp at this
      exact (mul_eq_zero.1 (show d * s = 0 by linarith)).resolve_left hd0.ne'
    subst hs
    have := e2 w
    rw [hp] at this
    simp at this
    simp [this]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩

/-- The collar is a local diffeomorphism along the boundary. -/
theorem isLocalDiffeomorphAt_collarShape {v : Plane} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (collarShape hη)
      (halfLineMk 0, v) := by
  have hc := contDiffAt_collarExtended hη (x := (0, v)) (by norm_num) hv
  have hO : IsOpen {x : ℝ × Plane | -(1 / 2) < x.1 ∧ x.2 ≠ 0} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hev : ∀ᶠ x in 𝓝 ((0, v) : ℝ × Plane),
      ContMDiffAt 𝓘(ℝ, ℝ × Plane) 𝓘(ℝ, ℝ × Plane) ∞ (collarExtended hη) x :=
    (hO.eventually_mem ⟨by norm_num, hv⟩).mono fun x hx =>
      (contDiffAt_collarExtended hη hx.1 hx.2).contMDiffAt
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hev
    (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_collarExtended hη hv)
  have hk : ∀ᶠ x in 𝓝 ((0, v) : ℝ × Plane),
      0 < collarSlope hη (collarProfile x.1, ‖x.2‖ - 1) := by
    have hct : ContinuousAt (fun x : ℝ × Plane =>
        collarSlope hη (collarProfile x.1, ‖x.2‖ - 1)) (0, v) :=
      (contDiffAt_collarSlope_and_offset hη).1.continuousAt.comp'
        (((contDiffOn_collarProfile.contDiffAt (isOpen_Ioi.mem_nhds
          (show (((0 : ℝ), v) : ℝ × Plane).1 ∈ Ioi (-(1 / 2)) by norm_num))).continuousAt.comp'
            continuous_fst.continuousAt).prodMk
          ((continuous_snd.norm.sub continuous_const).continuousAt))
    refine hct.eventually (isOpen_Ioi.eventually_mem ?_)
    simp [collarProfile_zero, collarSlope_zero]
  obtain ⟨U₀, hU₀, hU₀o, hU₀v⟩ := eventually_nhds_iff.1
    ((hk.and (hO.eventually_mem ⟨by norm_num, hv⟩)).and (Φ.open_source.eventually_mem hΦ))
  have hsub : U₀ ⊆ Φ.source := fun x hx => (hU₀ x hx).2
  set ι : Model → ℝ × Plane := fun x => (halfLineCoord x.1, x.2)
  have hι : Continuous ι :=
    (continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd
  have hιs : ∀ x, ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × Plane) ∞ ι x := fun x =>
    (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt.prodMk_space contMDiffAt_snd
  have hV₀ : IsOpen (Φ '' U₀) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU₀o hsub
  refine isLocalDiffeomorphAt_of_inverseOn
    (g := fun y => (halfLineMk (Φ.symm (ι y)).1, (Φ.symm (ι y)).2))
    (hU₀o.preimage hι) (hV₀.preimage hι) (fun x hx => ?_) (fun y hy => ?_) ?_
  · obtain ⟨⟨hk', hu', hv'⟩, hs⟩ := hU₀ _ hx
    have hnn : 0 ≤ (collarExtended hη (ι x)).1 :=
      mul_nonneg (collarProfile_nonneg (halfLineCoord_nonneg _)) hk'.le
    have he : ι (collarShape hη x) = Φ (ι x) := by
      rw [← hΦe hs]
      exact Prod.ext (halfLineCoord_mk_of_nonneg hnn) rfl
    refine ⟨show ι (collarShape hη x) ∈ Φ '' U₀ from he ▸ mem_image_of_mem _ hx, ?_, ?_⟩
    · rw [he, show Φ.symm (Φ (ι x)) = ι x from Φ.toPartialEquiv.left_inv hs]
      exact Prod.ext (halfLineMk_coord _) rfl
    · have hcs := (contDiffAt_collarExtended hη hu' hv').contMDiffAt.comp x (hιs x)
      refine ContMDiffAt.prodMk ?_ (contDiff_snd.contMDiff.contMDiffAt.comp x hcs)
      rw [contMDiffAt_iff_halfLineCoord_comp]
      refine (contDiff_fst.contMDiff.contMDiffAt.comp x hcs).congr_of_eventuallyEq ?_
      filter_upwards [(hU₀o.preimage hι).mem_nhds hx] with z hz
      exact halfLineCoord_mk_of_nonneg
        (mul_nonneg (collarProfile_nonneg (halfLineCoord_nonneg _)) (hU₀ _ hz).1.1.le)
  · have key : ∀ z ∈ ι ⁻¹' (Φ '' U₀), 0 ≤ (Φ.symm (ι z)).1 ∧ Φ.symm (ι z) ∈ U₀ := by
      rintro z ⟨p, hp, hpz⟩
      have he : Φ.symm (ι z) = p := by
        rw [← hpz]
        exact Φ.toPartialEquiv.left_inv (hsub hp)
      obtain ⟨⟨hk', hu', -⟩, hs⟩ := hU₀ p hp
      refine ⟨?_, he.symm ▸ hp⟩
      rw [he]
      by_contra hn
      have hneg : collarProfile p.1 < 0 := div_neg_of_neg_of_pos (not_le.1 hn) (by linarith)
      have h : 0 ≤ (Φ p).1 := by rw [hpz]; exact halfLineCoord_nonneg _
      rw [← hΦe hs] at h
      exact absurd h (not_le.2 (mul_neg_of_neg_of_pos hneg hk'))
    obtain ⟨hnn, hmem⟩ := key y hy
    have hι' : ι (halfLineMk (Φ.symm (ι y)).1, (Φ.symm (ι y)).2) = Φ.symm (ι y) :=
      Prod.ext (halfLineCoord_mk_of_nonneg hnn) rfl
    have ht : ι y ∈ Φ.target := by
      obtain ⟨p, hp, hpy⟩ := hy
      exact hpy ▸ Φ.map_source (hsub hp)
    refine ⟨show ι _ ∈ U₀ by rw [hι']; exact hmem, ?_, ?_⟩
    · have h1 : collarExtended hη (Φ.symm (ι y)) = ι y := by
        rw [hΦe (hsub hmem)]
        exact Φ.toPartialEquiv.right_inv ht
      show (halfLineMk (collarExtended hη (ι (_, _))).1, (collarExtended hη (ι (_, _))).2) = y
      rw [hι', h1]
      exact Prod.ext (halfLineMk_coord _) rfl
    · have hcs : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × Plane) ∞
          (fun z => Φ.symm (ι z)) y :=
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)).comp y (hιs y)
      refine ContMDiffAt.prodMk ?_ (contDiff_snd.contMDiff.contMDiffAt.comp y hcs)
      rw [contMDiffAt_iff_halfLineCoord_comp]
      refine (contDiff_fst.contMDiff.contMDiffAt.comp y hcs).congr_of_eventuallyEq ?_
      filter_upwards [(hV₀.preimage hι).mem_nhds hy] with z hz
      exact halfLineCoord_mk_of_nonneg (key z hz).1
  · show ι (halfLineMk 0, v) ∈ U₀
    rw [show ι (halfLineMk 0, v) = (0, v) from Prod.ext (halfLineCoord_mk_of_nonneg le_rfl) rfl]
    exact hU₀v

end DefectTQFT.FRS.CapModel

end

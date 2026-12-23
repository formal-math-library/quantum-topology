/-
A twist of the 3-sphere that is once but not twice continuously differentiable.
-/
import Canon.Lemmas.BranchedCover.SphereFlattening
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A twist of the 3-sphere of class `C¹`

Let `φ s = max 0 (1/2 - s) ^ 2`.  The map `(z, w) ↦ (z, w exp (i φ |z|²))` of the 3-sphere is a
`C¹` diffeomorphism which is the identity near the great circle `w = 0`: it is a 1-fold cyclic
branched covering along the circle, orientation preserving, with the smooth local model along
it.  It is not smooth, as it is not twice differentiable where `|z|² = 1/2`.

## Main results

* `SphereTwist.isCyclic_twistBy`, `SphereTwist.contMDiff_twistBy`,
  `SphereTwist.hasSmoothBranchingIndex_twistBy`, `SphereTwist.preservesAt_twistBy`,
  `SphereTwist.not_contMDiff_twistBy`.
-/

open Metric Set Topology Filter Knot.OpenBook BranchedCover
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace SphereTwist

open SphereSquareCover (S3 gnomonic axialRe axialIm cutToCylinder)

/-! ### The square of the positive part -/

/-- The square of the positive part. -/
def sqPos (u : ℝ) : ℝ := max 0 u ^ 2

/-- The square of the positive part has derivative twice the positive part. -/
theorem hasDerivAt_sqPos (u : ℝ) : HasDerivAt sqPos (2 * max 0 u) u := by
  have hne : ∀ v ≠ (0 : ℝ), HasDerivAt sqPos (2 * max 0 v) v := by
    intro v hv
    rcases lt_or_gt_of_ne hv with h | h
    · rw [max_eq_left h.le, mul_zero]
      refine (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with w hw
      simp [sqPos, max_eq_left (mem_Iio.1 hw).le]
    · rw [max_eq_right h.le]
      have h2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * v) v := by
        simpa using hasDerivAt_pow 2 v
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with w hw
      simp [sqPos, max_eq_right (mem_Ioi.1 hw).le]
  rcases eq_or_ne u 0 with rfl | hu
  · exact hasDerivAt_of_hasDerivAt_of_ne hne
      ((continuous_const.max continuous_id).pow 2).continuousAt
      (continuous_const.mul (continuous_const.max continuous_id)).continuousAt
  · exact hne u hu

/-- The square of the positive part is once continuously differentiable. -/
theorem contDiff_sqPos : ContDiff ℝ 1 sqPos := by
  refine contDiff_one_iff_deriv.2 ⟨fun u => (hasDerivAt_sqPos u).differentiableAt, ?_⟩
  rw [show deriv sqPos = fun u => 2 * max 0 u from funext fun u => (hasDerivAt_sqPos u).deriv]
  fun_prop

/-- The sine of the square of the positive part is not twice differentiable at `0`. -/
theorem not_contDiffAt_sin_sqPos : ¬ ContDiffAt ℝ 2 (fun u => Real.sin (sqPos u)) 0 := by
  intro h
  have hd : DifferentiableAt ℝ (deriv fun u => Real.sin (sqPos u)) 0 := by
    have h' : ContDiffAt ℝ 1 (fderiv ℝ fun u => Real.sin (sqPos u)) 0 :=
      h.fderiv_right (by norm_num)
    exact (h'.differentiableAt (by simp)).clm_apply (differentiableAt_const (1 : ℝ))
  rw [show (deriv fun u => Real.sin (sqPos u)) =
      fun u => Real.cos (sqPos u) * (2 * max 0 u) from
    funext fun u => (hasDerivAt_sqPos u).sin.deriv] at hd
  have hl := hd.hasDerivAt.hasDerivWithinAt (s := Iic 0)
  have hr := hd.hasDerivAt.hasDerivWithinAt (s := Ici 0)
  have hl' : HasDerivWithinAt (fun u => Real.cos (sqPos u) * (2 * max 0 u)) 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      (fun u hu => by simp [max_eq_left (show u ≤ 0 from hu)]) (by simp)
  have hsm : HasDerivAt (fun u : ℝ => Real.cos (u ^ 2) * (2 * u)) 2 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).cos).fun_mul
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ))).congr_deriv (by simp)
  have hr' : HasDerivWithinAt (fun u => Real.cos (sqPos u) * (2 * max 0 u)) 2 (Ici 0) 0 :=
    hsm.hasDerivWithinAt.congr
      (fun u hu => by simp [sqPos, max_eq_right (show (0 : ℝ) ≤ u from hu)]) (by simp [sqPos])
  have e1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Iic 0) hl hl'
  have e2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hr hr'
  linarith

/-! ### The twist -/

/-- The map `(z, w) ↦ (z, w exp (i c φ |z|²))` of the 3-sphere. -/
def twistBy (c : ℝ) (x : S3) : S3 :=
  ⟨pt (z₁ x.1) (z₂ x.1 * Complex.exp ((c * sqPos (1 / 2 - ‖z₁ x.1‖ ^ 2) : ℝ) * Complex.I)),
    pt_mem_sphere (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact sq_add_sq_of_mem_sphere x)⟩

/-- The first coordinate is unchanged. -/
theorem z₁_twistBy (c : ℝ) (x : S3) : z₁ (twistBy c x).1 = z₁ x.1 := z₁_pt _ _

/-- The second coordinate is turned. -/
theorem z₂_twistBy (c : ℝ) (x : S3) : z₂ (twistBy c x).1 =
    z₂ x.1 * Complex.exp ((c * sqPos (1 / 2 - ‖z₁ x.1‖ ^ 2) : ℝ) * Complex.I) :=
  z₂_pt _ _

/-- Where `|z|² ≥ 1/2` nothing moves. -/
theorem twistBy_eq_self (c : ℝ) {x : S3} (hx : 1 / 2 ≤ ‖z₁ x.1‖ ^ 2) : twistBy c x = x := by
  refine BranchedCover.sphere_ext (z₁_twistBy c x) ?_
  rw [z₂_twistBy, sqPos, max_eq_left (by linarith)]
  simp

/-- Twists compose by adding their factors. -/
theorem twistBy_twistBy (c d : ℝ) (x : S3) : twistBy c (twistBy d x) = twistBy (c + d) x := by
  refine BranchedCover.sphere_ext (by simp only [z₁_twistBy]) ?_
  simp only [z₂_twistBy, z₁_twistBy, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The twist by `0` is the identity. -/
theorem twistBy_zero (x : S3) : twistBy 0 x = x :=
  BranchedCover.sphere_ext (z₁_twistBy 0 x) (by simp [z₂_twistBy])

/-- The great circle is preserved. -/
theorem twistBy_mem_greatCircle_iff (c : ℝ) (x : S3) :
    twistBy c x ∈ Sphere3.greatCircle ↔ x ∈ Sphere3.greatCircle := by
  simp [mem_greatCircle_iff_z₂, z₂_twistBy]

/-- The twist is once continuously differentiable. -/
theorem contMDiff_twistBy (c : ℝ) : ContMDiff (𝓡 3) (𝓡 3) 1 (twistBy c) := by
  have he : ContDiff ℝ 1 fun p : ℂ × ℂ =>
      Complex.exp ((c * sqPos (1 / 2 - ‖p.1‖ ^ 2) : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (contDiff_sqPos.comp (contDiff_const.sub (contDiff_fst.norm_sq ℂ))))).mul
        contDiff_const).cexp
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 1 fun x : S3 =>
      pt (z₁ x.1) (z₂ x.1 * Complex.exp
        ((c * sqPos (1 / 2 - ‖z₁ x.1‖ ^ 2) : ℝ) * Complex.I)) :=
    ((SphereSquareCover.contDiff_pt'.of_le (by simp)).comp
      (contDiff_fst.prodMk (contDiff_snd.mul he))).contMDiff.comp
        ((BranchedCover.contMDiff_z₁.prodMk_space BranchedCover.contMDiff_z₂).of_le (by simp))
  exact hf.codRestrict_sphere fun x => (twistBy c x).2

/-- The twist as a homeomorphism of the sphere. -/
def twistHomeomorph (c : ℝ) : S3 ≃ₜ S3 where
  toFun := twistBy c
  invFun := twistBy (-c)
  left_inv x := by rw [twistBy_twistBy, neg_add_cancel, twistBy_zero]
  right_inv x := by rw [twistBy_twistBy, add_neg_cancel, twistBy_zero]
  continuous_toFun := (contMDiff_twistBy c).continuous
  continuous_invFun := (contMDiff_twistBy (-c)).continuous

/-- The twist is a 1-fold cyclic branched covering over the great circle. -/
theorem isCyclic_twistBy (c : ℝ) :
    IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle 1 (twistBy c) :=
  (twistHomeomorph c).isCyclicBranchedCoveringOverKnot_greatCircle

/-- The twist has smooth branching index `1` at the points of the great circle. -/
theorem hasSmoothBranchingIndex_twistBy (c : ℝ) {x : S3} (hx : x ∈ Sphere3.greatCircle) :
    HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) (twistBy c) Sphere3.greatCircle x 1 := by
  have hu := SphereSquareCover.norm_z₁_eq_one hx
  obtain ⟨hR, h0⟩ := SphereSquareCover.gnomonic_centre hx
  have hfix : ∀ y ∈ (cutToCylinder (gnomonic _ hu) rfl).source, twistBy c y = y := by
    rintro y ⟨hy, ha, -⟩
    have hpos : 0 < axialRe (z₁ x.1) y := hy
    have ha' : ‖z₂ y.1 / (axialRe (z₁ x.1) y : ℂ)‖ < 1 := mem_ball_zero_iff.1 ha
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_one hpos] at ha'
    have h1 := SphereSquareCover.sq_axialRe_add_sq hu y
    have h2 := sq_add_sq_of_mem_sphere y
    have h3 : ‖z₂ y.1‖ ^ 2 < axialRe (z₁ x.1) y ^ 2 :=
      pow_lt_pow_left₀ ha' (norm_nonneg _) two_ne_zero
    exact twistBy_eq_self c (by nlinarith [sq_nonneg (axialIm (z₁ x.1) y)])
  refine ⟨one_pos, cutToCylinder (gnomonic _ hu) rfl, cutToCylinder (gnomonic _ hu) rfl,
    ⟨hR, ?_⟩, rfl, rfl, fun y hy => ?_, h0, fun y hy => ?_,
    fun y hy => SphereSquareCover.mem_branchSet_iff hu hy.1⟩
  · show gnomonic _ _ x ∈ branchingCylinder
    rw [h0]; simp [branchingCylinder]
  · rw [hfix y hy]; exact hy
  · rw [hfix y hy]; simp [pow_one]

/-- The differential of the twist is bijective. -/
theorem bijective_mfderiv_twistBy (c : ℝ) (x : S3) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (twistBy c) x) := by
  have hd := fun d y => ((contMDiff_twistBy d).mdifferentiable (by simp)) y
  have h := mfderiv_comp x (hd (-c) (twistBy c x)) (hd c x)
  rw [show twistBy (-c) ∘ twistBy c = id from funext fun y => by
    simp [twistBy_twistBy, twistBy_zero], mfderiv_id] at h
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (twistBy c) x) := fun v w hvw => by
    have hv := DFunLike.congr_fun h v
    have hw := DFunLike.congr_fun h w
    exact hv.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3) (twistBy (-c)) (twistBy c x)) hvw).trans
      hw.symm)
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) (twistBy c) x).toLinearMap
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L) hinj⟩

/-- The twist preserves the orientation of the sphere off the great circle. -/
theorem preservesAt_twistBy (c : ℝ) {x : S3} (hx : x ∉ Sphere3.greatCircle) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) (twistBy c) x := by
  set x₀ : S3 := axisPoint ((2 : ℂ), (0 : ℝ)) with hx₀
  have hmem : x₀ ∈ Sphere3.greatCircleᶜ := fun h =>
    z₂_axisPoint_ne_zero _ ((mem_greatCircle_iff_z₂ _).1 h)
  have hopen : IsOpen (Sphere3.greatCircleᶜ : Set S3) := by
    rw [show Sphere3.greatCircle = {y : S3 | z₂ y.1 = 0} from Set.ext mem_greatCircle_iff_z₂]
    exact (isClosed_eq (continuous_z₂.comp continuous_subtype_val)
      continuous_const).isOpen_compl
  have hbig : 1 / 2 < ‖z₁ x₀.1‖ ^ 2 := by
    rw [hx₀, z₁_axisPoint, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hev : twistBy c =ᶠ[𝓝 x₀] id :=
    ((((continuous_z₁.comp continuous_subtype_val).norm.pow 2).continuousAt).eventually
      (eventually_gt_nhds hbig)).mono fun y hy => twistBy_eq_self c (le_of_lt hy)
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected hopen
    Sphere3.isConnected_compl_greatCircle.isPreconnected (contMDiff_twistBy c).contMDiffOn
    (fun y _ => bijective_mfderiv_twistBy c y) hmem
    (((Manifold.sphereOrientation 3).preservesAt_id x₀).congr_of_eventuallyEq hev.symm) hx

/-- The twist by `1` is not smooth. -/
theorem not_contMDiff_twistBy : ¬ ContMDiff (𝓡 3) (𝓡 3) ∞ (twistBy 1) := by
  intro h
  set r : ℝ → ℝ := fun u => Real.sqrt ((1 / 2 - u) / (1 / 2 + u)) with hr
  have hr0 : ContDiffAt ℝ ∞ r 0 :=
    ((contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id)
      (by norm_num)).sqrt (by norm_num)
  have hG : ContDiff ℝ ∞ fun s : ℝ =>
      Real.sqrt (1 + s ^ 2) * (z₂ (twistBy 1 (axisPoint ((s : ℂ), 0))).1).im := by
    have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => axisPoint ((s : ℂ), (0 : ℝ)) :=
      BranchedCover.contMDiff_axisPoint.comp
        ((Complex.ofRealCLM.contDiff.prodMk contDiff_const).contMDiff)
    exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by positivity).mul
      (Complex.imCLM.contDiff.comp (BranchedCover.contMDiff_z₂.comp (h.comp hs)).contDiff)
  refine not_contDiffAt_sin_sqPos (((hG.contDiffAt.comp (0 : ℝ) hr0).of_le
    (by norm_cast)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
  have hq : 0 ≤ (1 / 2 - u) / (1 / 2 + u) := div_nonneg (by linarith [hu.2]) (by linarith [hu.1])
  have hsq : r u ^ 2 = (1 / 2 - u) / (1 / 2 + u) := Real.sq_sqrt hq
  have hz : ‖z₁ (axisPoint ((r u : ℂ), 0)).1‖ ^ 2 = 1 / 2 - u := by
    have hne : (1 / 2 + u : ℝ) ≠ 0 := by linarith [hu.1]
    rw [z₁_axisPoint, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity), hsq,
      show 1 + (1 / 2 - u) / (1 / 2 + u) = (1 / 2 + u)⁻¹ by
        rw [one_add_div hne, show 1 / 2 + u + (1 / 2 - u) = 1 by ring, one_div],
      inv_inv, mul_div_cancel₀ _ hne]
  have hpos : Real.sqrt (1 + r u ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  show Real.sin (sqPos u) =
    Real.sqrt (1 + r u ^ 2) * (z₂ (twistBy 1 (axisPoint ((r u : ℂ), 0))).1).im
  rw [z₂_twistBy, hz, show 1 / 2 - (1 / 2 - u) = u by ring, z₂_axisPoint]
  simp [Complex.exp_ofReal_mul_I_im, Complex.norm_real, sq_abs, hpos]

end SphereTwist

/-
The squaring map of the 3-sphere as a smooth double cover branched along a great circle.
-/
import Canon.Topology.Knot.BranchedCover
import Canon.Topology.BranchedCover.BranchingIndex
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.BranchedCover.Sphere
import Canon.Lemmas.BranchedCover.GreatCircleDouble
import Canon.Lemmas.BranchedCover.GreatCircleTame
import Canon.Lemmas.BranchedCover.ThreeFold.AxisCoord
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.Orientation.LocallyConstant

/-!
# The smooth double cover of the 3-sphere branched along a great circle

The map `(z, w) ↦ (z √(1 + |w|²), w²)` of the 3-sphere to itself is the angle-doubling covering
along the great circle `w = 0` after a homeomorphism of the sphere, it is smooth, and in smooth
charts around the circle it is `(z, t) ↦ (z², t)`.  It preserves the orientation off the circle.
-/

open Metric Set Topology Knot.OpenBook BranchedCover
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace SphereSquareCover

/-- The 3-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The map `(z, w) ↦ (z √(1 + |w|²), w |w|)` of the 3-sphere. -/
def radialMap (x : S3) : S3 :=
  ⟨pt (z₁ x.1 * (stretch (z₂ x.1) : ℂ)) (z₂ x.1 * (‖z₂ x.1‖ : ℂ)), pt_mem_sphere (by
    have h := sq_add_sq_of_mem_sphere x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stretch_pos _).le, mul_pow, stretch_sq,
      norm_mul, Complex.norm_real, norm_norm]
    nlinarith)⟩

/-- The radial map is continuous. -/
theorem continuous_radialMap : Continuous radialMap := by
  refine Continuous.subtype_mk (continuous_pt.comp (Continuous.prodMk ?_ ?_)) _
  · exact (continuous_z₁.comp continuous_subtype_val).mul (Complex.continuous_ofReal.comp
      (continuous_stretch.comp (continuous_z₂.comp continuous_subtype_val)))
  · exact (continuous_z₂.comp continuous_subtype_val).mul (Complex.continuous_ofReal.comp
      (continuous_norm.comp (continuous_z₂.comp continuous_subtype_val)))

/-- The radial map is a bijection of the sphere. -/
theorem bijective_radialMap : Function.Bijective radialMap := by
  constructor
  · intro x y h
    have h₁ := congrArg (fun u : S3 => z₁ u.1) h
    have h₂ := congrArg (fun u : S3 => z₂ u.1) h
    simp only [radialMap, z₁_pt, z₂_pt] at h₁ h₂
    have hn : ‖z₂ x.1‖ = ‖z₂ y.1‖ := by
      have := congrArg norm h₂
      simp only [norm_mul, Complex.norm_real, norm_norm] at this
      nlinarith [norm_nonneg (z₂ x.1), norm_nonneg (z₂ y.1)]
    have hw : z₂ x.1 = z₂ y.1 := by
      rcases eq_or_ne ‖z₂ x.1‖ 0 with h0 | h0
      · have h0' : ‖z₂ y.1‖ = 0 := hn ▸ h0
        rw [norm_eq_zero.1 h0, norm_eq_zero.1 h0']
      · rw [← hn] at h₂
        exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 h0) h₂
    refine BranchedCover.sphere_ext ?_ hw
    rw [hw] at h₁
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (stretch_pos _).ne') h₁
  · intro y
    set w := sqrtScale (z₂ y.1) with hw
    have hwn : ‖w‖ ^ 2 = ‖z₂ y.1‖ := by
      rw [hw, sqrtScale_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (norm_nonneg _)]
      rcases eq_or_ne ‖z₂ y.1‖ 0 with h0 | h0
      · rw [h0]; simp
      · field_simp
    have hww : w * (‖w‖ : ℂ) = z₂ y.1 := by
      have hwn' : ‖w‖ = Real.sqrt ‖z₂ y.1‖ := by rw [← hwn, Real.sqrt_sq (norm_nonneg _)]
      rw [hwn', hw, sqrtScale_apply, Complex.real_smul]
      rcases eq_or_ne ‖z₂ y.1‖ 0 with h0 | h0
      · rw [norm_eq_zero.1 h0]; simp
      · rw [mul_right_comm, ← Complex.ofReal_mul, inv_mul_cancel₀
          (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))), Complex.ofReal_one,
          one_mul]
    have h := sq_add_sq_of_mem_sphere y
    have hmem : ‖z₁ y.1 / (stretch w : ℂ)‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (stretch_pos w).le, div_pow, stretch_sq]
      have : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
      rw [← hwn] at h
      field_simp
      nlinarith
    refine ⟨⟨pt (z₁ y.1 / (stretch w : ℂ)) w, pt_mem_sphere hmem⟩,
      BranchedCover.sphere_ext ?_ ?_⟩
    · simp only [radialMap, z₁_pt, z₂_pt]
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (stretch_pos w).ne')
    · simp only [radialMap, z₂_pt]
      exact hww

/-- The homeomorphism `(z, w) ↦ (z √(1 + |w|²), w |w|)` of the 3-sphere. -/
def radial : S3 ≃ₜ S3 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_radialMap)
    continuous_radialMap

/-- The squaring map is the angle doubling after the radial homeomorphism. -/
theorem sphereSq_eq : sphereSq = Sphere3.polarCover ∘ radial := by
  funext x
  refine BranchedCover.sphere_ext ?_ ?_
  · rw [z₁_sphereSq, Function.comp_apply, z₁_polarCover]
    exact (z₁_pt _ _).symm
  · rw [z₂_sphereSq, Function.comp_apply, z₂_polarCover]
    change _ = polarDouble (z₂ (radialMap x).1)
    rw [radialMap, z₂_pt, polarDouble_eq_div, norm_mul, Complex.norm_real, norm_norm]
    rcases eq_or_ne ‖z₂ x.1‖ 0 with h0 | h0
    · rw [norm_eq_zero.1 h0]; simp
    · push_cast
      rw [eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.2 h0) (Complex.ofReal_ne_zero.2 h0))]
      ring

/-- The points over the great circle are those of the great circle. -/
theorem preimage_sphereSq : sphereSq ⁻¹' Sphere3.greatCircle = Sphere3.greatCircle := by
  ext x
  simp only [mem_preimage, mem_greatCircle_iff_z₂, z₂_sphereSq]
  exact pow_eq_zero_iff two_ne_zero

/-- The loops that lift under the squaring map are the classes that are `n`-th powers only for
`n = 2`. -/
theorem range_sphereSq_iff (n : ℕ) (x : ↥(sphereSq ⁻¹' Sphere3.greatCircleᶜ)) :
    (FundamentalGroup.map ⟨Sphere3.greatCircleᶜ.restrictPreimage sphereSq,
      continuous_sphereSq.restrictPreimage⟩ x).range = Abelianization.kerModPow _ n ↔ n = 2 := by
  have hc : Continuous sphereSq := continuous_sphereSq
  let rh : ↥(sphereSq ⁻¹' Sphere3.greatCircleᶜ) ≃ₜ
      ↥(Sphere3.polarCover ⁻¹' Sphere3.greatCircleᶜ) :=
    radial.subtype fun y => by simp [sphereSq_eq]
  let r : C(↥(sphereSq ⁻¹' Sphere3.greatCircleᶜ),
      ↥(Sphere3.polarCover ⁻¹' Sphere3.greatCircleᶜ)) := ⟨rh, rh.continuous⟩
  let P : C(↥(Sphere3.polarCover ⁻¹' Sphere3.greatCircleᶜ), ↥Sphere3.greatCircleᶜ) :=
    ⟨Sphere3.greatCircleᶜ.restrictPreimage Sphere3.polarCover,
      Sphere3.continuous_polarCover.restrictPreimage⟩
  have key : (⟨Sphere3.greatCircleᶜ.restrictPreimage sphereSq, hc.restrictPreimage⟩ :
      C(↥(sphereSq ⁻¹' Sphere3.greatCircleᶜ), ↥Sphere3.greatCircleᶜ)) = P.comp r :=
    ContinuousMap.ext fun y => Subtype.ext (congrFun sphereSq_eq y.1)
  have hsurj : Function.Surjective (FundamentalGroup.map r x) :=
    (FundamentalGroup.map_homeomorph_bijective rh x).2
  have this : (FundamentalGroup.map (P.comp r) x).range = (FundamentalGroup.map P (r x)).range := by
    ext g
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨FundamentalGroup.map r x c, (FundamentalGroup.map_comp_apply P r x c).symm⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := hsurj d
      exact ⟨c, FundamentalGroup.map_comp_apply P r x c⟩
  have hfin : (FundamentalGroup.map (P.comp r) x).range = Abelianization.kerModPow _ n ↔ n = 2 :=
    this ▸ Sphere3.range_map_restrictPreimage_polarCover_eq_iff (r x) n
  revert hfin
  rw [← key]
  exact id

/-- The squaring map is a branched covering over the great circle. -/
theorem isBranchedCoveringOverLink_sphereSq :
    IsBranchedCoveringOverLink Sphere3.greatCircle sphereSq := by
  have hb := Sphere3.isBranchedCoveringOverLink_polarCover
  have := Sphere3.locallyConnectedSpace_sphere
  rw [sphereSq_eq]
  refine isBranchedCoveringOverLink_of_finite hb.isClassicalLink
    (hb.continuous.comp radial.continuous)
    (Sphere3.polarCover_surjective.comp radial.surjective) (fun y => ?_)
    (hb.isCoveringMapOn.comp_homeomorph radial)
    fun x hx => hasBasis_nhds_preimage radial (hb.hasBasis_nhds (radial x) hx)
  rw [preimage_comp]
  exact (Sphere3.finite_preimage_polarCover y).preimage radial.injective.injOn

/-- The squaring map is a 2-fold cyclic branched covering over the great circle. -/
theorem isCyclic_sphereSq :
    IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle 2 sphereSq where
  toIsBranchedCoveringOverLink := isBranchedCoveringOverLink_sphereSq
  isTame := Sphere3.isTame_greatCircle
  isConnected_preimage_compl := by
    rw [preimage_compl, preimage_sphereSq]
    exact Sphere3.isConnected_compl_greatCircle
  range_map x := (range_sphereSq_iff 2 x).2 rfl

/-- The squaring map is not a 1-fold cyclic branched covering. -/
theorem not_isCyclic_one_sphereSq :
    ¬ IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle 1 sphereSq := fun h => by
  obtain ⟨x, hx⟩ := h.isConnected_preimage_compl.nonempty
  exact absurd ((range_sphereSq_iff 1 ⟨x, hx⟩).1 (h.range_map ⟨x, hx⟩)) (by decide)

/-! ### Smoothness -/

/-- The point of `ℝ⁴` depends smoothly on its two complex coordinates. -/
theorem contDiff_pt' : ContDiff ℝ ∞ fun p : ℂ × ℂ => pt p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [pt]
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The factor `√(1 + |w|²)` is smooth. -/
theorem contDiff_stretch' : ContDiff ℝ ∞ stretch :=
  (contDiff_const.add (contDiff_id.norm_sq ℂ)).sqrt fun w => by positivity

/-- The squaring map is smooth. -/
theorem contMDiff_sphereSq : ContMDiff (𝓡 3) (𝓡 3) ∞ sphereSq := by
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : S3 => pt (z₁ x.1 * (stretch (z₂ x.1) : ℂ)) (z₂ x.1 ^ 2) :=
    ((contDiff_pt'.comp ((contDiff_fst.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_stretch'.comp contDiff_snd))).prodMk (contDiff_snd.pow 2))).contMDiff.comp
        (BranchedCover.contMDiff_z₁.prodMk_space BranchedCover.contMDiff_z₂))
  exact hf.codRestrict_sphere fun x => (sphereSq x).2

/-! ### Charts around the great circle -/

/-- The real part of `ū z`. -/
def axialRe (u : ℂ) (x : S3) : ℝ := (starRingEnd ℂ u * z₁ x.1).re

/-- The imaginary part of `ū z`. -/
def axialIm (u : ℂ) (x : S3) : ℝ := (starRingEnd ℂ u * z₁ x.1).im

/-- `Re (ū z)` is smooth on the sphere. -/
theorem contMDiff_axialRe (u : ℂ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (axialRe u) :=
  (Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
    BranchedCover.contMDiff_z₁

/-- `Im (ū z)` is smooth on the sphere. -/
theorem contMDiff_axialIm (u : ℂ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (axialIm u) :=
  (Complex.imCLM.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
    BranchedCover.contMDiff_z₁

/-- `Re (ū z)² + Im (ū z)² = |z|²`. -/
theorem sq_axialRe_add_sq {u : ℂ} (hu : ‖u‖ = 1) (x : S3) :
    axialRe u x ^ 2 + axialIm u x ^ 2 = ‖z₁ x.1‖ ^ 2 := by
  have : ‖starRingEnd ℂ u * z₁ x.1‖ = ‖z₁ x.1‖ := by
    rw [norm_mul, RCLike.norm_conj, hu, one_mul]
  rw [← this, Complex.sq_norm, Complex.normSq_apply, axialRe, axialIm]; ring

/-- The first coordinate is `u (Re (ū z) + i Im (ū z))`. -/
theorem z₁_eq {u : ℂ} (hu : ‖u‖ = 1) (x : S3) :
    z₁ x.1 = u * ((axialRe u x : ℂ) + (axialIm u x : ℂ) * Complex.I) := by
  rw [axialRe, axialIm, Complex.re_add_im, ← mul_assoc, mul_comm u,
    conj_mul_self_of_norm_eq_one hu, one_mul]

/-- The length of `(1 + i t, w)`. -/
def axialLength (q : ℂ × ℝ) : ℝ := Real.sqrt (1 + q.2 ^ 2 + ‖q.1‖ ^ 2)

/-- The length of `(1 + i t, w)` is positive. -/
theorem axialLength_pos (q : ℂ × ℝ) : 0 < axialLength q := Real.sqrt_pos.2 (by positivity)

/-- The length of `(1 + i t, w)` is smooth. -/
theorem contDiff_axialLength : ContDiff ℝ ∞ axialLength :=
  ((contDiff_const.add (contDiff_snd.pow 2)).add (contDiff_fst.norm_sq ℂ)).sqrt
    fun q => by positivity

/-- The square of the length of `(1 + i t, w)`. -/
theorem axialLength_sq (q : ℂ × ℝ) : axialLength q ^ 2 = 1 + q.2 ^ 2 + ‖q.1‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- A positive `r` with `r² (1 + t² + |w|²) = 1` is the inverse of the length. -/
theorem axialLength_eq {q : ℂ × ℝ} {r : ℝ} (hr : 0 < r)
    (h : r ^ 2 * (1 + q.2 ^ 2 + ‖q.1‖ ^ 2) = 1) : (axialLength q)⁻¹ = r := by
  have : axialLength q = r⁻¹ := by
    rw [axialLength, show 1 + q.2 ^ 2 + ‖q.1‖ ^ 2 = r⁻¹ ^ 2 by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_right h]
    exact Real.sqrt_sq (by positivity)
  rw [this, inv_inv]

/-- The squared modulus of `c u (1 + i t)`. -/
theorem norm_sq_mul_one_add {u : ℂ} (hu : ‖u‖ = 1) (c t : ℝ) :
    ‖(c : ℂ) * (u * (1 + (t : ℂ) * Complex.I))‖ ^ 2 = c ^ 2 * (1 + t ^ 2) := by
  rw [norm_mul, norm_mul, hu, one_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_apply]
  simp; left; ring

/-- The chart `x ↦ (w / Re (ū z), Im (ū z) / Re (ū z))` on the half `Re (ū z) > 0` of the
sphere. -/
def gnomonic (u : ℂ) (hu : ‖u‖ = 1) :
    PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) S3 (ℂ × ℝ) ∞ where
  toFun x := (z₂ x.1 / (axialRe u x : ℂ), axialIm u x / axialRe u x)
  invFun q := ⟨pt (((axialLength q)⁻¹ : ℝ) * (u * (1 + (q.2 : ℂ) * Complex.I)))
      (((axialLength q)⁻¹ : ℝ) * q.1), pt_mem_sphere (by
    rw [norm_sq_mul_one_add hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, axialLength_sq]
    field_simp)⟩
  source := {x | 0 < axialRe u x}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := by
    show 0 < (starRingEnd ℂ u * z₁ (pt _ _)).re
    rw [z₁_pt, mul_left_comm, ← mul_assoc (starRingEnd ℂ u), conj_mul_self_of_norm_eq_one hu,
      one_mul, Complex.re_ofReal_mul]
    have := axialLength_pos q
    simp; positivity
  left_inv' x hx := by
    have hR : 0 < axialRe u x := hx
    have h := sq_add_sq_of_mem_sphere x
    have h' := sq_axialRe_add_sq hu x
    have hc : (axialLength (z₂ x.1 / (axialRe u x : ℂ), axialIm u x / axialRe u x))⁻¹ =
        axialRe u x := by
      refine axialLength_eq hR ?_
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      field_simp
      linarith
    have hR' : (axialRe u x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    refine BranchedCover.sphere_ext ?_ ?_
    · simp only [z₁_pt, hc]
      rw [z₁_eq hu x]
      push_cast
      field_simp
    · simp only [z₂_pt, hc]
      exact mul_div_cancel₀ _ hR'
  right_inv' q _ := by
    have hc := axialLength_pos q
    have hre : ∀ h, axialRe u (⟨pt (((axialLength q)⁻¹ : ℝ) * (u * (1 + (q.2 : ℂ) * Complex.I)))
        (((axialLength q)⁻¹ : ℝ) * q.1), h⟩ : S3) = (axialLength q)⁻¹ := fun h => by
      rw [axialRe, z₁_pt, mul_left_comm, ← mul_assoc (starRingEnd ℂ u),
        conj_mul_self_of_norm_eq_one hu, one_mul, Complex.re_ofReal_mul]
      simp
    have him : ∀ h, axialIm u (⟨pt (((axialLength q)⁻¹ : ℝ) * (u * (1 + (q.2 : ℂ) * Complex.I)))
        (((axialLength q)⁻¹ : ℝ) * q.1), h⟩ : S3) = (axialLength q)⁻¹ * q.2 := fun h => by
      rw [axialIm, z₁_pt, mul_left_comm, ← mul_assoc (starRingEnd ℂ u),
        conj_mul_self_of_norm_eq_one hu, one_mul, Complex.im_ofReal_mul]
      simp
    refine Prod.ext ?_ ?_
    · show z₂ (pt _ _) / (axialRe u _ : ℂ) = q.1
      rw [hre, z₂_pt]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (inv_ne_zero hc.ne'))
    · show axialIm u _ / axialRe u _ = q.2
      rw [hre, him]
      exact mul_div_cancel_left₀ _ (inv_ne_zero hc.ne')
  open_source := isOpen_lt continuous_const (contMDiff_axialRe u).continuous
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    intro x hx
    have hR : axialRe u x ≠ 0 := ne_of_gt hx
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ × ℝ => (q.1 / (q.2.1 : ℂ), q.2.2 / q.2.1))
        (z₂ x.1, axialRe u x, axialIm u x) := by
      simp only [div_eq_mul_inv]
      have hfst : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ × ℝ => q.2.1) (z₂ x.1, axialRe u x, axialIm u x) :=
        contDiffAt_fst.comp _ contDiffAt_snd
      refine (contDiffAt_fst.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hfst).inv
        (Complex.ofReal_ne_zero.2 hR))).prodMk ?_
      exact (contDiffAt_snd.comp _ contDiffAt_snd).mul (hfst.inv hR)
    exact (h1.contMDiffAt.comp x ((BranchedCover.contMDiff_z₂ x).prodMk_space
      ((contMDiff_axialRe u x).prodMk_space (contMDiff_axialIm u x)))).contMDiffWithinAt
  contMDiffOn_invFun := by
    have hi : ContDiff ℝ ∞ fun q : ℂ × ℝ => (((axialLength q)⁻¹ : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_axialLength.inv fun q => (axialLength_pos q).ne')
    have hf : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
        pt (((axialLength q)⁻¹ : ℝ) * (u * (1 + (q.2 : ℂ) * Complex.I)))
          (((axialLength q)⁻¹ : ℝ) * q.1) :=
      contDiff_pt'.comp ((hi.mul (contDiff_const.mul (contDiff_const.add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))).prodMk
          (hi.mul contDiff_fst))
    exact (hf.contMDiff.codRestrict_sphere _).contMDiffOn

/-- The square root of `Re (ū z) √(1 + |w|²)`. -/
def rootFactor (u : ℂ) (x : S3) : ℝ := Real.sqrt (axialRe u x * stretch (z₂ x.1))

/-- The chart `x ↦ (w / √(Re (ū z) √(1 + |w|²)), Im (ū z) / Re (ū z))`, in which the squaring
map is `(a, t) ↦ (a², t)`. -/
def squareRoot (u : ℂ) (hu : ‖u‖ = 1) :
    PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) S3 (ℂ × ℝ) ∞ where
  toFun x := (z₂ x.1 / (rootFactor u x : ℂ), axialIm u x / axialRe u x)
  invFun q := ⟨pt (((axialLength (q.1 ^ 2, q.2))⁻¹ /
        stretch ((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) * q.1) : ℝ) *
          (u * (1 + (q.2 : ℂ) * Complex.I)))
      ((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) * q.1), pt_mem_sphere (by
    have hL := axialLength_pos (q.1 ^ 2, q.2)
    have hL2 := axialLength_sq (q.1 ^ 2, q.2)
    rw [norm_pow] at hL2
    have hs := stretch_sq (((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) : ℂ) * q.1)
    have hn : ‖((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) : ℂ) * q.1‖ ^ 2 =
        (axialLength (q.1 ^ 2, q.2))⁻¹ * ‖q.1‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (inv_nonneg.2 hL.le)]
    rw [norm_sq_mul_one_add hu, div_pow, hs, hn]
    have : (0 : ℝ) < 1 + (axialLength (q.1 ^ 2, q.2))⁻¹ * ‖q.1‖ ^ 2 := by positivity
    field_simp
    nlinarith)⟩
  source := {x | 0 < axialRe u x}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := by
    show 0 < (starRingEnd ℂ u * z₁ (pt _ _)).re
    rw [z₁_pt, mul_left_comm, ← mul_assoc (starRingEnd ℂ u), conj_mul_self_of_norm_eq_one hu,
      one_mul, Complex.re_ofReal_mul]
    have := axialLength_pos (q.1 ^ 2, q.2)
    have := stretch_pos (((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) : ℂ) * q.1)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, gt_iff_lt]
    positivity
  left_inv' x hx := by
    have hR : 0 < axialRe u x := hx
    have h := sq_add_sq_of_mem_sphere x
    have h' := sq_axialRe_add_sq hu x
    have hs := stretch_pos (z₂ x.1)
    have hs2 := stretch_sq (z₂ x.1)
    have hk2 : rootFactor u x ^ 2 = axialRe u x * stretch (z₂ x.1) := Real.sq_sqrt (by positivity)
    have hk : 0 < rootFactor u x := Real.sqrt_pos.2 (by positivity)
    have hc : (axialLength ((z₂ x.1 / (rootFactor u x : ℂ)) ^ 2,
        axialIm u x / axialRe u x))⁻¹ = axialRe u x * stretch (z₂ x.1) := by
      refine axialLength_eq (by positivity) ?_
      simp only [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le, div_pow, hk2]
      field_simp
      nlinarith
    have hsq : Real.sqrt (axialRe u x * stretch (z₂ x.1)) = rootFactor u x := rfl
    have hw : (rootFactor u x : ℂ) * (z₂ x.1 / (rootFactor u x : ℂ)) = z₂ x.1 :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hk.ne')
    have hR' : (axialRe u x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    have hs' : (stretch (z₂ x.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    refine BranchedCover.sphere_ext ?_ ?_
    · simp only [z₁_pt, hc, hsq, hw]
      rw [z₁_eq hu x]
      push_cast
      field_simp
    · simp only [z₂_pt, hc, hsq, hw]
  right_inv' q _ := by
    have hL := axialLength_pos (q.1 ^ 2, q.2)
    set c := (axialLength (q.1 ^ 2, q.2))⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 hL
    set s := stretch (((Real.sqrt c : ℝ) : ℂ) * q.1) with hs
    have hs0 : 0 < s := stretch_pos _
    have hre : ∀ h, axialRe u (⟨pt (((c / s : ℝ) : ℂ) * (u * (1 + (q.2 : ℂ) * Complex.I)))
        (((Real.sqrt c : ℝ) : ℂ) * q.1), h⟩ : S3) = c / s := fun h => by
      rw [axialRe, z₁_pt, mul_left_comm, ← mul_assoc (starRingEnd ℂ u),
        conj_mul_self_of_norm_eq_one hu, one_mul, Complex.re_ofReal_mul]
      simp
    have him : ∀ h, axialIm u (⟨pt (((c / s : ℝ) : ℂ) * (u * (1 + (q.2 : ℂ) * Complex.I)))
        (((Real.sqrt c : ℝ) : ℂ) * q.1), h⟩ : S3) = c / s * q.2 := fun h => by
      rw [axialIm, z₁_pt, mul_left_comm, ← mul_assoc (starRingEnd ℂ u),
        conj_mul_self_of_norm_eq_one hu, one_mul, Complex.im_ofReal_mul]
      simp
    have hk : ∀ h, rootFactor u (⟨pt (((c / s : ℝ) : ℂ) * (u * (1 + (q.2 : ℂ) * Complex.I)))
        (((Real.sqrt c : ℝ) : ℂ) * q.1), h⟩ : S3) = Real.sqrt c := fun h => by
      rw [rootFactor, hre, z₂_pt, ← hs, div_mul_cancel₀ _ hs0.ne']
    have hsc : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.2 hc0
    refine Prod.ext ?_ ?_
    · show z₂ (pt _ _) / (rootFactor u _ : ℂ) = q.1
      rw [hk, z₂_pt]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hsc)
    · show axialIm u _ / axialRe u _ = q.2
      rw [hre, him]
      exact mul_div_cancel_left₀ _ (div_ne_zero hc0.ne' hs0.ne')
  open_source := isOpen_lt continuous_const (contMDiff_axialRe u).continuous
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    intro x hx
    have hR : 0 < axialRe u x := hx
    have hk : axialRe u x * stretch (z₂ x.1) ≠ 0 := (mul_pos hR (stretch_pos _)).ne'
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ × ℝ =>
        (q.1 / (Real.sqrt (q.2.1 * stretch q.1) : ℂ), q.2.2 / q.2.1))
        (z₂ x.1, axialRe u x, axialIm u x) := by
      simp only [div_eq_mul_inv]
      have hfst : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ × ℝ => q.2.1) (z₂ x.1, axialRe u x, axialIm u x) :=
        contDiffAt_fst.comp _ contDiffAt_snd
      have hroot : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ × ℝ => Real.sqrt (q.2.1 * stretch q.1))
          (z₂ x.1, axialRe u x, axialIm u x) :=
        (hfst.mul (contDiff_stretch'.contDiffAt.comp _ contDiffAt_fst)).sqrt hk
      refine (contDiffAt_fst.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hroot).inv
        (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (mul_pos hR (stretch_pos _)))))).prodMk ?_
      exact (contDiffAt_snd.comp _ contDiffAt_snd).mul (hfst.inv hR.ne')
    exact (h1.contMDiffAt.comp x ((BranchedCover.contMDiff_z₂ x).prodMk_space
      ((contMDiff_axialRe u x).prodMk_space (contMDiff_axialIm u x)))).contMDiffWithinAt
  contMDiffOn_invFun := by
    have hc : ContDiff ℝ ∞ fun q : ℂ × ℝ => (axialLength (q.1 ^ 2, q.2))⁻¹ :=
      (contDiff_axialLength.comp ((contDiff_fst.pow 2).prodMk contDiff_snd)).inv
        fun q => (axialLength_pos _).ne'
    have hw : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
        ((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) : ℂ) * q.1 :=
      (Complex.ofRealCLM.contDiff.comp
        (hc.sqrt fun q => (inv_pos.2 (axialLength_pos _)).ne')).mul contDiff_fst
    have hz := Complex.ofRealCLM.contDiff.comp
      (hc.div (contDiff_stretch'.comp hw) fun q => (stretch_pos _).ne')
    have hf : ContDiff ℝ ∞ fun q : ℂ × ℝ => pt (((axialLength (q.1 ^ 2, q.2))⁻¹ /
        stretch ((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) * q.1) : ℝ) *
          (u * (1 + (q.2 : ℂ) * Complex.I)))
        ((Real.sqrt (axialLength (q.1 ^ 2, q.2))⁻¹ : ℝ) * q.1) :=
      contDiff_pt'.comp ((hz.mul (contDiff_const.mul (contDiff_const.add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))).prodMk hw)
    exact (hf.contMDiff.codRestrict_sphere _).contMDiffOn

/-- A chart onto `ℂ × ℝ` cut down to the cylinder. -/
def cutToCylinder (e : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) S3 (ℂ × ℝ) ∞)
    (he : e.target = univ) : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) S3 (ℂ × ℝ) ∞ where
  toFun := e
  invFun := e.invFun
  source := e.source ∩ e ⁻¹' branchingCylinder
  target := branchingCylinder
  map_source' _ hx := hx.2
  map_target' q hq := by
    have hq' : q ∈ e.target := he ▸ mem_univ q
    exact ⟨e.map_target' hq', by
      show e (e.invFun q) ∈ branchingCylinder
      rw [show e (e.invFun q) = q from e.right_inv' hq']; exact hq⟩
  left_inv' _ hx := e.left_inv' hx.1
  right_inv' q _ := e.right_inv' (he ▸ mem_univ q)
  open_source := e.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage e.open_source
    (Metric.isOpen_ball.prod Metric.isOpen_ball)
  open_target := Metric.isOpen_ball.prod Metric.isOpen_ball
  contMDiffOn_toFun := e.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := e.contMDiffOn_invFun.mono (he ▸ subset_univ _)

/-- On the great circle the first coordinate has modulus one. -/
theorem norm_z₁_eq_one {x : S3} (hx : x ∈ Sphere3.greatCircle) : ‖z₁ x.1‖ = 1 := by
  have h := sq_add_sq_of_mem_sphere x
  rw [(mem_greatCircle_iff_z₂ x).1 hx, norm_zero] at h
  nlinarith [norm_nonneg (z₁ x.1)]

/-- The chart at a point of the great circle sends it to the origin. -/
theorem gnomonic_centre {x : S3} (hx : x ∈ Sphere3.greatCircle) :
    0 < axialRe (z₁ x.1) x ∧ gnomonic (z₁ x.1) (norm_z₁_eq_one hx) x = (0, 0) := by
  have hu := norm_z₁_eq_one hx
  have hR : axialRe (z₁ x.1) x = 1 := by
    rw [axialRe, conj_mul_self_of_norm_eq_one hu]; rfl
  have hI : axialIm (z₁ x.1) x = 0 := by
    rw [axialIm, conj_mul_self_of_norm_eq_one hu]; rfl
  refine ⟨by rw [hR]; exact one_pos, ?_⟩
  show (z₂ x.1 / (axialRe (z₁ x.1) x : ℂ), _) = _
  rw [(mem_greatCircle_iff_z₂ x).1 hx, hI]; simp

/-- In the chart the great circle is the axis. -/
theorem mem_branchSet_iff {u : ℂ} (hu : ‖u‖ = 1) {y : S3} (hy : 0 < axialRe u y) :
    y ∈ Sphere3.greatCircle ↔ (gnomonic u hu y).1 = 0 := by
  show _ ↔ z₂ y.1 / (axialRe u y : ℂ) = 0
  rw [mem_greatCircle_iff_z₂, div_eq_zero_iff, or_iff_left (Complex.ofReal_ne_zero.2 hy.ne')]

/-- The identity has smooth branching index `1` at the points of the great circle. -/
theorem hasSmoothBranchingIndex_id {x : S3} (hx : x ∈ Sphere3.greatCircle) :
    HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) id Sphere3.greatCircle x 1 := by
  obtain ⟨hR, h0⟩ := gnomonic_centre hx
  refine ⟨one_pos, cutToCylinder (gnomonic _ (norm_z₁_eq_one hx)) rfl,
    cutToCylinder (gnomonic _ (norm_z₁_eq_one hx)) rfl,
    ⟨hR, ?_⟩, rfl, rfl, fun _ hy => hy, h0, fun y _ => ?_,
    fun y hy => mem_branchSet_iff (norm_z₁_eq_one hx) hy.1⟩
  · show gnomonic _ _ x ∈ branchingCylinder
    rw [h0]; simp [branchingCylinder]
  · simp [pow_one]

/-- In the two charts the squaring map is `(a, t) ↦ (a², t)`. -/
theorem gnomonic_sphereSq {u : ℂ} (hu : ‖u‖ = 1) {y : S3} (hy : 0 < axialRe u y) :
    0 < axialRe u (sphereSq y) ∧
      gnomonic u hu (sphereSq y) = ((squareRoot u hu y).1 ^ 2, (squareRoot u hu y).2) := by
  have hs := stretch_pos (z₂ y.1)
  have hre : axialRe u (sphereSq y) = axialRe u y * stretch (z₂ y.1) := by
    rw [axialRe, z₁_sphereSq, ← mul_assoc, Complex.re_mul_ofReal]; rfl
  have him : axialIm u (sphereSq y) = axialIm u y * stretch (z₂ y.1) := by
    rw [axialIm, z₁_sphereSq, ← mul_assoc, Complex.im_mul_ofReal]; rfl
  refine ⟨hre ▸ mul_pos hy hs, ?_⟩
  show (z₂ (sphereSq y).1 / (axialRe u (sphereSq y) : ℂ), axialIm u (sphereSq y) /
    axialRe u (sphereSq y)) = ((z₂ y.1 / (rootFactor u y : ℂ)) ^ 2, axialIm u y / axialRe u y)
  rw [z₂_sphereSq, hre, him, div_pow, ← Complex.ofReal_pow, rootFactor,
    Real.sq_sqrt (mul_pos hy hs).le, mul_div_mul_right _ _ hs.ne']

/-- The squaring map has smooth branching index `2` at the points of the great circle. -/
theorem hasSmoothBranchingIndex_sphereSq {x : S3} (hx : x ∈ Sphere3.greatCircle) :
    HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) sphereSq Sphere3.greatCircle x 2 := by
  have hu := norm_z₁_eq_one hx
  obtain ⟨hR, h0⟩ := gnomonic_centre hx
  have hx0 : squareRoot (z₁ x.1) hu x = (0, 0) := by
    show (z₂ x.1 / _, _) = _
    rw [(mem_greatCircle_iff_z₂ x).1 hx]
    have := congrArg Prod.snd h0
    simp only at this ⊢
    rw [zero_div]; exact Prod.ext rfl this
  refine ⟨two_pos, cutToCylinder (squareRoot _ hu) rfl, cutToCylinder (gnomonic _ hu) rfl,
    ⟨hR, ?_⟩, rfl, rfl, fun y hy => ?_, hx0, fun y hy => (gnomonic_sphereSq hu hy.1).2,
    fun y hy => mem_branchSet_iff hu hy.1⟩
  · show squareRoot _ _ x ∈ branchingCylinder
    rw [hx0]; simp [branchingCylinder]
  · obtain ⟨h1, h2⟩ := gnomonic_sphereSq hu hy.1
    refine ⟨h1, ?_⟩
    show gnomonic _ hu (sphereSq y) ∈ branchingCylinder
    obtain ⟨ha, hb⟩ := hy.2
    rw [h2]
    refine ⟨?_, hb⟩
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 ha) two_ne_zero

/-! ### The orientation -/

/-- The squaring map in the coordinates `(z, θ)` off the great circle. -/
def coordSq (q : ℂ × ℝ) : ℂ × ℝ := (Real.sqrt (2 + ‖q.1‖ ^ 2) • q.1, 2 * q.2)

/-- The squaring map in the coordinates `(z, θ)`. -/
theorem sphereSq_axisPoint (q : ℂ × ℝ) : sphereSq (axisPoint q) = axisPoint (coordSq q) := by
  have hA : (0 : ℝ) < 1 + ‖q.1‖ ^ 2 := by positivity
  have hB : (0 : ℝ) < 2 + ‖q.1‖ ^ 2 := by positivity
  have hn : Real.sqrt (1 + ‖(coordSq q).1‖ ^ 2) = 1 + ‖q.1‖ ^ 2 := by
    rw [coordSq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hB.le]
    rw [show 1 + (2 + ‖q.1‖ ^ 2) * ‖q.1‖ ^ 2 = (1 + ‖q.1‖ ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq hA.le
  have hw : ‖z₂ (axisPoint q).1‖ ^ 2 = (1 + ‖q.1‖ ^ 2)⁻¹ := by
    rw [norm_z₂_axisPoint, inv_pow, Real.sq_sqrt hA.le]
  have hst : stretch (z₂ (axisPoint q).1) =
      Real.sqrt (2 + ‖q.1‖ ^ 2) / Real.sqrt (1 + ‖q.1‖ ^ 2) := by
    rw [stretch, hw, ← Real.sqrt_div hB.le]
    congr 1
    field_simp
    ring
  refine BranchedCover.sphere_ext ?_ ?_
  · rw [z₁_sphereSq, z₁_axisPoint, z₁_axisPoint (coordSq q), hn, hst, coordSq, Complex.real_smul]
    push_cast
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le]
    push_cast
    ring
  · rw [z₂_sphereSq, z₂_axisPoint, z₂_axisPoint (coordSq q), hn, mul_pow, ← Complex.ofReal_pow,
      inv_pow, Real.sq_sqrt hA.le, sq (Complex.exp _), ← Complex.exp_add, coordSq]
    push_cast
    ring_nf

/-- The derivative of the squaring map in the coordinates `(z, θ)`. -/
theorem hasFDerivAt_coordSq (q : ℂ × ℝ) :
    HasFDerivAt coordSq ((Real.sqrt (2 + ‖q.1‖ ^ 2) • ContinuousLinearMap.fst ℝ ℂ ℝ +
      ((1 / (2 * Real.sqrt (2 + ‖q.1‖ ^ 2))) •
        ((2 : ℕ) • (innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ))).smulRight q.1).prod
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
  (((hasFDerivAt_fst.norm_sq.const_add (2 : ℝ)).sqrt (by positivity)).smul
    hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_mul (2 : ℝ))

/-- The squaring map in the coordinates `(z, θ)` is smooth. -/
theorem contDiff_coordSq : ContDiff ℝ ∞ coordSq :=
  (((contDiff_const.add (contDiff_fst.norm_sq ℂ)).sqrt fun q => by positivity).smul
    contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)

/-- The derivative in the coordinates `(z, θ)` is bijective. -/
theorem bijective_fderiv_coordSq (q : ℂ × ℝ) : Function.Bijective (fderiv ℝ coordSq q) := by
  have hinj : Function.Injective (fderiv ℝ coordSq q) := by
    rw [(hasFDerivAt_coordSq q).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : Real.sqrt (2 + ‖q.1‖ ^ 2) • v.1 + ((1 / (2 * Real.sqrt (2 + ‖q.1‖ ^ 2))) •
        ((2 : ℕ) • inner ℝ q.1 v.1)) • q.1 = 0 := congrArg Prod.fst hv
    have h2 : (2 : ℝ) • v.2 = 0 := congrArg Prod.snd hv
    set r := Real.sqrt (2 + ‖q.1‖ ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have h3 := congrArg (fun w => inner ℝ v.1 w) h1
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, real_inner_comm q.1 v.1, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat] at h3
    have h5 : 0 ≤ r⁻¹ * (inner ℝ q.1 v.1 * inner ℝ q.1 v.1) :=
      mul_nonneg (inv_nonneg.2 hr0.le) (mul_self_nonneg _)
    have h6 : r * ‖v.1‖ ^ 2 + r⁻¹ * (inner ℝ q.1 v.1 * inner ℝ q.1 v.1) = 0 := by
      rw [← h3]; field_simp
    have h4 : ‖v.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1‖]
    exact Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
      ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (fderiv ℝ coordSq q).toLinearMap) hinj⟩

/-- The chain rule for the squaring map and the coordinates `(z, θ)`. -/
theorem mfderiv_axisPoint_comp (q : ℂ × ℝ) (v : ℂ × ℝ) :
    mfderiv (𝓡 3) (𝓡 3) sphereSq (axisPoint q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint q v) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (coordSq q) (fderiv ℝ coordSq q v) := by
  have hs := (contMDiff_sphereSq.mdifferentiable (by simp)) (axisPoint q)
  have ha := fun r => (contMDiff_axisPoint.mdifferentiable (by simp)) r
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) coordSq q :=
    contDiff_coordSq.contMDiff.mdifferentiable (by simp) q
  have h1 := mfderiv_comp q hs (ha q)
  have h2 := mfderiv_comp q (ha (coordSq q)) hc
  rw [show sphereSq ∘ axisPoint = axisPoint ∘ coordSq from funext sphereSq_axisPoint] at h1
  rw [mfderiv_eq_fderiv] at h2
  exact DFunLike.congr_fun (h1.symm.trans h2) v

/-- The coordinates `(z, θ)` have bijective differential. -/
theorem bijective_mfderiv_axisPoint (q : ℂ × ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint q) := by
  rw [← (isLocalDiffeomorph_axisPoint.mfderivToContinuousLinearEquiv_coe (by simp) q)]
  exact ContinuousLinearEquiv.bijective _

/-- Off the great circle the squaring map has bijective differential. -/
theorem bijective_mfderiv_sphereSq {x : S3} (hx : x ∉ Sphere3.greatCircle) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) sphereSq x) := by
  obtain ⟨q, rfl⟩ := exists_axisPoint_eq (fun h => hx ((mem_greatCircle_iff_z₂ x).2 h))
  have hψ := bijective_mfderiv_axisPoint q
  have key : ∀ v, mfderiv (𝓡 3) (𝓡 3) sphereSq (axisPoint q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint q v) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (coordSq q) (fderiv ℝ coordSq q v) :=
    mfderiv_axisPoint_comp q
  have hB : Function.Bijective (fun v => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (coordSq q)
      (fderiv ℝ coordSq q v)) :=
    (bijective_mfderiv_axisPoint _).comp (bijective_fderiv_coordSq q)
  exact (Function.Bijective.of_comp_iff _ hψ).1 (by
    refine (?_ : Function.Bijective (fun v => mfderiv (𝓡 3) (𝓡 3) sphereSq (axisPoint q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint q v)))
    simp only [key]
    exact hB)

/-- An automorphism of positive determinant fixes every orientation. -/
theorem map_orientation_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] E) (hL : 0 < LinearMap.det (L : E →ₗ[ℝ] E))
    (w : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E)) L w = w :=
  (_root_.Orientation.map_eq_iff_det_pos w L (by simp)).2 hL

/-- The squaring map preserves the orientation of the sphere off the great circle. -/
theorem preservesAt_sphereSq {x : S3} (hx : x ∉ Sphere3.greatCircle) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) sphereSq x := by
  set x₀ : S3 := axisPoint (0, 0) with hx₀
  have hmem : x₀ ∈ Sphere3.greatCircleᶜ := fun h =>
    z₂_axisPoint_ne_zero _ ((mem_greatCircle_iff_z₂ _).1 h)
  have hfix : sphereSq x₀ = x₀ := by
    rw [hx₀, sphereSq_axisPoint]; simp [coordSq]
  have hopen : IsOpen (Sphere3.greatCircleᶜ : Set S3) := by
    rw [show Sphere3.greatCircle = {y : S3 | z₂ y.1 = 0} from Set.ext mem_greatCircle_iff_z₂]
    exact (isClosed_eq (continuous_z₂.comp continuous_subtype_val)
      continuous_const).isOpen_compl
  refine Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected hopen
    Sphere3.isConnected_compl_greatCircle.isPreconnected
    ((contMDiff_sphereSq.of_le (by simp)).contMDiffOn) (fun y hy => bijective_mfderiv_sphereSq hy)
    hmem ?_ hx
  let D : (ℂ × ℝ) ≃ₗ[ℝ] (ℂ × ℝ) :=
    LinearEquiv.ofBijective (fderiv ℝ coordSq (0, 0)).toLinearMap (bijective_fderiv_coordSq _)
  let P : (ℂ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (0, 0)).toLinearMap
      (bijective_mfderiv_axisPoint _)
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (P.symm.trans D).trans P
  have hD : (D : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) =
      LinearMap.prodMap (Real.sqrt 2 • LinearMap.id) ((2 : ℝ) • LinearMap.id) := by
    refine LinearMap.ext fun v => ?_
    show fderiv ℝ coordSq (0, 0) v = _
    rw [(hasFDerivAt_coordSq (0, 0)).fderiv]
    simp
  have hdet : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    have : (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (P : (ℂ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ (D : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) ∘ₗ
          (P.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℂ × ℝ)) := LinearMap.ext fun _ => rfl
    rw [this, LinearMap.det_conj, hD, LinearMap.det_prodMap, LinearMap.det_smul,
      LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    positivity
  refine ⟨L, fun v => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := P.surjective v
    have := mfderiv_axisPoint_comp (0, 0) w
    show P (D (P.symm (P w))) = _
    rw [P.symm_apply_apply]
    refine Eq.trans ?_ this.symm
    show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (0, 0) _ = _
    rw [show coordSq (0, 0) = ((0, 0) : ℂ × ℝ) by simp [coordSq]]
    rfl
  · rw [hfix]
    simp only [finCongr_refl, _root_.Orientation.reindex_refl]
    exact map_orientation_eq (E := EuclideanSpace ℝ (Fin 3)) L hdet
      ((Manifold.sphereOrientation 3).toFun x₀)

end SphereSquareCover

namespace SphereSquareCover

/-- The map `r ↦ (cos r, sin r)` of the line into the sphere, which crosses the great circle. -/
def crossing (r : ℝ) : S3 :=
  ⟨pt (Real.cos r) (Real.sin r), pt_mem_sphere (by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq r)⟩

/-- The crossing curve is smooth. -/
theorem contMDiff_crossing : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ crossing :=
  ((contDiff_pt'.comp ((Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).prodMk
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin))).contMDiff).codRestrict_sphere _

/-- The crossing curve starts on the great circle. -/
theorem crossing_zero_mem : crossing 0 ∈ Sphere3.greatCircle := by
  simp [mem_greatCircle_iff_z₂, crossing]

/-- The differential of the squaring map is not injective on the great circle. -/
theorem not_preservesAt_sphereSq :
    ¬ (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) sphereSq
      (crossing 0) := by
  rintro ⟨A, hA, -⟩
  have hg := (contMDiff_crossing.mdifferentiable (by simp)) 0
  have hs := (contMDiff_sphereSq.mdifferentiable (by simp)) (crossing 0)
  have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun x : S3 => z₂ x.1) (crossing 0) :=
    BranchedCover.contMDiff_z₂.mdifferentiable (by simp) _
  have heven : (sphereSq ∘ crossing) ∘ (fun r : ℝ => -r) = sphereSq ∘ crossing := by
    funext r
    refine BranchedCover.sphere_ext ?_ ?_ <;> simp [crossing, stretch_neg]
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (sphereSq ∘ crossing) 0 (1 : ℝ) = 0 := by
    set L := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (sphereSq ∘ crossing) 0 with hL
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (g := sphereSq ∘ crossing)
      (f := fun r : ℝ => -r) (by rw [neg_zero]; exact (hs.comp 0 hg))
      (differentiableAt_id.neg.mdifferentiableAt)
    rw [heven] at h1
    have hn : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => -r) 0 (1 : ℝ) = (-1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun r : ℝ => -r) 0 (1 : ℝ) = -1
      rw [show (fun r : ℝ => -r) = -(id : ℝ → ℝ) from rfl, fderiv_neg, fderiv_id]; rfl
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (sphereSq ∘ crossing) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (sphereSq ∘ crossing) (-0) (-1 : ℝ) := by
      have h3 := DFunLike.congr_fun h1 (1 : ℝ)
      exact h3.trans (congrArg _ hn)
    rw [neg_zero, ← hL] at h2
    have h4 : L (1 : ℝ) = -L (1 : ℝ) := h2.trans (map_neg L (1 : ℝ))
    have h5 : (L (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = -L (1 : ℝ) := h4
    have h6 : (2 : ℝ) • (L (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h5
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  rw [mfderiv_comp (0 : ℝ) hs hg] at hd
  have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) crossing 0 (1 : ℝ) = 0 :=
    A.injective ((hA _).trans (hd.trans (map_zero A).symm))
  have h3 := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hp hg) (1 : ℝ)
  have hc : HasDerivAt (fun r : ℝ => (Real.sin r : ℂ)) ((1 : ℝ) : ℂ) 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have : (fun x : S3 => z₂ x.1) ∘ crossing = fun r : ℝ => (Real.sin r : ℂ) := by
    funext r; simp [crossing]
  rw [this, mfderiv_eq_fderiv] at h3
  have h4 : fderiv ℝ (fun r : ℝ => (Real.sin r : ℂ)) 0 (1 : ℝ) = 1 := by
    rw [fderiv_apply_one_eq_deriv, hc.deriv, Complex.ofReal_one]
  have h5 : fderiv ℝ (fun r : ℝ => (Real.sin r : ℂ)) 0 (1 : ℝ) = 0 := by
    refine h3.trans ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x : S3 => z₂ x.1) (crossing 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) crossing 0 (1 : ℝ)) = 0
    rw [hz, map_zero]
  exact one_ne_zero (h4.symm.trans h5)

/-- Doubling the angle is not smooth. -/
theorem not_contMDiff_polarCover : ¬ ContMDiff (𝓡 3) (𝓡 3) ∞ Sphere3.polarCover := by
  intro h
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun r : ℝ => z₂ (Sphere3.polarCover (crossing r)).1) :=
    BranchedCover.contMDiff_z₂.comp (h.comp contMDiff_crossing)
  have h2 : DifferentiableAt ℝ (fun r : ℝ => (z₂ (Sphere3.polarCover (crossing r)).1).re) 0 :=
    Complex.reCLM.differentiableAt.comp _
      ((h1.contDiff.differentiable (by simp)) 0)
  have h3 : (fun r : ℝ => (z₂ (Sphere3.polarCover (crossing r)).1).re) = fun r => |Real.sin r| := by
    funext r
    rw [z₂_polarCover, crossing, z₂_pt, polarDouble_eq_div, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, ← sq_abs, pow_two,
      mul_self_div_self]
  rw [h3] at h2
  have h4 : DifferentiableAt ℝ (fun r : ℝ => |Real.sin r|) (Real.arcsin 0) := by
    rwa [Real.arcsin_zero]
  refine not_differentiableAt_abs_zero ((h4.comp 0
    (Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with r hr
  simp [Real.sin_arcsin hr.1.le hr.2.le]

end SphereSquareCover

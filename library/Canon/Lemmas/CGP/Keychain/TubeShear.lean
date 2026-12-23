/-
A tube of the round circle of the cube with straight vertical segments and linear great-circle
coordinates.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.CGP.RoundLinkClass
import Canon.Lemmas.CGP.RoundSimilarity
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.SurgeryMapScale
import Canon.Lemmas.Manifold3.UnknotSurgery
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A tube of the round circle with straight vertical segments

In the great-circle tube `(θ, b) ↦ (e^{iθ}, b) / √(1 + |b|²)` the point `c` above the round
circle, read by the round chart, has the disc coordinate `c + i c² / 2`.  A small compactly
supported shear `φ` of the disc coordinate sends this to `c`, and acts on the 3-sphere as a
diffeomorphism which is the identity outside a neighbourhood of the great circle.  So the round
circle has a tube whose segments from the core to the parallel are vertical straight segments
and which is the great-circle tube, scaled, in the coordinates given by this diffeomorphism.

## Main definitions and results

* `CGP.fibreDiffeo`: the diffeomorphism of the 3-sphere given by a diffeomorphism of the disc
  coordinate which is the identity far from the origin.
* `CGP.Keychain.straighten`: the diffeomorphism from the reading in space to these coordinates.
* `CGP.Keychain.tube`: the tube; `CGP.Keychain.preservesOrientation_tube`,
  `CGP.Keychain.isAnnulusOf_tube`, `CGP.Keychain.sphereLinkingNumber_corePair_tube`.

This file contains lemmas and the auxiliary objects they are about.
-/

open Set Metric RibbonGraphB
open scoped Manifold ContDiff Topology NNReal unitInterval

noncomputable section

namespace CGP

open Knot.SphereTube Manifold3.UnknotSurgery

/-! ### Diffeomorphisms of the disc coordinate on the 3-sphere -/

/-- The map of `ℝ⁴ = ℂ²` that applies `φ` to the disc coordinate `w / |z|` of a point with
`z ≠ 0` and keeps its angle `z / |z|`; it keeps the points with `z = 0`. -/
def fibreFun (φ : ℂ → ℂ) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  if zCoord v = 0 then v else
    (Real.sqrt (1 + ‖φ (wCoord v / (‖zCoord v‖ : ℂ))‖ ^ 2))⁻¹ •
      ofCoords (phase (zCoord v)) (φ (wCoord v / (‖zCoord v‖ : ℂ)))

theorem norm_ofCoords_phase {z : ℂ} (hz : z ≠ 0) (b : ℂ) :
    ‖ofCoords (phase z) b‖ = Real.sqrt (1 + ‖b‖ ^ 2) := by
  have h : ‖ofCoords (phase z) b‖ ^ 2 = Real.sqrt (1 + ‖b‖ ^ 2) ^ 2 := by
    rw [norm_sq_eq, zCoord_ofCoords, wCoord_ofCoords, norm_phase hz,
      Real.sq_sqrt (by positivity), one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 h

theorem norm_fibreFun (φ : ℂ → ℂ) (x : S3) :
    fibreFun φ (x : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  unfold fibreFun
  split_ifs with h
  · exact x.2
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_ofCoords_phase h, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀]
    positivity

/-- The map of the 3-sphere that applies `φ` to the disc coordinate. -/
def fibreMap (φ : ℂ → ℂ) (x : S3) : S3 :=
  ⟨fibreFun φ x, norm_fibreFun φ x⟩

theorem coe_fibreMap (φ : ℂ → ℂ) (x : S3) :
    (fibreMap φ x : EuclideanSpace ℝ (Fin 4)) = fibreFun φ x := rfl

theorem zCoord_tubeMap_ne_zero (p : ℝ × ℂ) : zCoord (tubeFun 0 p) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_zCoord_tubeFun]
  exact (inv_pos.2 (rho_pos p)).ne'

theorem wCoord_div_norm_zCoord_tubeFun (p : ℝ × ℂ) :
    wCoord (tubeFun 0 p) / (‖zCoord (tubeFun 0 p)‖ : ℂ) = p.2 := by
  rw [norm_zCoord_tubeFun, wCoord_tubeFun, twist_zero]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (inv_pos.2 (rho_pos p)).ne')

/-- In the standard tube of the great circle the map applies `φ` to the disc coordinate. -/
theorem fibreMap_tubeMap (φ : ℂ → ℂ) (p : ℝ × ℂ) :
    fibreMap φ (tubeMap 0 p) = tubeMap 0 (p.1, φ p.2) := by
  apply Subtype.ext
  rw [coe_fibreMap, coe_tubeMap, coe_tubeMap, fibreFun, if_neg (zCoord_tubeMap_ne_zero p),
    wCoord_div_norm_zCoord_tubeFun, zCoord_tubeFun, phase_real_mul (inv_pos.2 (rho_pos p))]
  ext i
  fin_cases i <;>
    simp [tubeFun, rho, ofCoords, phase, Knot.SphereTube.twist,
      Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A point of the 3-sphere with `z ≠ 0` lies on the standard tube of the great circle. -/
theorem tubeMap_arg_div {x : S3} (hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    tubeMap 0 (Complex.arg (zCoord (x : EuclideanSpace ℝ (Fin 4))),
      wCoord (x : EuclideanSpace ℝ (Fin 4)) /
        (‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ)) = x := by
  apply Subtype.ext
  rw [coe_tubeMap]
  set z := zCoord (x : EuclideanSpace ℝ (Fin 4)) with hzdef
  set w := wCoord (x : EuclideanSpace ℝ (Fin 4)) with hwdef
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hρ : (rho (Complex.arg z, w / (‖z‖ : ℂ)))⁻¹ = ‖z‖ := by
    have h1 : rho (Complex.arg z, w / (‖z‖ : ℂ)) ^ 2 = (‖z‖⁻¹) ^ 2 := by
      rw [rho_sq]
      simp only [norm_div, Complex.norm_real, norm_norm]
      field_simp
      exact norm_sq_coords x
    rw [(sq_eq_sq₀ (rho_pos _).le (inv_pos.2 hn).le).1 h1, inv_inv]
  rw [← ofCoords_zCoord_wCoord (tubeFun 0 _), zCoord_tubeFun, wCoord_tubeFun, twist_zero, hρ]
  rw [Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne'),
    hzdef, hwdef, ofCoords_zCoord_wCoord]

theorem fibreMap_of_zCoord_eq_zero (φ : ℂ → ℂ) {x : S3}
    (hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) = 0) : fibreMap φ x = x :=
  Subtype.ext (if_pos hz)

/-- The map keeps the points whose disc coordinate `φ` keeps. -/
theorem fibreMap_eq_self {φ : ℂ → ℂ} {R : ℝ} (hφ : ∀ b, R ≤ ‖b‖ → φ b = b) {x : S3}
    (hx : R * ‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖) :
    fibreMap φ x = x := by
  by_cases hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) = 0
  · exact fibreMap_of_zCoord_eq_zero φ hz
  · have h := tubeMap_arg_div hz
    have hb : R ≤ ‖wCoord (x : EuclideanSpace ℝ (Fin 4)) /
        (‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, norm_norm, le_div_iff₀ (norm_pos_iff.2 hz)]
      exact hx
    rw [← h, fibreMap_tubeMap]
    exact congrArg (fun b => tubeMap 0 (_, b)) (hφ _ hb)

theorem contMDiff_fibreMap {φ : ℂ → ℂ} (hd : ContDiff ℝ ∞ φ) {R : ℝ}
    (hφ : ∀ b, R ≤ ‖b‖ → φ b = b) : ContMDiff (𝓡 3) (𝓡 3) ∞ (fibreMap φ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere (fun x => ?_) (norm_fibreFun φ)
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4))) := contMDiff_coe_sphere (n := 3) (m := ∞)
  by_cases hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) = 0
  · have hw : 0 < ‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ := by
      have h := norm_sq_coords x
      rw [hz, norm_zero] at h
      nlinarith [norm_nonneg (wCoord (x : EuclideanSpace ℝ (Fin 4)))]
    have hcz : Continuous fun y : S3 => R * ‖zCoord (y : EuclideanSpace ℝ (Fin 4))‖ :=
      continuous_const.mul (contDiff_zCoord.continuous.comp continuous_subtype_val).norm
    have hcw : Continuous fun y : S3 => ‖wCoord (y : EuclideanSpace ℝ (Fin 4))‖ :=
      (contDiff_wCoord.continuous.comp continuous_subtype_val).norm
    have hev : (fun y : S3 => fibreFun φ (y : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 x]
        fun y : S3 => (y : EuclideanSpace ℝ (Fin 4)) := by
      filter_upwards [(isOpen_lt hcz hcw).mem_nhds (show R * _ < _ by
        rw [hz, norm_zero, mul_zero]
        exact hw)] with y hy
      exact congrArg Subtype.val (fibreMap_eq_self hφ (le_of_lt hy))
    exact hι.contMDiffAt.congr_of_eventuallyEq hev
  · refine ContMDiffAt.comp (g := fibreFun φ) x ?_ hι.contMDiffAt
    refine ContDiffAt.contMDiffAt ?_
    set v₀ := (x : EuclideanSpace ℝ (Fin 4))
    have hne : ∀ᶠ v in 𝓝 v₀, zCoord v ≠ 0 :=
      contDiff_zCoord.continuous.continuousAt.eventually_ne hz
    have hn : ContDiffAt ℝ ∞ (fun v => ((‖zCoord v‖ : ℝ) : ℂ)) v₀ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v₀
        ((contDiffAt_norm ℝ hz).comp v₀ contDiff_zCoord.contDiffAt)
    have hb : ContDiffAt ℝ ∞ (fun v => φ (wCoord v / (‖zCoord v‖ : ℂ))) v₀ := by
      refine hd.contDiffAt.comp v₀ ?_
      simp only [div_eq_mul_inv]
      exact contDiff_wCoord.contDiffAt.mul
        (hn.inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))
    have hsq : ContDiffAt ℝ ∞
        (fun v => (Real.sqrt (1 + ‖φ (wCoord v / (‖zCoord v‖ : ℂ))‖ ^ 2))⁻¹) v₀ :=
      ((contDiffAt_const.add ((contDiff_norm_sq ℝ).contDiffAt.comp v₀ hb)).sqrt
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').inv
        (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'
    have hvec : ContDiffAt ℝ ∞
        (fun v => ofCoords (phase (zCoord v)) (φ (wCoord v / (‖zCoord v‖ : ℂ)))) v₀ := by
      have hp : ContDiffAt ℝ ∞ (fun v => phase (zCoord v)) v₀ :=
        (contDiffAt_phase hz).comp v₀ contDiff_zCoord.contDiffAt
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · exact Complex.reCLM.contDiff.contDiffAt.comp v₀ hp
      · exact Complex.imCLM.contDiff.contDiffAt.comp v₀ hp
      · exact Complex.reCLM.contDiff.contDiffAt.comp v₀ hb
      · exact Complex.imCLM.contDiff.contDiffAt.comp v₀ hb
    refine (hsq.smul hvec).congr_of_eventuallyEq ?_
    filter_upwards [hne] with v hv
    exact if_neg hv

/-- A diffeomorphism of the plane which is the identity far from the origin, applied to the disc
coordinate: a diffeomorphism of the 3-sphere. -/
def fibreDiffeo (φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (R : ℝ) (hφ : ∀ b, R ≤ ‖b‖ → φ b = b) :
    S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun := fibreMap φ
  invFun := fibreMap φ.symm
  left_inv x := by
    by_cases hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) = 0
    · rw [fibreMap_of_zCoord_eq_zero φ hz, fibreMap_of_zCoord_eq_zero φ.symm hz]
    · rw [← tubeMap_arg_div hz, fibreMap_tubeMap, fibreMap_tubeMap, φ.symm_apply_apply]
  right_inv x := by
    by_cases hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) = 0
    · rw [fibreMap_of_zCoord_eq_zero φ.symm hz, fibreMap_of_zCoord_eq_zero φ hz]
    · rw [← tubeMap_arg_div hz, fibreMap_tubeMap, fibreMap_tubeMap, φ.apply_symm_apply]
  contMDiff_toFun := contMDiff_fibreMap φ.contDiff hφ
  contMDiff_invFun := contMDiff_fibreMap φ.symm.contDiff fun b hb => by
    conv_lhs => rw [← hφ b hb]
    exact φ.symm_apply_apply b

/-- Such a diffeomorphism of the 3-sphere preserves orientation. -/
theorem preserves_fibreDiffeo (φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (R : ℝ)
    (hφ : ∀ b, R ≤ ‖b‖ → φ b = b) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (fibreDiffeo φ R hφ) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hpre : IsPreconnected (univ : Set S3) := by
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact isPreconnected_univ
  let x₀ : S3 := ⟨ofCoords 0 1, by
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    simp [norm_sq_eq, zCoord_ofCoords, wCoord_ofCoords]⟩
  have hcz : Continuous fun y : S3 => R * ‖zCoord (y : EuclideanSpace ℝ (Fin 4))‖ :=
    continuous_const.mul (contDiff_zCoord.continuous.comp continuous_subtype_val).norm
  have hcw : Continuous fun y : S3 => ‖wCoord (y : EuclideanSpace ℝ (Fin 4))‖ :=
    (contDiff_wCoord.continuous.comp continuous_subtype_val).norm
  have hev : (id : S3 → S3) =ᶠ[𝓝 x₀] fibreDiffeo φ R hφ := by
    filter_upwards [(isOpen_lt hcz hcw).mem_nhds (show R * _ < _ by
      simp [x₀, zCoord_ofCoords, wCoord_ofCoords])] with y hy
    exact (fibreMap_eq_self hφ (le_of_lt hy)).symm
  intro y
  exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := (∞ : WithTop ℕ∞)) (by simp) hpre
    (fun x _ => (fibreDiffeo φ R hφ).isLocalDiffeomorph x) (mem_univ x₀)
    ((Manifold.Orientation.preservesAt_id _ x₀).congr_of_eventuallyEq hev) (mem_univ y)

namespace Keychain

/-! ### The shear -/

/-- A bump of the line, `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def lineBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The perturbation of the shear at the scale `δ`:
`a + i b ↦ - i a² / 2`, cut off outside the square of side `4 δ`. -/
def shearPerturb (δ : ℝ) (b : ℂ) : ℂ :=
  ((-(b.re ^ 2 / 2) * (lineBump (b.re / δ) * lineBump (b.im / δ)) : ℝ) : ℂ) * Complex.I

theorem contDiff_shearPerturb (δ : ℝ) : ContDiff ℝ ∞ (shearPerturb δ) := by
  have hre : ContDiff ℝ ∞ fun b : ℂ => b.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun b : ℂ => b.im := Complex.imCLM.contDiff
  exact (Complex.ofRealCLM.contDiff.comp (((hre.pow 2).div_const 2).neg.mul
    ((lineBump.contDiff.comp (hre.div_const δ)).mul
      (lineBump.contDiff.comp (him.div_const δ))))).mul contDiff_const

theorem shearPerturb_eq_zero {δ : ℝ} (hδ : 0 < δ) {b : ℂ} (hb : 4 * δ ≤ ‖b‖) :
    shearPerturb δ b = 0 := by
  have h := Complex.norm_le_abs_re_add_abs_im b
  have hz : lineBump (b.re / δ) = 0 ∨ lineBump (b.im / δ) = 0 := by
    by_cases h1 : 2 * δ ≤ |b.re|
    · refine Or.inl (lineBump.zero_of_le_dist ?_)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
      exact h1
    · refine Or.inr (lineBump.zero_of_le_dist ?_)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
      show 2 * δ ≤ |b.im|
      linarith [not_le.1 h1]
  rcases hz with h0 | h0 <;> simp [shearPerturb, h0]

/-- The perturbation at the scale `δ` is the one at the scale `1`, scaled. -/
theorem shearPerturb_eq_scale {δ : ℝ} (hδ : 0 < δ) (b : ℂ) :
    shearPerturb δ b = (δ ^ 2 : ℝ) • shearPerturb 1 (δ⁻¹ • b) := by
  simp only [shearPerturb, Complex.real_smul, ← Complex.ofReal_mul, ← mul_assoc]
  congr 2
  simp
  field_simp

/-- There is a scale at which the perturbation is contracting. -/
theorem exists_shearScale :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ LipschitzWith (1 / 2) (shearPerturb δ) := by
  have hsupp : HasCompactSupport (shearPerturb 1) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 4) fun b hb => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hb (shearPerturb_eq_zero one_pos (by linarith [not_le.1 h]))
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp
    (contDiff_shearPerturb 1) (by simp)
  set δ : ℝ := min (1 / 16) (1 / (2 * (K : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ, min_le_left _ _, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, shearPerturb_eq_scale hδ x, shearPerturb_eq_scale hδ y,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg δ)]
  have h := hK.dist_le_mul (δ⁻¹ • x) (δ⁻¹ • y)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, norm_inv,
    Real.norm_of_nonneg hδ.le] at h
  have hK2 : δ * K ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (K : ℝ) + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  calc δ ^ 2 * ‖shearPerturb 1 (δ⁻¹ • x) - shearPerturb 1 (δ⁻¹ • y)‖
      ≤ δ ^ 2 * (K * (δ⁻¹ * ‖x - y‖)) := mul_le_mul_of_nonneg_left h (sq_nonneg δ)
    _ = δ * K * ‖x - y‖ := by field_simp
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖ := by
      push_cast
      exact mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)

/-- The scale of the shear. -/
def shearScale : ℝ := exists_shearScale.choose

theorem shearScale_pos : 0 < shearScale := exists_shearScale.choose_spec.1

theorem shearScale_le : shearScale ≤ 1 / 16 := exists_shearScale.choose_spec.2.1

theorem lipschitzWith_shearPerturb : LipschitzWith (1 / 2) (shearPerturb shearScale) :=
  exists_shearScale.choose_spec.2.2

/-- The shear of the disc coordinate. -/
def discShear : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  SmoothPerturbation.diffeomorph (shearPerturb shearScale) lipschitzWith_shearPerturb
    (by norm_num) (contDiff_shearPerturb _)

theorem discShear_of_le_norm {b : ℂ} (hb : 1 / 4 ≤ ‖b‖) : discShear b = b := by
  have h : 4 * shearScale ≤ ‖b‖ := by linarith [shearScale_le]
  simp [discShear, shearPerturb_eq_zero shearScale_pos h]

/-- The shear straightens the parabola `c + i c² / 2` near the origin. -/
theorem discShear_parabola {c : ℝ} (hc : |c| ≤ shearScale) :
    discShear ((c : ℂ) + ((c ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = c := by
  have hδ := shearScale_pos
  have hre : ((c : ℂ) + ((c ^ 2 / 2 : ℝ) : ℂ) * Complex.I).re = c := by
    simp [sq]
  have him : ((c : ℂ) + ((c ^ 2 / 2 : ℝ) : ℂ) * Complex.I).im = c ^ 2 / 2 := by simp [sq]
  have h1 : lineBump (c / shearScale) = 1 := by
    refine lineBump.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hδ]
    exact (div_le_one hδ).2 hc
  have h2 : lineBump (c ^ 2 / 2 / shearScale) = 1 := by
    refine lineBump.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hδ,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ c ^ 2 / 2)]
    refine (div_le_one hδ).2 ?_
    have := shearScale_le
    nlinarith [abs_nonneg c, sq_abs c]
  rw [discShear, SmoothPerturbation.diffeomorph_apply, shearPerturb, hre, him, h1, h2]
  push_cast
  ring

/-- The diffeomorphism from the reading of space to the straightened great-circle coordinates:
the round similarity followed by the shear of the disc coordinate. -/
def straighten : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  roundSimilarity.trans (fibreDiffeo discShear (1 / 4) fun _ => discShear_of_le_norm)

theorem preserves_straighten :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) straighten :=
  Manifold.Orientation.Preserves.diffeomorph_trans preserves_roundSimilarity
    (preserves_fibreDiffeo _ _ _)

/-- Far from the great circle the diffeomorphism is the round similarity. -/
theorem straighten_eq_roundSimilarity {y : S3}
    (hy : ‖zCoord (roundSimilarity y : EuclideanSpace ℝ (Fin 4))‖ ≤
      4 * ‖wCoord (roundSimilarity y : EuclideanSpace ℝ (Fin 4))‖) :
    straighten y = roundSimilarity y :=
  fibreMap_eq_self (fun _ => discShear_of_le_norm) (by
    show 1 / 4 * ‖zCoord (roundSimilarity y : EuclideanSpace ℝ (Fin 4))‖ ≤
      ‖wCoord (roundSimilarity y : EuclideanSpace ℝ (Fin 4))‖
    linarith)

/-- The point above the round circle at the height `c / 4`, in great-circle coordinates. -/
theorem roundSimilarity_sphereChart_above (s c : ℝ) :
    roundSimilarity (sphereChart (roundStrand s + (c / 4) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) =
      tubeMap 0 (2 * Real.pi * s, (c : ℂ) + ((c ^ 2 / 2 : ℝ) : ℂ) * Complex.I) := by
  set θ := 2 * Real.pi * s with hθ
  set b : ℂ := (c : ℂ) + ((c ^ 2 / 2 : ℝ) : ℂ) * Complex.I with hb
  have hre : b.re = c := by simp [hb, sq]
  have him : b.im = c ^ 2 / 2 := by simp [hb, sq]
  have hρ : rho (θ, b) = 1 + c ^ 2 / 2 := by
    refine (sq_eq_sq₀ (rho_pos _).le (by positivity)).1 ?_
    rw [rho_sq, Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hn : ‖roundScale (roundStrand s + (c / 4) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))‖ ^ 2 =
      1 + c ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three, roundScale, Skein.ofCoords3_apply]
    simp [roundStrand]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * s)]
  have hp : (0 : ℝ) < 1 + c ^ 2 / 2 := by positivity
  apply Subtype.ext
  rw [sphereChart, roundSimilarity_stereoInv, coe_tubeMap, roundChart, Knot.stereoInv_apply, hn]
  ext i
  fin_cases i <;>
    simp [roundScale, Skein.ofCoords3_apply, roundStrand, tubeFun, hρ, twist_zero, hre, him,
      ← hθ] <;>
    field_simp <;> ring

theorem straighten_sphereChart_above {c : ℝ} (hc : |c| ≤ shearScale) (s : ℝ) :
    straighten (sphereChart (roundStrand s + (c / 4) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) =
      tubeMap 0 (2 * Real.pi * s, (c : ℂ)) := by
  show fibreMap discShear (roundSimilarity _) = _
  rw [roundSimilarity_sphereChart_above, fibreMap_tubeMap]
  simp only [discShear_parabola hc]

theorem straighten_roundLink (i : Fin 1) (t : ℝ) :
    straighten (roundLink i t) = tubeMap 0 (t, 0) := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have h := straighten_sphereChart_above (c := 0) (by simpa using shearScale_pos.le)
    (t / (2 * Real.pi))
  rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at h
  rw [roundLink_apply]
  simpa using h

/-- The diffeomorphism carries the complement of the round link to that of the great circle. -/
theorem straighten_mem_complement_iff {y : S3} :
    straighten y ∈ greatCircle.complement ↔ y ∈ roundLink.complement := by
  simp only [Knot.Link.mem_complement]
  constructor
  · intro h i t he
    exact h 0 t ((congrArg straighten he).symm.trans (straighten_roundLink i t)).symm
  · intro h i t he
    refine h 0 t (straighten.injective ?_)
    show straighten _ = straighten _
    rw [straighten_roundLink]
    exact he

/-- The diffeomorphism as a homeomorphism of the complements. -/
def straightenComplement : roundLink.complement ≃ₜ greatCircle.complement :=
  straighten.toHomeomorph.subtype fun _ => straighten_mem_complement_iff.symm

/-! ### The tube -/

/-- The tube of the round link: the standard tube of the great circle with the discs scaled, read
back by `straighten`. -/
def tube : Knot.Tube roundLink where
  toFun := (((Knot.SphereTube.tube 0).scale shearScale shearScale_pos.ne').mapDiffeo
    straighten.symm).toFun
  contMDiff' := (((Knot.SphereTube.tube 0).scale shearScale shearScale_pos.ne').mapDiffeo
    straighten.symm).contMDiff'
  periodic' := (((Knot.SphereTube.tube 0).scale shearScale shearScale_pos.ne').mapDiffeo
    straighten.symm).periodic'
  mfderiv_injective' := (((Knot.SphereTube.tube 0).scale shearScale
    shearScale_pos.ne').mapDiffeo straighten.symm).mfderiv_injective'
  injective' := (((Knot.SphereTube.tube 0).scale shearScale shearScale_pos.ne').mapDiffeo
    straighten.symm).injective'
  core' i t := by
    show straighten.symm (tubeMap 0 (t, (shearScale : ℂ) * 0)) = roundLink i t
    rw [mul_zero, ← straighten_roundLink i t]
    exact straighten.symm_apply_apply _

theorem tube_apply (i : Fin 1) (p : ℝ × ℂ) :
    tube i p = straighten.symm (tubeMap 0 (p.1, (shearScale : ℂ) * p.2)) := rfl

theorem straighten_tube (i : Fin 1) (p : ℝ × ℂ) :
    straighten (tube i p) = tubeMap 0 (p.1, (shearScale : ℂ) * p.2) := by
  rw [tube_apply, straighten.apply_symm_apply]

theorem preservesOrientation_tube :
    tube.PreservesOrientation (Manifold.sphereOrientation 3) := fun i p => by
  have hd := Knot.Tube.discScale_apply shearScale shearScale_pos.ne'
  have hfun : (fun q : ℝ × ℂ => tube i q) = straighten.symm ∘
      (Knot.SphereTube.tube 0 i) ∘ Knot.Tube.discScale shearScale shearScale_pos.ne' := by
    funext q
    rw [Function.comp_apply, Function.comp_apply, hd]
    rfl
  have hdm : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (Knot.Tube.discScale shearScale shearScale_pos.ne') p :=
    (Knot.Tube.discScale shearScale shearScale_pos.ne').differentiableAt.mdifferentiableAt
  have htm : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Knot.SphereTube.tube 0 i) q := fun q =>
    ((Knot.SphereTube.tube 0).contMDiff_self i).mdifferentiableAt (by simp)
  show (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
    (Manifold.sphereOrientation 3) (fun q => tube i q) p
  rw [hfun]
  exact Manifold.Orientation.PreservesAt.comp (preserves_straighten.diffeomorph_symm _)
    (Manifold.Orientation.PreservesAt.comp
      (Knot.SphereTube.preserves_sphereOrientation 0 i _)
      (Manifold3.preservesAt_discScale shearScale_pos p) (htm _) hdm)
    (straighten.symm.mdifferentiable (by simp) _) ((htm _).comp p hdm)

/-- The segments from the core of the tube to its parallel are vertical. -/
theorem tube_ofReal {c : ℝ} (hc : |c| ≤ 1) (s : ℝ) :
    tube 0 (2 * Real.pi * s, (c : ℂ)) =
      sphereChart (roundStrand s + (c * (shearScale / 4)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
  have h : |shearScale * c| ≤ shearScale := by
    rw [abs_mul, abs_of_pos shearScale_pos]
    exact mul_le_of_le_one_right shearScale_pos.le hc
  apply straighten.injective
  show straighten _ = straighten _
  rw [straighten_tube, show c * (shearScale / 4) = shearScale * c / 4 by ring,
    straighten_sphereChart_above h, Complex.ofReal_mul]

/-- An annulus over the round circle with vertical framing is the annulus of the tube. -/
theorem isAnnulusOf_tube {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.MonoidalCategory C] [CategoryTheory.RightRigidCategory C]
    {A B : Boundary C} {Λ : Diagram A B} {ρ : Fin Λ.graph.ribbons}
    (hs : ∀ s, Λ.strand ρ s = roundStrand s)
    (hν : ∀ s, Λ.framing ρ s = ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :
    IsAnnulusOf (fun x => tube 0 x) Λ ρ := by
  refine ⟨shearScale / 4, by linarith [shearScale_pos], fun s c hc => ?_⟩
  show _ = tube 0 _
  rw [hs, hν, tube_ofReal (abs_le.2 ⟨by linarith [hc.1], hc.2⟩)]

/-- The last two coordinates of the points at a given height above the round circle, read by the
round chart, are constant. -/
theorem roundChart_above_coord (ε s : ℝ) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    (roundChart (roundStrand s + ε • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 4)) i =
      (roundChart (roundStrand 0 + ε • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 4)) i := by
  have hn : ∀ t, ‖roundScale (roundStrand t + ε • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))‖ ^ 2 =
      1 + (4 * ε) ^ 2 := fun t => by
    rw [Knot.norm_sq_eq_sum_three, roundScale, Skein.ofCoords3_apply]
    simp [roundStrand]
  rw [roundChart, roundChart, Knot.stereoInv_apply, Knot.stereoInv_apply, hn, hn]
  rcases hi with rfl | rfl <;> simp [roundScale, Skein.ofCoords3_apply, roundStrand]

/-- The parallel of the tube, as a loop of the complement of the round link. -/
def parallelLoop : Path
    (⟨tube 0 (0, 1), tube.mem_complement 0 0 one_ne_zero⟩ : roundLink.complement)
    ⟨tube 0 (0, 1), tube.mem_complement 0 0 one_ne_zero⟩ where
  toFun t := ⟨tube 0 (2 * Real.pi * t, 1), tube.mem_complement 0 _ one_ne_zero⟩
  continuous_toFun :=
    Continuous.subtype_mk ((tube.contMDiff 0).continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    simp
  target' := by
    apply Subtype.ext
    have h := tube.periodic 0 0 1
    simpa using h

/-- The tube is zero-framed: the core and the parallel have linking number zero. -/
theorem sphereLinkingNumber_corePair_tube :
    (tube.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_sphereChart_eq_roundChart
  set y : roundLink.complement := ⟨tube 0 (0, 1), tube.mem_complement 0 0 one_ne_zero⟩
  have hpt : ∀ t : I, ((roundComplMap ψ hψ (parallelLoop t) : ↥(Sphere3.greatCircleᶜ)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      roundChart (roundStrand t +
        ((1 : ℝ) * (shearScale / 4)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
    intro t
    show ψ (tube 0 (2 * Real.pi * t, 1)) = _
    rw [← Complex.ofReal_one, tube_ofReal (by simp), hψ]
  have hy : ∀ i : Fin 4, (i = 2 ∨ i = 3) → ∀ t : I,
      ((roundComplMap ψ hψ (parallelLoop t) : ↥(Sphere3.greatCircleᶜ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 i =
      ((roundComplMap ψ hψ y : ↥(Sphere3.greatCircleᶜ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 i := by
    intro i hi t
    have h0 := hpt 0
    rw [parallelLoop.source] at h0
    rw [hpt, h0, roundChart_above_coord _ _ i hi]
    rfl
  have hw : roundWinding ψ hψ y
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk parallelLoop)) = 1 := by
    rw [roundWinding_mk]
    exact Sphere3.groupEquivOfEq_of_forall_coord_eq rfl _ (hy 2 (Or.inl rfl)) (hy 3 (Or.inr rfl))
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk parallelLoop) = 1 :=
    roundWinding_injective ψ hψ y (by rw [hw, map_one])
  let Φ : roundLink.complement ≃ₜ ↥(Set.range (roundLink 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range roundLink)
  refine (tube.abelianization_parallel_eq_one_iff 0 (parallelLoop.map Φ.continuous)
    (fun s => rfl)).1 ?_
  have h2 : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (parallelLoop.map Φ.continuous)) =
      FundamentalGroup.map (Φ : C(roundLink.complement, ↥(Set.range (roundLink 0))ᶜ)) y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk parallelLoop)) := rfl
  rw [h2, h1, map_one, map_one]

end Keychain

end CGP

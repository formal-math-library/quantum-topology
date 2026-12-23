/-
The hyperbolic torus with one puncture and its cusps.
-/
import Canon.FareySet.SurfaceSymmetry
import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.FareySet.Horoballs
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.SymmetricProduct.Atlas
import Canon.Lemmas.Topology.LocalDegree
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Topology.Covering.Quotient

/-!
# The hyperbolic torus with one puncture

The rational numbers and infinity are the cusps of the upper half plane, with the horoballs as
neighbourhoods.  Drawn in the disc, the half plane runs into points of the circle along its cusps,
in their cyclic order.  So for every Riemann surface that the half plane covers holomorphically this
order is counterclockwise for the orientation of the surface; one example is the torus with one
puncture, the quotient of the half plane by the commutator subgroup of the modular group.

## Main definition

* `FareySet.Modular.Torus`: the torus with one puncture, a Riemann surface.

## Main results

* `FareySet.Modular.inducesOrientation_horoballs`: the cyclic order of the cusps.
* `FareySet.Modular.inducesOrientation_torus`: the torus with one puncture.
-/

open Filter Topology UpperHalfPlane Module
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace FareySet.Modular

/-! ### The cusps in the half plane -/

/-- The real angle of a cusp on the circle. -/
def angle (c : Cusp) : ℝ :=
  WithTop.recTopCoe (C := fun _ : WithTop ℚ => ℝ) π (fun r : ℚ => 2 * Real.arctan r) c

/-- The angle of a rational cusp. -/
theorem angle_ofRat (r : ℚ) : angle (ofRat r) = 2 * Real.arctan r := rfl

/-- The angle of the cusp at infinity. -/
theorem angle_infty : angle infty = π := rfl

/-- Two angles differ by less than a full turn. -/
theorem abs_angle_sub_lt (c d : Cusp) : |angle c - angle d| < 2 * π := by
  have h : ∀ c, -π < angle c ∧ angle c ≤ π := fun c => by
    induction c using cusp_cases with
    | hp => exact ⟨by linarith [angle_infty, Real.pi_pos], angle_infty.le⟩
    | hv r =>
      rw [angle_ofRat]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r]
  rw [abs_lt]
  constructor <;> linarith [(h c).1, (h c).2, (h d).1, (h d).2]

/-- The angles follow the order of the cusps. -/
theorem strictMono_angle : StrictMono angle := by
  intro a b hab
  induction a using cusp_cases with
  | hp => exact absurd hab (not_infty_lt _)
  | hv r =>
    induction b using cusp_cases with
    | hp =>
      rw [angle_ofRat, angle_infty]
      linarith [Real.arctan_lt_pi_div_two r]
    | hv s =>
      rw [angle_ofRat, angle_ofRat]
      have hrs : (r : ℝ) < s := Rat.cast_lt.2 (ofRat_lt_ofRat.1 hab)
      linarith [Real.arctan_strictMono hrs]

/-- The cusps follow each other as their angles do. -/
theorem sbtw_angle_iff (a b c : Cusp) :
    sbtw a b c ↔ sbtw (angle a : Real.Angle) (angle b : Real.Angle) (angle c : Real.Angle) := by
  rw [sbtw_coe_angle_iff_of_abs_sub_lt (abs_angle_sub_lt a b) (abs_angle_sub_lt b c)
    (abs_angle_sub_lt a c), sbtw_iff]
  simp only [strictMono_angle.lt_iff_lt]

/-- The point of the circle at an angle, given by the tangent of half the angle. -/
theorem toCircle_two_mul_arctan (t : ℝ) :
    (((2 * Real.arctan t : ℝ) : Real.Angle).toCircle : ℂ) =
      (1 + t * Complex.I) / (1 - t * Complex.I) := by
  set α := Real.arctan t with hα
  have hc : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.cos_arctan_pos t).ne'
  have ht : (t : ℂ) = Real.sin α / Real.cos α := by
    rw [← Complex.ofReal_div, ← Real.tan_eq_sin_div_cos, hα, Real.tan_arctan]
  have h1 : 1 + t * Complex.I = Complex.exp (α * Complex.I) / Real.cos α := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ht]
    field_simp
  have h2 : 1 - t * Complex.I = Complex.exp (-(α * Complex.I)) / Real.cos α := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, ht]
    field_simp
    ring
  rw [h1, h2, div_div_div_cancel_right₀ hc, ← Complex.exp_sub, Real.Angle.toCircle_coe,
    Circle.coe_exp]
  push_cast
  ring_nf

/-- The half plane drawn in the disc. -/
def toDisc (z : ℂ) : ℂ := (1 + Complex.I * z) / (1 - Complex.I * z)

/-- A bound for the denominator of the drawing. -/
theorem one_add_im_le (z : ℍ) : 1 + z.im ≤ ‖1 - Complex.I * (z : ℂ)‖ := by
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  simp

/-- The point of the circle of the cusp `a / b`. -/
theorem toCircle_angle (c : Cusp) : ((angle c : Real.Angle).toCircle : ℂ) =
    ((vec c).2 + (vec c).1 * Complex.I) / ((vec c).2 - (vec c).1 * Complex.I) := by
  induction c using cusp_cases with
  | hp =>
    rw [angle_infty, vec_infty, Real.Angle.toCircle_coe, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  | hv r =>
    have hr : ((r.den : ℤ) : ℂ) ≠ 0 := by simp
    rw [angle_ofRat, vec_ofRat, toCircle_two_mul_arctan, ← mul_div_mul_left _ _ hr]
    have h : ((r.den : ℤ) : ℂ) * ((r : ℝ) : ℂ) = (r.num : ℂ) := by
      rw [Complex.ofReal_ratCast]
      exact_mod_cast Rat.den_mul_eq_num r
    rw [mul_add, mul_sub, mul_one, ← mul_assoc, h]

/-- In a horoball of large height the drawing is close to the point of the cusp. -/
theorem norm_toDisc_sub_le (c : Cusp) (z : ℍ) :
    ‖toDisc z - (angle c : Real.Angle).toCircle‖ ≤ (√(height c z))⁻¹ := by
  have hD : 2 * √z.im ≤ ‖1 - Complex.I * (z : ℂ)‖ := le_trans
    (by nlinarith [sq_nonneg (√z.im - 1), Real.sq_sqrt z.im_pos.le]) (one_add_im_le z)
  have hy : 0 < √z.im := Real.sqrt_pos.2 z.im_pos
  have hN : 1 ≤ ‖((vec c).2 - (vec c).1 * Complex.I : ℂ)‖ := by
    induction c using cusp_cases with
    | hp => simp [vec_infty]
    | hv r =>
      refine le_trans ?_ (Complex.re_le_norm _)
      simpa [vec_ofRat] using Nat.one_le_of_lt r.pos
  have hD0 : 1 - Complex.I * (z : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
  have hN0 : ((vec c).2 - (vec c).1 * Complex.I : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : toDisc z - (angle c : Real.Angle).toCircle = 2 * Complex.I *
      ((vec c).2 * (z : ℂ) - (vec c).1) /
        ((1 - Complex.I * z) * ((vec c).2 - (vec c).1 * Complex.I)) := by
    rw [toCircle_angle, toDisc, div_sub_div _ _ hD0 hN0]
    congr 1
    ring
  rw [e, height, Real.sqrt_div z.im_pos.le, Real.sqrt_sq (norm_nonneg _), inv_div, norm_div,
    norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one,
    div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) hy]
  calc 2 * ‖(vec c).2 * (z : ℂ) - (vec c).1‖ * √z.im =
        ‖(vec c).2 * (z : ℂ) - (vec c).1‖ * (2 * √z.im) := by ring
    _ ≤ ‖(vec c).2 * (z : ℂ) - (vec c).1‖ * (‖1 - Complex.I * (z : ℂ)‖ *
          ‖((vec c).2 - (vec c).1 * Complex.I : ℂ)‖) := by
      refine mul_le_mul_of_nonneg_left (hD.trans ?_) (norm_nonneg _)
      exact le_mul_of_one_le_right (norm_nonneg _) hN

/-- **Along a cusp the drawing runs into its point of the circle.** -/
theorem tendsto_toDisc (c : Cusp) : Tendsto (fun z : ℍ => toDisc z) (horoballs c)
    (𝓝 ((angle c : Real.Angle).toCircle : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (norm_toDisc_sub_le c) ?_
  exact (Real.tendsto_sqrt_atTop.comp tendsto_comap).inv_tendsto_atTop

/-- The drawing stays in the disc. -/
theorem norm_toDisc_lt_one (z : ℍ) : ‖toDisc z‖ < 1 := by
  have h := z.im_pos
  rw [toDisc, norm_div, div_lt_one (lt_of_lt_of_le (by linarith) (one_add_im_le z)),
    Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    coe_re, coe_im]
  nlinarith

/-- The drawing is injective. -/
theorem toDisc_injective : Function.Injective fun z : ℍ => toDisc z := by
  intro z w h
  have hz : 1 - Complex.I * (z : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith [one_add_im_le z, z.im_pos])
  have hw : 1 - Complex.I * (w : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith [one_add_im_le w, w.im_pos])
  refine UpperHalfPlane.ext ?_
  simp only [toDisc] at h
  rw [div_eq_div_iff hz hw] at h
  refine mul_left_cancel₀ (a := 2 * Complex.I) (by simp) ?_
  linear_combination h

/-- The derivative of the drawing. -/
theorem hasDerivAt_toDisc (z : ℍ) :
    HasDerivAt toDisc (2 * Complex.I / (1 - Complex.I * z) ^ 2) z := by
  have hz : 1 - Complex.I * (z : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith [one_add_im_le z, z.im_pos])
  have h1 : HasDerivAt (fun w : ℂ => 1 + Complex.I * w) Complex.I z := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul Complex.I).const_add 1
  have h2 : HasDerivAt (fun w : ℂ => 1 - Complex.I * w) (-Complex.I) z := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul Complex.I).const_sub 1
  exact (h1.div h2 hz).congr_deriv (by ring)

/-! ### Surfaces covered by the half plane -/

/-- The half plane carries the complex structure of an open part of the plane. -/
theorem isLocalDiffeomorphAt_ofComplex (z : ℍ) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω ofComplex (z : ℂ) := by
  let e : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ ℍ ω :=
    { toFun := ofComplex
      invFun := (↑)
      source := {w | 0 < w.im}
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun w _ => w.im_pos
      left_inv' := fun w hw => by rw [ofComplex_apply_of_im_pos hw]
      right_inv' := fun w _ => ofComplex_apply w
      open_source := isOpen_upperHalfPlaneSet
      open_target := isOpen_univ
      contMDiffOn_toFun := fun w hw => (contMDiffAt_ofComplex hw).contMDiffWithinAt
      contMDiffOn_invFun := contMDiff_coe.contMDiffOn }
  exact ⟨e, z.im_pos, fun w _ => rfl⟩

/-- **The cyclic order of the cusps of the half plane** is counterclockwise for the orientation of
every Riemann surface that the half plane covers holomorphically. -/
theorem inducesOrientation_horoballs {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℝ, ℂ) 1 S] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {p : ℍ → S} (hp : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) : InducesOrientation o p horoballs := by
  refine ⟨fun z => toDisc z, fun c => (angle c : Real.Angle), ?_, toDisc_injective,
    norm_toDisc_lt_one, tendsto_toDisc, sbtw_angle_iff, fun e => ⟨ofComplex, e, ofComplex_apply e,
      ?_, ?_, ?_⟩⟩
  · exact continuous_iff_continuousAt.2 fun z =>
      (hasDerivAt_toDisc z).continuousAt.comp continuous_coe.continuousAt
  · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds e.im_pos] with z hz
    exact (contMDiffAt_ofComplex (n := 1) hz).continuousAt
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ ofComplex) (e : ℂ) :=
      (isLocalDiffeomorphAt_ofComplex e).comp 𝓘(ℂ) _ (hp _)
    let L : ℂ ≃L[ℂ] ℂ := h1.mfderivToContinuousLinearEquiv (by simp)
    have h2 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ ofComplex) (e : ℂ)
        ((L : ℂ →L[ℂ] ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
      ⟨h2.1, HasFDerivWithinAt.restrictScalars (𝕜' := ℂ) ℝ h2.2⟩
    refine ⟨L.toLinearEquiv.restrictScalars ℝ, fun v => (DFunLike.congr_fun h3.mfderiv v).symm, ?_⟩
    refine (Manifold.Orientation.reindex_finCongr_self _ _).trans (Eq.trans ?_ (ho _).symm)
    have h4 : 0 < LinearMap.det ((L.toLinearEquiv.restrictScalars ℝ : ℂ ≃ₗ[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
      show 0 < LinearMap.det ((L : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)
      rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
      exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
    rw [Basis.orientation_reindex]
    exact (_root_.Orientation.map_eq_iff_det_pos _ (L.toLinearEquiv.restrictScalars ℝ : ℂ ≃ₗ[ℝ] ℂ)
      (by simp)).2 h4
  · have hU := isOpen_upperHalfPlaneSet.mem_nhds e.im_pos
    refine (isOrientationPreservingAt_of_hasFDerivAt
      ((hasDerivAt_toDisc e).hasFDerivAt.restrictScalars ℝ) ?_ ?_).congr ?_
    · filter_upwards [hU] with z hz
      exact (hasDerivAt_toDisc ⟨z, hz⟩).continuousAt
    · have hz : 1 - Complex.I * (e : ℂ) ≠ 0 :=
        norm_pos_iff.1 (by linarith [one_add_im_le e, e.im_pos])
      show 0 < LinearMap.det (LinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
        (2 * Complex.I / (1 - Complex.I * e) ^ 2)).toLinearMap)
      rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos,
        LinearMap.det_ring]
      simpa using hz
    · filter_upwards [hU] with z hz
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-! ### The torus with one puncture -/

/-- The commutator subgroup of the modular group acts freely on the half plane. -/
instance : IsCancelSMul torusGroup ℍ := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g z h => ?_
  obtain ⟨h3, h4⟩ := mem_torusGroup.1 g.2
  have hdet := (g : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  have h1 : (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = z := congrArg _ h
  rw [coe_specialLinearGroup_apply] at h1
  rw [div_eq_iff fun h0 => z.ne_zero (by rw [← h1, h0, div_zero])] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Complex.add_re, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, coe_re, coe_im, Complex.add_im, Complex.mul_im,
    zero_mul, sub_zero, add_zero] at hre him
  generalize hg : ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = A at *
  have hdet' : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hdet
  have e1 : (A 0 0 : ℝ) = 2 * A 1 0 * z.re + A 1 1 :=
    mul_right_cancel₀ z.im_pos.ne' (by linear_combination him)
  have e2 : (A 0 1 : ℝ) = -(A 1 0 * (z.re ^ 2 + z.im ^ 2)) := by
    linear_combination hre - z.re * e1
  have e3 : ((A 0 0 : ℝ) + A 1 1) ^ 2 = 4 - 4 * (A 1 0 * z.im) ^ 2 := by
    linear_combination (A 0 0 - A 1 1 + 2 * A 1 0 * z.re) * e1 + 4 * hdet' + 4 * A 1 0 * e2
  by_cases hc : A 1 0 = 0
  · rw [hc, Int.cast_zero, mul_zero, zero_mul, zero_add] at e1
    rw [hc, Int.cast_zero, zero_mul, neg_zero] at e2
    have e00 : A 0 0 = A 1 1 := Int.cast_injective e1
    have e01 : A 0 1 = 0 := Int.cast_eq_zero.1 e2
    rw [e00, e01, zero_mul, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨e11, -⟩ | ⟨e11, -⟩
    · exact Subtype.ext (eq_one_of_apply (by rw [hg, e00, e11]) (by rw [hg, e01]) (by rw [hg, hc])
        (by rw [hg, e11]))
    · rw [e00, e01, hc, e11] at h4
      exact absurd h4 (by decide)
  · have h5 : (A 0 0 + A 1 1) ^ 2 < 2 ^ 2 := by
      have h6 : 0 < ((A 1 0 : ℝ) * z.im) ^ 2 :=
        sq_pos_iff.2 (mul_ne_zero (Int.cast_ne_zero.2 hc) z.im_pos.ne')
      have h7 : ((A 0 0 : ℝ) + A 1 1) ^ 2 < 2 ^ 2 := by linarith
      exact_mod_cast h7
    obtain ⟨h6, h7⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h5 (by norm_num))
    obtain ⟨n0, n1⟩ := isAlternating_trace _ _ _ _ (hg ▸ det_intCast (g : SL(2, ℤ)) 4) h4
    have htr : A 0 0 + A 1 1 = -1 ∨ A 0 0 + A 1 1 = 0 ∨ A 0 0 + A 1 1 = 1 := by omega
    rcases htr with h | h | h
    · exact absurd h3 (not_isQuaternion_of_trace hdet h)
    · exact absurd (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) h) n0
    · exact absurd (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) h) n1

instance : ProperlyDiscontinuousSMul torusGroup ℍ where
  finite_disjoint_inter_image {K L} hK hL := by
    have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
    refine (h.preimage (f := fun g : torusGroup =>
      ⟨Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℤ)), ⟨_, rfl⟩⟩) ?_).subset ?_
    · exact fun g _ g' _ e => Subtype.ext (Matrix.SpecialLinearGroup.mapGL_injective
        (congrArg Subtype.val e))
    · exact fun g hg => hg

instance : ContinuousConstSMul torusGroup ℍ :=
  ⟨fun g => continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℤ)))⟩

/-- The torus with one puncture, as the quotient of the half plane by the commutator subgroup of
the modular group. -/
def Torus : Type := MulAction.orbitRel.Quotient torusGroup ℍ

instance : TopologicalSpace Torus :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient torusGroup ℍ))

/-- The universal cover of the torus with one puncture. -/
def torusProj (z : ℍ) : Torus := Quotient.mk _ z

/-- The half plane covers the torus with one puncture. -/
theorem isQuotientCoveringMap_torusProj : IsQuotientCoveringMap torusProj torusGroup :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

instance : ChartedSpace ℂ Torus :=
  isQuotientCoveringMap_torusProj.isCoveringMap.isLocalHomeomorph.chartedSpace
    isQuotientCoveringMap_torusProj.surjective

/-- The changes of coordinates of the quotient are holomorphic. -/
theorem hasContMDiffTransitions_torusProj : Manifold.HasContMDiffTransitions 𝓘(ℂ) ω torusProj :=
  fun x y e => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
      (isQuotientCoveringMap_torusProj.apply_eq_iff_mem_orbit.1 e.symm)
    exact ⟨fun z => g • z, (UpperHalfPlane.contMDiff_smul
      (g := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℤ))) (by simp)).contMDiffAt, hg,
      Eventually.of_forall fun z => isQuotientCoveringMap_torusProj.map_smul g⟩

instance : IsManifold 𝓘(ℂ) ω Torus :=
  Manifold.isManifold_chartedSpace _ _ hasContMDiffTransitions_torusProj

instance : IsManifold 𝓘(ℝ, ℂ) 1 Torus :=
  (IsManifold.real_of_complex Torus).of_le (by simp)

/-- **The torus with one puncture**: for its orientation as a Riemann surface the cyclic order of
the cusps of its universal cover, the rational numbers and infinity, is counterclockwise. -/
theorem inducesOrientation_torus {o : Manifold.Orientation 𝓘(ℝ, ℂ) Torus}
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) :
    InducesOrientation o torusProj horoballs :=
  inducesOrientation_horoballs ho
    (Manifold.isLocalDiffeomorph_chartedSpace _ _ hasContMDiffTransitions_torusProj)

end FareySet.Modular

end

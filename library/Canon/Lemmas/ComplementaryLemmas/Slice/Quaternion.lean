import Canon.Lemmas.ComplementaryLemmas.Slice.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# A twisted line in the group of quaternions

The tangent representation of the subgroup of the quaternions of norm one is the line with trivial
action. The curve `l ↦ exp(l + i ψ(l))`, for an odd function `ψ` that vanishes outside the open unit
interval, has all properties of a slice but one: it commutes with the subgroup at its ends only.
-/

open Complex Set
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace ComplementaryLemmas.SliceExample

/-- The subgroup of the quaternions of norm one. -/
def unitQuaternions : Subgroup ℍˣ where
  carrier := {u | ‖(u : ℍ)‖ = 1}
  mul_mem' {a b} ha hb := by
    rw [mem_ofPred_eq, Units.val_mul, norm_mul, ha, hb, one_mul]
  one_mem' := norm_one
  inv_mem' {a} ha := by
    rw [mem_ofPred_eq, Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

/-- A map to the group of quaternions is differentiable if it is so as a map to the quaternions. -/
theorem hasMFDerivAt_units {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℍˣ} {x : F}
    {f' : F →L[ℝ] ℍ} (h : HasFDerivAt (fun y => (f y : ℍ)) f' x) :
    HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℍ) f x f' :=
  ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.2 h.continuousAt,
    h.hasFDerivWithinAt (s := range 𝓘(ℝ, F))⟩

theorem hasFDerivAt_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℍˣ} {x : F}
    {f' : F →L[ℝ] ℍ} (h : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℍ) f x f') :
    HasFDerivAt (fun y => (f y : ℍ)) f' x :=
  HasFDerivWithinAt.hasFDerivAt (f := fun y => (f y : ℍ)) h.2
    (by rw [ModelWithCorners.range_eq_univ]; exact Filter.univ_mem)

/-- The real part of a quaternion. -/
def realPart : ℍ →L[ℝ] ℝ := innerSL ℝ 1

theorem realPart_apply (q : ℍ) : realPart q = q.re := by
  change inner ℝ (1 : ℍ) q = q.re
  rw [Quaternion.inner_def, one_mul, Quaternion.re_star]

/-- The exponential of a quaternion. -/
def quaternionExp (q : ℍ) : ℍˣ := Units.mk0 (NormedSpace.exp q) (norm_ne_zero_iff.1 (by
  rw [Quaternion.norm_exp, ← Real.exp_eq_exp_ℝ]
  exact norm_ne_zero_iff.2 (Real.exp_ne_zero _)))

theorem hasFDerivAt_quaternionExp (X : ℍ) :
    HasFDerivAt (fun t : ℝ => (quaternionExp (t • X) : ℍ))
      (ContinuousLinearMap.toSpanSingleton ℝ X) 0 := by
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h.hasFDerivAt

theorem quaternionExp_zero_smul (X : ℍ) : quaternionExp ((0 : ℝ) • X) = 1 :=
  Units.ext (by
    change NormedSpace.exp ((0 : ℝ) • X) = 1
    rw [zero_smul, NormedSpace.exp_zero])

theorem adjoint_quaternion (g : ℍˣ) (X : ℍ) :
    LieGroup.adjoint 𝓘(ℝ, ℍ) ℍˣ g X = (g : ℍ) * X * ((g⁻¹ : ℍˣ) : ℍ) := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) (fun h : ℍˣ => g * h * g⁻¹) 1 :=
    ((contMDiff_mul_left (I := 𝓘(ℝ, ℍ)) (n := ∞) (a := g)).mul contMDiff_const).mdifferentiable
      (by simp) 1
  have h0 := quaternionExp_zero_smul X
  have h := HasMFDerivAt.comp (f := fun t : ℝ => quaternionExp (t • X)) 0 (by
    rw [h0]; exact hc.hasMFDerivAt) (hasMFDerivAt_units (hasFDerivAt_quaternionExp X))
  have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ) ((fun h : ℍˣ => g * h * g⁻¹) ∘
      fun t : ℝ => quaternionExp (t • X)) 0 _ :=
    hasMFDerivAt_units (((hasFDerivAt_quaternionExp X).const_mul (g : ℍ)).mul_const'
      ((g⁻¹ : ℍˣ) : ℍ))
  have e : LieGroup.adjoint 𝓘(ℝ, ℍ) ℍˣ g ((1 : ℝ) • X) =
      (g : ℍ) * ((1 : ℝ) • X) * ((g⁻¹ : ℍˣ) : ℍ) :=
    congrArg (fun f : ℝ →L[ℝ] ℍ => f 1) (hasMFDerivAt_unique h h')
  rwa [one_smul] at e

theorem norm_quaternionExp {X : ℍ} (hX : X.re = 0) (t : ℝ) :
    ‖(quaternionExp (t • X) : ℍ)‖ = 1 := by
  change ‖NormedSpace.exp (t • X)‖ = 1
  rw [Quaternion.norm_exp, Quaternion.re_smul, hX, smul_zero, NormedSpace.exp_zero, norm_one]

/-- The real part of the velocity of a curve of quaternions of norm one vanishes at `1`. -/
theorem re_eq_zero_of_hasFDerivAt {γ : ℝ → ℍ} (hγ : ∀ t, ‖γ t‖ = 1) (h0 : γ 0 = 1) {X : ℍ}
    (h : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ X) 0) : X.re = 0 := by
  have h1 : HasDerivAt γ X 0 := h
  have h2 := HasDerivAt.norm_sq h1
  have h3 : (fun t => ‖γ t‖ ^ 2) = fun _ => 1 := funext fun t => by rw [hγ t, one_pow]
  rw [h3, h0] at h2
  have h4 := h2.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  rw [← realPart_apply]
  change inner ℝ (1 : ℍ) X = 0
  linarith

theorem re_conj (g : ℍˣ) (X : ℍ) : ((g : ℍ) * X * ((g⁻¹ : ℍˣ) : ℍ)).re = X.re := by
  have h : ∀ a b : ℍ, (a * b).re = (b * a).re := fun a b => by
    simp only [Quaternion.re_mul]
    ring
  rw [h, ← mul_assoc, Units.inv_mul, one_mul]

/-- The tangent representation of the quaternions of norm one: the line with trivial action. -/
def quaternionTangent :
    TangentRepresentation 𝓘(ℝ, ℍ) (1 : unitQuaternions →* (ℝ ≃ₗᵢ[ℝ] ℝ)) where
  proj := realPart
  surjective_proj x := ⟨(x : ℍ), (realPart_apply _).trans (Quaternion.re_coe x)⟩
  proj_eq_zero_iff X := by
    refine ⟨fun hX => ⟨fun t => quaternionExp (t • (X : ℍ)),
      norm_quaternionExp ((realPart_apply X).symm.trans hX), quaternionExp_zero_smul X,
      hasMFDerivAt_units (hasFDerivAt_quaternionExp X)⟩, ?_⟩
    rintro ⟨γ, hγ, h0, h⟩
    exact (realPart_apply X).trans
      (re_eq_zero_of_hasFDerivAt hγ (congrArg Units.val h0) (hasFDerivAt_val h))
  proj_adjoint h X := (congrArg realPart (adjoint_quaternion h X)).trans
    ((realPart_apply _).trans ((re_conj h X).trans (realPart_apply X).symm))

/-- The odd function `ψ(l) = l · t(1 - l²)`, where `t` is the smooth transition from `0` to `1`. It
vanishes for `|l| ≥ 1`. -/
def twist (l : ℝ) : ℝ := l * Real.smoothTransition (1 - l ^ 2)

theorem twist_neg (l : ℝ) : twist (-l) = -twist l := by
  rw [twist, twist, neg_sq, neg_mul]

theorem twist_of_ge {l : ℝ} (hl : 1 ≤ ‖l‖) : twist l = 0 := by
  have h : 1 ≤ l ^ 2 := (one_le_sq_iff_one_le_abs l).2 hl
  rw [twist, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem contDiff_twist : ContDiff ℝ ∞ twist :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

theorem twist_half_mem : twist (1 / 2) ∈ Ioo 0 1 := by
  have h1 := Real.smoothTransition.pos_of_pos (show (0 : ℝ) < 1 - (1 / 2) ^ 2 by norm_num)
  have h2 := Real.smoothTransition.le_one (1 - (1 / 2) ^ 2)
  exact ⟨by rw [twist]; positivity, by rw [twist]; linarith⟩

/-- The complex number `l + i ψ(l)`, for the odd function `ψ`. -/
def twistPath (l : ℝ) : ℂ := l + twist l * I

theorem twistPath_neg (l : ℝ) : twistPath (-l) = -twistPath l := by
  rw [twistPath, twistPath, twist_neg]
  push_cast
  ring

theorem hasDerivAt_twistPath (l : ℝ) :
    HasDerivAt twistPath (1 + ((deriv twist l : ℝ) : ℂ) * I) l :=
  (hasDerivAt_id l).ofReal_comp.add
    ((contDiff_twist.differentiable (by simp) l).hasDerivAt.ofReal_comp.mul_const I)

/-- The exponential of a complex number as a quaternion. -/
def complexExp (z : ℂ) : ℍˣ :=
  Units.map (Quaternion.ofComplex : ℂ →* ℍ) (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))

theorem coe_complexExp (z : ℂ) : (complexExp z : ℍ) = (Complex.exp z : ℍ) := rfl

theorem complexExp_add (z w : ℂ) : complexExp (z + w) = complexExp z * complexExp w :=
  Units.ext (by
    rw [Units.val_mul, coe_complexExp, coe_complexExp, coe_complexExp, Complex.exp_add,
      Quaternion.coeComplex_mul])

theorem complexExp_zero : complexExp 0 = 1 :=
  Units.ext (by rw [coe_complexExp, Complex.exp_zero, Quaternion.coeComplex_one, Units.val_one])

theorem complexExp_neg (z : ℂ) : complexExp (-z) = (complexExp z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← complexExp_add, neg_add_cancel, complexExp_zero])

theorem norm_complexExp (z : ℂ) : ‖(complexExp z : ℍ)‖ = Real.exp z.re := by
  have h : ∀ w : ℂ, ‖(w : ℍ)‖ = ‖w‖ := fun w => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
      ← Complex.normSq_eq_norm_sq, Quaternion.normSq_def', Complex.normSq_apply]
    simp [sq]
  rw [coe_complexExp, h, Complex.norm_exp]

/-- The embedding of the complex numbers in the quaternions. -/
def ofComplexCLM : ℂ →L[ℝ] ℍ := Quaternion.ofComplex.toLinearMap.toContinuousLinearMap

theorem hasMFDerivAt_complexExp (l : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ) (fun x => complexExp (twistPath x - twistPath l)) l
      (ofComplexCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ
        (1 + ((deriv twist l : ℝ) : ℂ) * I))) := by
  refine hasMFDerivAt_units ?_
  have h := ((hasDerivAt_twistPath l).sub_const (twistPath l)).cexp
  rw [sub_self, Complex.exp_zero, one_mul] at h
  exact ofComplexCLM.hasFDerivAt.comp l h.hasFDerivAt

theorem realPart_derivative (l v : ℝ) : realPart (ofComplexCLM.comp
    (ContinuousLinearMap.toSpanSingleton ℝ (1 + ((deriv twist l : ℝ) : ℂ) * I)) v) = v := by
  rw [realPart_apply]
  change ((v • (1 + ((deriv twist l : ℝ) : ℂ) * I) : ℂ) : ℍ).re = v
  rw [Quaternion.re_coeComplex]
  simp

/-- The curve `l ↦ exp(l + i ψ(l))`. -/
def twistedLine (l : ℝ) : ℍˣ := complexExp (twistPath l)

theorem twistPath_zero : twistPath 0 = 0 := by simp [twistPath, twist]

theorem twistedLine_zero : twistedLine 0 = 1 := by
  rw [twistedLine, twistPath_zero, complexExp_zero]

theorem twistedLine_neg (l : ℝ) : twistedLine (-l) = (twistedLine l)⁻¹ := by
  rw [twistedLine, twistedLine, twistPath_neg, complexExp_neg]

theorem contMDiff_twistedLine : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ) ∞ twistedLine := by
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  have h : ContDiff ℝ ∞ twistPath := (ofRealCLM.contDiff (n := ∞)).add
    ((ofRealCLM.contDiff.comp contDiff_twist).mul contDiff_const)
  exact (ofComplexCLM.contDiff.comp (Complex.contDiff_exp.comp h)).contMDiff

/-- Outside the open unit interval the curve is central. -/
theorem conj_twistedLine {l : ℝ} (hl : 1 ≤ ‖l‖) (g : ℍˣ) :
    g * twistedLine l * g⁻¹ = twistedLine l := by
  have h : (twistedLine l : ℍ) = ((Real.exp l : ℝ) : ℍ) := by
    rw [twistedLine, coe_complexExp, twistPath, twist_of_ge hl, ofReal_zero, zero_mul, add_zero,
      ← ofReal_exp, Quaternion.coeComplex_coe]
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, h]
  exact (Quaternion.coe_commutes _ _).symm

theorem realPart_mfderiv_twistedLine (v : ℝ) :
    realPart (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ) twistedLine 0 v) = v := by
  have e : (fun x => complexExp (twistPath x - twistPath 0)) = twistedLine := funext fun x => by
    rw [twistPath_zero, sub_zero, twistedLine]
  exact (congrArg (fun f : ℝ →L[ℝ] ℍ => realPart (f v))
    (e ▸ hasMFDerivAt_complexExp 0).mfderiv).trans (realPart_derivative 0 v)

theorem realPart_mfderivWithin_twistedLine {l : ℝ} (hl : ‖l‖ ≤ 1) (v : ℝ) :
    realPart (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ) (fun x => (twistedLine l)⁻¹ * twistedLine x)
      (Metric.closedBall 0 1) l v) = v := by
  have e : (fun x => (twistedLine l)⁻¹ * twistedLine x) =
      fun x => complexExp (twistPath x - twistPath l) := funext fun x => by
    rw [twistedLine, twistedLine, ← complexExp_neg, ← complexExp_add, neg_add_eq_sub]
  rw [e]
  exact (congrArg (fun f : ℝ →L[ℝ] ℍ => realPart (f v))
    ((hasMFDerivAt_complexExp l).hasMFDerivWithinAt.mfderivWithin
      (uniqueMDiffWithinAt_interval hl))).trans (realPart_derivative l v)

theorem norm_twistedLine (l : ℝ) : ‖(twistedLine l : ℍ)‖ = Real.exp l := by
  rw [twistedLine, norm_complexExp]
  simp [twistPath]

theorem twistedLine_mul_injective {l l' : ℝ} {h h' : unitQuaternions}
    (e : twistedLine l * h = twistedLine l' * h') : l = l' ∧ h = h' := by
  have hn : ∀ (l : ℝ) (h : unitQuaternions), ‖((twistedLine l * h : ℍˣ) : ℍ)‖ = Real.exp l :=
    fun l h => by
      rw [Units.val_mul, norm_mul, norm_twistedLine, show ‖((h : ℍˣ) : ℍ)‖ = 1 from h.2, mul_one]
  obtain rfl := Real.exp_injective ((hn l h).symm.trans (e ▸ hn l' h'))
  exact ⟨rfl, Subtype.ext (mul_left_cancel e)⟩

theorem isOpen_twistedLine_tube :
    IsOpen {g : ℍˣ | ∃ q : ℝ × unitQuaternions, ‖q.1‖ < 1 ∧ g = twistedLine q.1 * q.2} := by
  have e : {g : ℍˣ | ∃ q : ℝ × unitQuaternions, ‖q.1‖ < 1 ∧ g = twistedLine q.1 * q.2} =
      {g : ℍˣ | ‖Real.log ‖(g : ℍ)‖‖ < 1} := by
    ext g
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [mem_ofPred_eq, Units.val_mul, norm_mul, norm_twistedLine,
        show ‖((q.2 : ℍˣ) : ℍ)‖ = 1 from q.2.2, mul_one, Real.log_exp]
    · intro hg
      refine ⟨(Real.log ‖(g : ℍ)‖, ⟨(twistedLine (Real.log ‖(g : ℍ)‖))⁻¹ * g, ?_⟩), hg,
        (mul_inv_cancel_left _ _).symm⟩
      change ‖(((twistedLine (Real.log ‖(g : ℍ)‖))⁻¹ * g : ℍˣ) : ℍ)‖ = 1
      have hpos : 0 < ‖(g : ℍ)‖ := norm_pos_iff.2 g.ne_zero
      rw [Units.val_mul, norm_mul, ← twistedLine_neg, norm_twistedLine, Real.exp_neg,
        Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
  rw [e]
  have hc : Continuous fun g : ℍˣ => Real.log ‖(g : ℍ)‖ :=
    Units.continuous_val.norm.log fun g => norm_ne_zero_iff.2 g.ne_zero
  exact isOpen_lt hc.norm continuous_const

/-- The quaternion `j`. -/
def quaternionJ : ℍ := ⟨0, 0, 1, 0⟩

theorem norm_quaternionJ : ‖quaternionJ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  norm_num [quaternionJ]

/-- The quaternion `j` as an element of the subgroup. -/
def unitJ : unitQuaternions :=
  ⟨Units.mk0 quaternionJ (norm_ne_zero_iff.1 (norm_quaternionJ.trans_ne one_ne_zero)),
    norm_quaternionJ⟩

/-- At `1 / 2` the curve does not commute with `j`. -/
theorem unitJ_mul_ne : (unitJ : ℍˣ) * twistedLine (1 / 2) ≠ twistedLine (1 / 2) * unitJ := by
  intro e
  have h := congrArg (fun u : ℍˣ => (u : ℍ).imK) e
  change (quaternionJ * (Complex.exp (twistPath (1 / 2)) : ℍ)).imK =
    ((Complex.exp (twistPath (1 / 2)) : ℍ) * quaternionJ).imK at h
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at h
  simp only [quaternionJ, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex] at h
  have h' : (Complex.exp (twistPath (1 / 2))).im = 0 := by linarith
  rw [Complex.exp_im] at h'
  have hi : (twistPath (1 / 2)).im = twist (1 / 2) := by simp [twistPath]
  rw [hi] at h'
  exact (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_le_one twist_half_mem.1
    twist_half_mem.2.le)).ne' h'

end ComplementaryLemmas.SliceExample

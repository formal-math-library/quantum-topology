/-
The index of the covers of the hyperbolic orbit of the hyperboloid form.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Winding
import Canon.Lemmas.EmbeddedContact.DiscPlaneIndex
import Canon.Lemmas.Manifold3.ConleyZehnder

/-!
# The index of the hyperbolic orbit

In the coordinate `a - b i` of a contact vector over the circle the linearised flow is
`η ↦ η cosh t + i conj η sinh t`, with the eigendirection `1 + i`.  So in the frame of a field
that winds `j` times the `k`-fold cover has index `-2 j k` and no other.

## Main results

* `EmbeddedContact.Hyperboloid.hasOrbitIndex_circle_iff`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold3 Manifold3.RadialForm ContinuousLog

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The contact vector with coordinate `η` at the point of angle `a`. -/
def encode (a : ℝ) (η : ℂ) : Space3 := frameVector a η.re (-η.im)

theorem point_exp (a : ℝ) : point (Complex.exp (a * Complex.I)) = circle a := by
  rw [point_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

theorem exp_mem_sphere (a : ℝ) : Complex.exp (a * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
  simp [Complex.norm_exp_ofReal_mul_I]

/-- A field of the contact planes along the circle, by its coordinate. -/
theorem eq_encode {F : Space3 → Space3} (hker : ∀ p, form p (fun _ => F p) = 0) (a : ℝ) :
    F (circle a) = encode a (coord F (Complex.exp (a * Complex.I))) := by
  have h := azimuthal_of_form (z := Complex.exp (a * Complex.I)) (hker _)
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, point_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
  norm_num at h
  have hone := Real.cos_sq_add_sin_sq a
  ext i
  fin_cases i <;>
    simp [encode, frameVector, coord, point_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · linear_combination (-(F (circle a) 0)) * hone - Real.sin a * h
  · linear_combination (-(F (circle a) 1)) * hone + Real.cos a * h

theorem reeb_circle (a : ℝ) : reeb (circle a) = !₂[-Real.sin a, Real.cos a, 0] := by
  ext i
  fin_cases i <;> simp [reeb, circle, radiusSq, Real.cos_sq_add_sin_sq, root_zero]

/-- The exterior derivative in the coordinates. -/
theorem extDeriv_encode (a : ℝ) (η ξ : ℂ) :
    Manifold.extDeriv (𝓡 3) form (circle a) ![encode a η, encode a ξ] = 2 * cross η ξ := by
  refine (extDeriv_form _ _ _).trans ?_
  have hd : density (circle a) = 2 := by
    rw [density, radiusSq_circle, show circle a 2 = 0 by simp [circle], root_zero]
    norm_num
  rw [hd, reeb_circle, cross_eq]
  simp [triple, encode, frameVector]
  linear_combination (η.re * ξ.im - η.im * ξ.re) * Real.cos_sq_add_sin_sq a

/-- The almost complex structure is multiplication by `i` in the coordinates. -/
theorem turn_encode (a : ℝ) (η : ℂ) :
    turn (circle a) (encode a η) = encode a (Complex.I * η) := by
  have h2 : circle a 2 = 0 := by simp [circle]
  have hu := radiusSq_circle a
  have hα : form (circle a) (fun _ => encode a η) = 0 := by
    rw [form_eq]
    simp [coeff, h2, hu, root_zero]
    simp [circle, encode, frameVector]
    ring
  have hn : normalNorm (circle a) = 1 := by
    rw [normalNorm, Real.sqrt_eq_one]
    simp [normal, coeff, scale, hu, h2, root_zero]
    simp [circle]
    linear_combination Real.cos_sq_add_sin_sq a
  have hone := Real.cos_sq_add_sin_sq a
  ext i
  fin_cases i <;> simp [turn, planar, normal, hn, hα] <;>
    simp [coeff, scale, h2, hu, root_zero] <;> simp [circle, encode, frameVector] <;> norm_num
  all_goals first | ring1 | linear_combination (-η.re) * hone

/-- The linearised flow in a frame with coordinate `ζ₀` at the start and `ζ` after time `t`. -/
def linearised (ζ₀ ζ : ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  ((Real.cosh t : ℂ) * ζ₀ / ζ) • ContinuousLinearMap.id ℝ ℂ +
    (Complex.I * (Real.sinh t : ℂ) * conj ζ₀ / ζ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem linearised_apply (ζ₀ ζ : ℂ) (t : ℝ) (v : ℂ) :
    linearised ζ₀ ζ t v =
      ((Real.cosh t : ℂ) * (ζ₀ * v) + Complex.I * (Real.sinh t : ℂ) * conj (ζ₀ * v)) / ζ := by
  simp [linearised]
  ring

/-- **The linearised flow in the frame of a field.** -/
theorem framedFlow_circle {F : Space3 → Space3} (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) (a t : ℝ) :
    framedFlow form structureMap F flow (circle a) t =
      linearised (coord F (Complex.exp (a * Complex.I)))
        (coord F (Complex.exp ((t + a : ℝ) * Complex.I))) t := by
  refine ContinuousLinearMap.ext fun v => ?_
  set ζ₀ := coord F (Complex.exp (a * Complex.I))
  set ζ := coord F (Complex.exp ((t + a : ℝ) * Complex.I))
  have hζ : ζ ≠ 0 := coord_ne_zero hker hne (exp_mem_sphere _)
  let D : Space3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) form (flow t (circle a))
  let A : Space3 := F (flow t (circle a))
  let B : Space3 := structureMap (flow t (circle a)) (F (flow t (circle a)))
  let W : Space3 := Manifold3.flowDifferential flow t (circle a)
    (v.re • F (circle a) + v.im • (show Space3 from structureMap (circle a) (F (circle a))))
  have e1 : D.toContinuousLinearMap ![B, 0] 1 W = D ![B, W] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have e2 : D.toContinuousLinearMap ![A, 0] 1 W = D ![A, W] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h : framedFlow form structureMap F flow (circle a) t v =
      (-(D ![A, B])⁻¹ * D.toContinuousLinearMap ![B, 0] 1 W) • (1 : ℂ) +
        ((D ![A, B])⁻¹ * D.toContinuousLinearMap ![A, 0] 1 W) • Complex.I := rfl
  have hA : A = encode (t + a) ζ := by
    show F (flow t (circle a)) = _
    rw [flow_circle]
    exact eq_encode hker _
  have hB : B = encode (t + a) (Complex.I * ζ) := by
    show turn (flow t (circle a)) (F (flow t (circle a))) = _
    rw [flow_circle, eq_encode hker, turn_encode]
  set η := (Real.cosh t : ℂ) * (ζ₀ * v) + Complex.I * (Real.sinh t : ℂ) * conj (ζ₀ * v)
  have hW : W = encode (t + a) η := by
    have hv : v.re • F (circle a) +
        v.im • (show Space3 from structureMap (circle a) (F (circle a))) =
          frameVector a (ζ₀ * v).re (-(ζ₀ * v).im) := by
      show v.re • F (circle a) + v.im • turn (circle a) (F (circle a)) = _
      rw [eq_encode hker, turn_encode]
      ext i
      fin_cases i <;> simp [encode, frameVector, ζ₀] <;> ring
    refine (congrArg _ hv).trans ((flowDifferential_circle t a _ _).trans ?_)
    ext i
    fin_cases i <;>
      simp [encode, frameVector, η, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring
  have hD : ∀ x y : ℂ, D ![encode (t + a) x, encode (t + a) y] = 2 * cross x y := fun x y => by
    show Manifold.extDeriv (𝓡 3) form (flow t (circle a)) _ = _
    rw [flow_circle]
    exact extDeriv_encode _ x y
  rw [h, e1, e2, hA, hB, hW, hD, hD, hD, linearised_apply]
  have hn := (Complex.normSq_pos.2 hζ).ne'
  rw [Complex.normSq_apply] at hn
  apply Complex.ext <;> simp [η, cross_eq, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    field_simp
  all_goals ring

theorem continuous_linearised {ζ : ℝ → ℂ} (hζ : Continuous ζ) (h0 : ∀ t, ζ t ≠ 0) (ζ₀ : ℂ) :
    Continuous fun t => linearised ζ₀ (ζ t) t :=
  (((Complex.continuous_ofReal.comp Real.continuous_cosh).mul continuous_const).div hζ h0).smul
    continuous_const |>.add
    ((((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sinh)).mul
      continuous_const).div hζ h0).smul continuous_const)

theorem eq_zero_of_linearised {ζ₀ : ℂ} (hζ : ζ₀ ≠ 0) {T : ℝ} (hT : 0 < T) {v : ℂ}
    (h : linearised ζ₀ ζ₀ T v = v) : v = 0 := by
  rw [linearised_apply, div_eq_iff hζ] at h
  set η := ζ₀ * v with hη
  rw [mul_comm v, ← hη] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh] at hre him
  have e : Real.cosh T ^ 2 - Real.sinh T ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq T
  have hc : 1 < Real.cosh T := Real.one_lt_cosh.2 hT.ne'
  have hr : η.re = 0 := by
    have : (2 - 2 * Real.cosh T) * η.re = 0 := by
      linear_combination (Real.cosh T - 1) * hre - Real.sinh T * him - η.re * e
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have hi : η.im = 0 := by
    have : (2 - 2 * Real.cosh T) * η.im = 0 := by
      linear_combination (Real.cosh T - 1) * him - Real.sinh T * hre - η.im * e
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  exact (mul_eq_zero.1 (Complex.ext hr hi : η = 0)).resolve_left hζ

theorem injective_linearised {ζ₀ ζ : ℂ} (h₀ : ζ₀ ≠ 0) (hζ : ζ ≠ 0) (t : ℝ) :
    Function.Injective (linearised ζ₀ ζ t) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  rw [linearised_apply, div_eq_zero_iff, or_iff_left hζ] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh] at hre him
  have e := Real.cosh_sq_sub_sinh_sq t
  have hr : (ζ₀ * v).re = 0 := by
    simp
    linear_combination Real.cosh t * hre - Real.sinh t * him - (ζ₀.re * v.re - ζ₀.im * v.im) * e
  have hi : (ζ₀ * v).im = 0 := by
    simp
    linear_combination Real.cosh t * him - Real.sinh t * hre - (ζ₀.re * v.im + ζ₀.im * v.re) * e
  exact (mul_eq_zero.1 (Complex.ext hr hi : ζ₀ * v = 0)).resolve_left h₀

theorem det_linearised {ζ₀ : ℂ} (hζ : ζ₀ ≠ 0) (T : ℝ) :
    LinearMap.det (linearised ζ₀ ζ₀ T : ℂ →ₗ[ℝ] ℂ) = 1 := by
  set B := Complex.I * (Real.sinh T : ℂ) * conj ζ₀ / ζ₀ with hB
  have hn : Complex.normSq B = Real.sinh T ^ 2 := by
    rw [hB, map_div₀, map_mul, map_mul, Complex.normSq_I, Complex.normSq_ofReal,
      Complex.normSq_conj, one_mul, mul_div_assoc,
      div_self ((Complex.normSq_pos.2 hζ).ne'), mul_one,
      pow_two]
  have e : ∀ v, linearised ζ₀ ζ₀ T v = (Real.cosh T : ℂ) * v + B * conj v := fun v => by
    rw [linearised_apply, hB, map_mul]
    field_simp
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, e]
  simp [Complex.coe_basisOneI_repr, -Complex.ofReal_cosh, -Complex.ofReal_sinh]
  rw [Complex.normSq_apply] at hn
  linear_combination Real.cosh_sq_sub_sinh_sq T - hn

/-- **The index of a cover in the frame of a field that winds `j` times.** -/
theorem conleyZehnderIndex_circle {F : Space3 → Space3} (hF : Continuous F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) {j : ℤ} (hj : IsWinding F j)
    {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (∀ v, framedFlow form structureMap F flow (circle a) (k * (2 * Real.pi)) v = v → v = 0) ∧
      conleyZehnderIndex (framedFlow form structureMap F flow (circle a)) (k * (2 * Real.pi)) =
        -(2 * j * k) := by
  set T : ℝ := k * (2 * Real.pi) with hTdef
  have hT : 0 < T := mul_pos (by exact_mod_cast hk) Real.two_pi_pos
  let e : ℝ → ℂ := fun t => Complex.exp ((t + a : ℝ) * Complex.I)
  have he : Continuous e := by fun_prop
  have hmem : ∀ t, e t ∈ Metric.sphere (0 : ℂ) 1 := fun t => exp_mem_sphere _
  have he0 : e 0 = Complex.exp (a * Complex.I) := by simp [e]
  have heT : e T = e 0 := by
    simp only [e, hTdef]
    rw [show ((((k : ℝ) * (2 * Real.pi) + a : ℝ) : ℂ) * Complex.I) =
      (((0 + a : ℝ) : ℂ) * Complex.I) + (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let ζ : ℝ → ℂ := fun t => coord F (e t)
  have hζ0 : ∀ t, ζ t ≠ 0 := fun t => coord_ne_zero hker hne (hmem t)
  have hζc : Continuous ζ := (continuous_coord hF).comp he
  have hframe : framedFlow form structureMap F flow (circle a) =
      fun t => linearised (ζ 0) (ζ t) t := funext fun t => by
    rw [framedFlow_circle hker hne]
    simp [ζ, e]
  have hend : linearised (ζ 0) (ζ T) T = linearised (ζ 0) (ζ 0) T := by simp [ζ, heT]
  rw [hframe]
  refine ⟨fun v hv => eq_zero_of_linearised (hζ0 0) hT (hend ▸ hv), ?_⟩
  obtain ⟨φ, hφ, hlog⟩ := hj
  let v₀ : ℂ := (1 + Complex.I) / ζ 0
  have hv₀ : v₀ ≠ 0 := div_ne_zero (fun h => by simpa using congrArg Complex.re h) (hζ0 0)
  have hc := (continuous_linearised hζc hζ0 (ζ 0)).continuousOn (s := Icc 0 T)
  have hinj : ∀ t ∈ Icc 0 T, Function.Injective (linearised (ζ 0) (ζ t) t) := fun t _ =>
    injective_linearised (hζ0 0) (hζ0 t) t
  let θ : ℝ → ℝ := fun t => Real.pi / 4 - (φ (e t)).im - j * (t + a)
  have hθ : ContinuousOn θ (Icc 0 T) := (continuousOn_const.sub
    (Complex.continuous_im.comp_continuousOn (hφ.comp he.continuousOn fun t _ => hmem t))).sub
      (Continuous.continuousOn (by fun_prop))
  have hturns : turns (fun t => linearised (ζ 0) (ζ t) t) T v₀ = ((-(j * k) : ℤ) : ℝ) := by
    rw [turns_eq hT.le hθ fun t _ => ⟨Real.sqrt 2 * Real.exp t * Real.exp (-(φ (e t)).re),
      by positivity, ?_⟩]
    · simp only [θ]
      rw [heT, hTdef]
      push_cast
      field_simp
      ring
    have hz : ζ t = Complex.exp (φ (e t) + j * ((t + a : ℝ) * Complex.I)) := by
      have h1 : coord F (e t) * e t ^ (-j) = Complex.exp (φ (e t)) := hlog _ (hmem t)
      have h2 : e t ^ j = Complex.exp (j * ((t + a : ℝ) * Complex.I)) :=
        (Complex.exp_int_mul _ _).symm
      rw [Complex.exp_add, ← h1, ← h2, mul_assoc, ← zpow_add₀ (Complex.exp_ne_zero _),
        neg_add_cancel, zpow_zero, mul_one]
    have hnum : (Real.cosh t : ℂ) * (ζ 0 * v₀) + Complex.I * (Real.sinh t : ℂ) * conj (ζ 0 * v₀) =
        (Real.exp t : ℂ) * (1 + Complex.I) := by
      rw [show ζ 0 * v₀ = 1 + Complex.I from mul_div_cancel₀ _ (hζ0 0), ← Real.cosh_add_sinh,
        Complex.ofReal_add, map_add, map_one, Complex.conj_I]
      linear_combination (-(Real.sinh t : ℂ)) * Complex.I_mul_I
    rw [linearised_apply, hnum, hz]
    have hdiag : (1 : ℂ) + Complex.I =
        (Real.sqrt 2 : ℂ) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
      have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
        norm_num
      refine Complex.ext ?_ ?_
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four, h2]
        simp
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four, h2]
        simp
    rw [hdiag]
    simp only [θ, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [div_eq_mul_inv, ← Complex.exp_neg]
    conv_lhs => rw [← Complex.re_add_im (φ (e t))]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_neg, sub_mul, add_mul, mul_assoc]
    simp only [← Complex.exp_add, mul_left_comm (Complex.exp _) (Real.sqrt 2 : ℂ)]
    ring_nf
  refine (conleyZehnderIndex_eq_two_mul hT.le hc hinj ?_ ?_
    (fun v hv => eq_zero_of_linearised (hζ0 0) hT (hend ▸ hv)) (k := -(j * k))
    (v := (‖v₀‖⁻¹ : ℝ) • v₀) (norm_smul_inv_norm hv₀) ?_).trans (by ring)
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [linearised_apply, hζ0 0]
  · rw [hend]
    exact det_linearised (hζ0 0) T
  · rw [turns_smul hT.le hc (fun t ht h => hv₀ (hinj t ht (h.trans (map_zero _).symm)))
      (inv_ne_zero (norm_ne_zero_iff.2 hv₀)), hturns]

/-- The turn of a smooth field is smooth. -/
theorem contDiff_turn_field {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun p => turn p (F p) :=
  ((contDiff_clm_apply_iff (f := fun p : Space3 =>
    (show Space3 →L[ℝ] Space3 from structureMap p))).2 contDiff_turn).clm_apply hF

/-- **The orbit has one index in each multiplicity**, `-2 j k`. -/
theorem hasOrbitIndex_circle_iff {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) {j : ℤ} (hj : IsWinding F j)
    {k : ℕ} (hk : 0 < k) (n : ℤ) :
    HasOrbitIndex form structureMap F (range circle) k n ↔ n = -(2 * j * k) := by
  constructor
  · rintro ⟨-, -, -, -, -, φ, γ, T, hφ, hγ, hr, -, h⟩
    obtain rfl := eq_flow hφ
    obtain ⟨rfl, a, rfl⟩ := eq_circle_of_isReebOrbit hγ hr
    simp only [zero_add] at h
    rw [(conleyZehnderIndex_circle hF.continuous hker hne hj hk a).2] at h
    exact h.symm
  · rintro rfl
    have hn : ∀ t, F (circle t) ≠ 0 := fun t => hne _ (radiusSq_circle t) (by simp [circle])
    obtain ⟨hnd, hcz⟩ := conleyZehnderIndex_circle hF.continuous hker hne hj hk 0
    refine ⟨hk, ?_, ?_, (DiscPlane.contMDiff_section hF).continuous.continuousOn,
      (DiscPlane.contMDiff_section (contDiff_turn_field hF)).continuous.continuousOn, flow, circle,
      2 * Real.pi, isReebFlow_flow, isReebOrbit_circle, rfl, hnd, hcz⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨hker _, hn t⟩
    · rintro _ ⟨t, rfl⟩
      exact extDeriv_turn_pos (hker _) (hn t)

end EmbeddedContact.Hyperboloid

end

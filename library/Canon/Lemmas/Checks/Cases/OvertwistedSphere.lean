/-
An overtwisted contact form on the three-sphere.
-/
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold3.SphereBook
import Canon.Manifold3.Contact

/-!
# An overtwisted contact form on the three-sphere

With `s = y₀² + y₁²` the one-form
`(1 - 2 s) (y₀ dy₁ - y₁ dy₀) + (9 - 25 s) (y₂ dy₃ - y₃ dy₂)` of four-space restricts to a positive
contact form of the three-sphere.  The points with `y₁ = 0` and `y₀ ≥ 3/5` are an overtwisted disc:
on its boundary the second coefficient vanishes.  So the theorems on overtwisted contact structures
of closed manifolds speak of structures that exist.

## Main statements

* `Checks.exists_isOvertwisted_sphere`: a positive overtwisted contact form on the three-sphere.
-/

open Module Manifold Manifold3 Manifold3.ContactSanity Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.OvertwistedSphere

/-- The form `(1 - 2 s) (y₀ dy₁ - y₁ dy₀) + (9 - 25 s) (y₂ dy₃ - y₃ dy₂)`, `s = y₀² + y₁²`. -/
def twistedForm (y : E4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  (-((1 - 2 * (y 0 ^ 2 + y 1 ^ 2)) * y 1)) • dy 0 +
    ((1 - 2 * (y 0 ^ 2 + y 1 ^ 2)) * y 0) • dy 1 +
    (-((9 - 25 * (y 0 ^ 2 + y 1 ^ 2)) * y 3)) • dy 2 +
    ((9 - 25 * (y 0 ^ 2 + y 1 ^ 2)) * y 2) • dy 3

/-- The value of the form on one vector. -/
theorem twistedForm_apply (y : E4) (w : Fin 1 → E4) :
    twistedForm y w = (1 - 2 * (y 0 ^ 2 + y 1 ^ 2)) * (y 0 * w 0 1 - y 1 * w 0 0) +
      (9 - 25 * (y 0 ^ 2 + y 1 ^ 2)) * (y 2 * w 0 3 - y 3 * w 0 2) := by
  simp [twistedForm, dy]
  ring

/-- The form is smooth. -/
theorem isSmoothForm_twistedForm : IsSmoothForm 𝓘(ℝ, E4) (M := E4) twistedForm := by
  refine (isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  unfold twistedForm
  fun_prop

/-- The exterior derivative of the form. -/
theorem extDeriv_twistedForm (y u v : E4) :
    _root_.extDeriv twistedForm y ![u, v] =
      2 * (1 - 4 * (y 0 ^ 2 + y 1 ^ 2)) * (u 0 * v 1 - u 1 * v 0) +
        2 * (9 - 25 * (y 0 ^ 2 + y 1 ^ 2)) * (u 2 * v 3 - u 3 * v 2) -
        50 * ((y 0 * u 0 + y 1 * u 1) * (y 2 * v 3 - y 3 * v 2) -
          (y 0 * v 0 + y 1 * v 1) * (y 2 * u 3 - y 3 * u 2)) := by
  have h (i : Fin 4) : HasFDerivAt (fun p : E4 => p i) (EuclideanSpace.proj i : E4 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt
  have hs := ((h 0).pow 2).fun_add ((h 1).pow 2)
  have hf := (hs.const_mul 2).const_sub 1
  have hg := (hs.const_mul 25).const_sub 9
  have hd : HasFDerivAt twistedForm _ y :=
    ((((hf.mul (h 1)).neg.smul_const (dy 0)).fun_add ((hf.mul (h 0)).smul_const (dy 1))).fun_add
      ((hg.mul (h 3)).neg.smul_const (dy 2))).fun_add ((hg.mul (h 2)).smul_const (dy 3))
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, hd.fderiv]
  simp [dy]
  ring

/-- The restriction of the form to the three-sphere. -/
def form : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) twistedForm

/-- The value of the form on a tangent vector. -/
theorem form_apply (x : S3) (v : TangentSpace (𝓡 3) x) (w : Fin 1 → TangentSpace (𝓡 3) x)
    (hw : w 0 = v) :
    form x w = (1 - 2 * ((x : E4) 0 ^ 2 + (x : E4) 1 ^ 2)) *
        ((x : E4) 0 * img x v 1 - (x : E4) 1 * img x v 0) +
      (9 - 25 * ((x : E4) 0 ^ 2 + (x : E4) 1 ^ 2)) *
        ((x : E4) 2 * img x v 3 - (x : E4) 3 * img x v 2) := by
  subst hw
  exact twistedForm_apply _ _

/-- The exterior derivative on tangent vectors. -/
theorem extDeriv_form (x : S3) (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) form x ![u, v] =
      _root_.extDeriv twistedForm (x : E4) ![img x u, img x v] := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rw [form, extDeriv_pullback isSmoothForm_twistedForm contMDiff_coe_sphere,
    Manifold.pullback_apply, extDeriv_self (E := E4) (V := ℝ) (k := 1) twistedForm]
  refine congrArg (_root_.extDeriv twistedForm (x : E4)) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- On vectors `a`, `b`, `c` tangent to the sphere at `y` the form wedged with its differential is
`2 (43 s² - 36 s + 9)` times the determinant of `y`, `a`, `b`, `c`. -/
theorem wedge_eq {y a b c : Fin 4 → ℝ} (hn : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1)
    (ha : y 0 * a 0 + y 1 * a 1 + y 2 * a 2 + y 3 * a 3 = 0)
    (hb : y 0 * b 0 + y 1 * b 1 + y 2 * b 2 + y 3 * b 3 = 0)
    (hc : y 0 * c 0 + y 1 * c 1 + y 2 * c 2 + y 3 * c 3 = 0)
    {α : (Fin 4 → ℝ) → ℝ} {β : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hα : ∀ v, α v = (1 - 2 * (y 0 ^ 2 + y 1 ^ 2)) * (y 0 * v 1 - y 1 * v 0) +
      (9 - 25 * (y 0 ^ 2 + y 1 ^ 2)) * (y 2 * v 3 - y 3 * v 2))
    (hβ : ∀ u v, β u v = 2 * (1 - 4 * (y 0 ^ 2 + y 1 ^ 2)) * (u 0 * v 1 - u 1 * v 0) +
        2 * (9 - 25 * (y 0 ^ 2 + y 1 ^ 2)) * (u 2 * v 3 - u 3 * v 2) -
        50 * ((y 0 * u 0 + y 1 * u 1) * (y 2 * v 3 - y 3 * v 2) -
          (y 0 * v 0 + y 1 * v 1) * (y 2 * u 3 - y 3 * u 2))) :
    α a * β b c - α b * β a c + α c * β a b =
      2 * (43 * (y 0 ^ 2 + y 1 ^ 2) ^ 2 - 36 * (y 0 ^ 2 + y 1 ^ 2) + 9) *
        (y 0 * (a 1 * (b 2 * c 3 - b 3 * c 2) - b 1 * (a 2 * c 3 - a 3 * c 2) +
            c 1 * (a 2 * b 3 - a 3 * b 2)) -
          a 0 * (y 1 * (b 2 * c 3 - b 3 * c 2) - b 1 * (y 2 * c 3 - y 3 * c 2) +
            c 1 * (y 2 * b 3 - y 3 * b 2)) +
          b 0 * (y 1 * (a 2 * c 3 - a 3 * c 2) - a 1 * (y 2 * c 3 - y 3 * c 2) +
            c 1 * (y 2 * a 3 - y 3 * a 2)) -
          c 0 * (y 1 * (a 2 * b 3 - a 3 * b 2) - a 1 * (y 2 * b 3 - y 3 * b 2) +
            b 1 * (y 2 * a 3 - y 3 * a 2))) := by
  rw [hα, hα, hα, hβ, hβ, hβ]
  linear_combination
    14 * (y 0 ^ 2 + y 1 ^ 2) * ((y 0 * b 1 - y 1 * b 0) * (y 2 * c 3 - y 3 * c 2) -
      (y 0 * c 1 - y 1 * c 0) * (y 2 * b 3 - y 3 * b 2)) * ha -
    14 * (y 0 ^ 2 + y 1 ^ 2) * ((y 0 * a 1 - y 1 * a 0) * (y 2 * c 3 - y 3 * c 2) -
      (y 0 * c 1 - y 1 * c 0) * (y 2 * a 3 - y 3 * a 2)) * hb +
    14 * (y 0 ^ 2 + y 1 ^ 2) * ((y 0 * a 1 - y 1 * a 0) * (y 2 * b 3 - y 3 * b 2) -
      (y 0 * b 1 - y 1 * b 0) * (y 2 * a 3 - y 3 * a 2)) * hc +
    14 * (y 0 ^ 2 + y 1 ^ 2) * ((y 0 * a 1 - y 1 * a 0) * (b 2 * c 3 - b 3 * c 2) -
      (y 0 * b 1 - y 1 * b 0) * (a 2 * c 3 - a 3 * c 2) +
      (y 0 * c 1 - y 1 * c 0) * (a 2 * b 3 - a 3 * b 2)) * hn

/-- The restriction is a positive contact form. -/
theorem isContactForm_form : IsContactForm (sphereOrientation 3) form := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ⟨isSmoothForm_twistedForm.pullback contMDiff_coe_sphere, fun x b hb => ?_⟩
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hv, wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_form, extDeriv_form, extDeriv_form, extDeriv_twistedForm, extDeriv_twistedForm,
    extDeriv_twistedForm, form_apply x _ _ rfl, form_apply x _ _ rfl, form_apply x _ _ rfl]
  have hdet := frameDet_pos hb
  rw [frameDet, Manifold3.det_basisFun_fin_four] at hdet
  refine lt_of_lt_of_eq (mul_pos (mul_pos two_pos ?_) hdet)
    (wedge_eq (y := fun j => (x : E4) j) (sum_sq_of_mem_sphere_fin_four x) (inner_img x _)
      (inner_img x _) (inner_img x _) (fun v => rfl) fun u v => rfl).symm
  nlinarith [sq_nonneg (43 * ((x : E4) 0 ^ 2 + (x : E4) 1 ^ 2) - 18)]

/-- The map `w ↦ ((4 - |w|²), 0, 4 w) / (4 + |w|²)`, inverse to the stereographic projection of the
sphere `y₁ = 0` from the point `-e₀`. -/
def discFun (w : ℂ) : E4 :=
  !₂[(4 - (w.re ^ 2 + w.im ^ 2)) / (4 + (w.re ^ 2 + w.im ^ 2)), 0,
    4 * w.re / (4 + (w.re ^ 2 + w.im ^ 2)), 4 * w.im / (4 + (w.re ^ 2 + w.im ^ 2))]

/-- The map takes values in the sphere. -/
theorem discFun_mem (w : ℂ) : discFun w ∈ Metric.sphere (0 : E4) 1 := by
  have h : 4 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := by positivity
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [discFun, PiLp.toLp_apply, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The map is smooth. -/
theorem contDiff_discFun : ContDiff ℝ ∞ discFun := by
  have hr : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have h (w : ℂ) : 4 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := by positivity
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [discFun]
  · exact (contDiff_const.sub ((hr.pow 2).add (hi.pow 2))).div
      (contDiff_const.add ((hr.pow 2).add (hi.pow 2))) h
  · exact contDiff_const
  · exact (contDiff_const.mul hr).div (contDiff_const.add ((hr.pow 2).add (hi.pow 2))) h
  · exact (contDiff_const.mul hi).div (contDiff_const.add ((hr.pow 2).add (hi.pow 2))) h

/-- The overtwisted disc. -/
def disc : ℂ → S3 := codRestrict discFun _ discFun_mem

/-- The disc is a smooth map. -/
theorem contMDiff_disc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ disc := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact contDiff_discFun.contMDiff.codRestrict_sphere discFun_mem

/-- Each coordinate of the map has the coordinate of the derivative as its derivative. -/
theorem hasFDerivAt_discFun_apply (z : ℂ) (i : Fin 4) :
    HasFDerivAt (fun w => discFun w i)
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).comp (fderiv ℝ discFun z)) z :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp z
    (contDiff_discFun.differentiable (by simp) z).hasFDerivAt

/-- The stereographic projection gives the argument back. -/
theorem discFun_spec (w : ℂ) : (1 + discFun w 0) * w.re = 2 * discFun w 2 ∧
    (1 + discFun w 0) * w.im = 2 * discFun w 3 := by
  have h : 4 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := by positivity
  constructor <;> simp only [discFun, PiLp.toLp_apply, Matrix.cons_val] <;> field_simp <;> ring

/-- The first coordinate is larger than `-1`. -/
theorem one_add_discFun_zero_pos (w : ℂ) : 0 < 1 + discFun w 0 := by
  have h : 0 < 4 + (w.re ^ 2 + w.im ^ 2) := by positivity
  have e : 1 + discFun w 0 = 8 / (4 + (w.re ^ 2 + w.im ^ 2)) := by
    simp only [discFun, PiLp.toLp_apply, Matrix.cons_val]
    field_simp
    ring
  rw [e]
  positivity

/-- The map is injective. -/
theorem discFun_injective : Function.Injective discFun := fun w w' h => by
  obtain ⟨h1, h2⟩ := discFun_spec w
  obtain ⟨h3, h4⟩ := discFun_spec w'
  rw [← h] at h3 h4
  have h0 := (one_add_discFun_zero_pos w).ne'
  exact Complex.ext (mul_left_cancel₀ h0 (h1.trans h3.symm))
    (mul_left_cancel₀ h0 (h2.trans h4.symm))

/-- The derivative of the map is injective. -/
theorem fderiv_discFun_injective (z : ℂ) : Function.Injective (fderiv ℝ discFun z) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have h0 := (one_add_discFun_zero_pos z).ne'
  have hz (i : Fin 4) :
      ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).comp (fderiv ℝ discFun z)) a = 0 := by
    rw [ContinuousLinearMap.comp_apply, ha, map_zero]
  have hre := ((((hasFDerivAt_discFun_apply z 0).const_add 1).mul
    Complex.reCLM.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
      (discFun_spec w).1.symm)).unique ((hasFDerivAt_discFun_apply z 2).const_mul 2)
  have him := ((((hasFDerivAt_discFun_apply z 0).const_add 1).mul
    Complex.imCLM.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
      (discFun_spec w).2.symm)).unique ((hasFDerivAt_discFun_apply z 3).const_mul 2)
  replace hre := DFunLike.congr_fun hre a
  replace him := DFunLike.congr_fun him a
  simp only [add_apply, smul_apply, hz, smul_eq_mul, mul_zero, add_zero, Complex.reCLM_apply,
    Complex.imCLM_apply] at hre him
  exact Complex.ext ((mul_eq_zero.1 hre).resolve_left h0) ((mul_eq_zero.1 him).resolve_left h0)

/-- The derivative of the disc, read in four-space. -/
theorem img_mfderiv_disc (z a : ℂ) :
    img (disc z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) disc z a) = fderiv ℝ discFun z a := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h := mfderiv_comp z ((contMDiff_coe_sphere (disc z)).mdifferentiableAt one_ne_zero)
    ((contMDiff_disc z).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h a).symm

/-- The derivative of the disc is injective. -/
theorem mfderiv_disc_injective (z : ℂ) : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) disc z) :=
  fun a b h => fderiv_discFun_injective z
    ((img_mfderiv_disc z a).symm.trans ((congrArg (img (disc z)) h).trans (img_mfderiv_disc z b)))

/-- The coordinates of the boundary points of the disc. -/
theorem discFun_apply_of_norm {z : ℂ} (hz : ‖z‖ = 1) : discFun z 0 = 3 / 5 ∧ discFun z 1 = 0 := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    linarith
  simp only [discFun, PiLp.toLp_apply, Matrix.cons_val, h]
  norm_num

/-- The tangent vectors of the sphere at a boundary point of the disc whose `y₁`-coordinate
vanishes are those of the disc. -/
theorem img_eq_zero_iff {z : ℂ} (hz : ‖z‖ = 1) (v : TangentSpace (𝓡 3) (disc z)) :
    img (disc z) v 1 = 0 ↔ ∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) disc z a = v := by
  let T : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) disc z).toLinearMap
  let D := mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (disc z)
  let l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun v => img (disc z) v 1
      map_add' := fun v w => congrArg (fun y : E4 => y 1) (map_add D v w)
      map_smul' := fun c v => congrArg (fun y : E4 => y 1) (map_smul D c v) }
  have hT : Function.Injective T := mfderiv_disc_injective z
  have hle : LinearMap.range T ≤ LinearMap.ker l := by
    rintro _ ⟨a, rfl⟩
    have h : HasFDerivAt (fun w => discFun w 1) (0 : ℂ →L[ℝ] ℝ) z := hasFDerivAt_const _ _
    have h' := DFunLike.congr_fun (h.unique (hasFDerivAt_discFun_apply z 1)) a
    refine Eq.trans ?_ h'.symm
    exact congrArg (fun y : E4 => y 1) (img_mfderiv_disc z a)
  have hl : l ≠ 0 := fun h => by
    have h1 := LinearMap.congr_fun h (quatFrame (disc z) (EuclideanSpace.single 0 1))
    have h2 : quatMul (disc z : E4) (EuclideanSpace.single 0 1) 1 = 0 :=
      (congrArg (fun y : E4 => y 1) (mvfderiv_coe_quatFrame (disc z) _)).symm.trans h1
    rw [quatMul_apply_one] at h2
    have h3 : (disc z : E4) 0 = 0 := by simpa using h2
    have h4 := (discFun_apply_of_norm hz).1.symm.trans h3
    norm_num at h4
  have hrank : finrank ℝ (LinearMap.range T) = finrank ℝ (LinearMap.ker l) := by
    have h1 := LinearMap.finrank_range_of_inj hT
    have h2 := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hl), finrank_top] at h2
    simp at h1 h2
    omega
  have := Submodule.eq_of_le_of_finrank_eq hle hrank
  exact (Submodule.ext_iff.1 this v).symm

/-- The disc is an overtwisted disc of the form. -/
theorem isDisc_disc : IsOvertwisted.IsDisc form disc := by
  refine ⟨contMDiff_disc, fun z _ w _ h => discFun_injective (congrArg Subtype.val h),
    fun z _ => mfderiv_disc_injective z, fun z hz v => ?_⟩
  obtain ⟨h0, h1⟩ := discFun_apply_of_norm hz
  rw [← img_eq_zero_iff hz, form_apply (disc z) v _ rfl]
  change (1 - 2 * (discFun z 0 ^ 2 + discFun z 1 ^ 2)) *
      (discFun z 0 * img (disc z) v 1 - discFun z 1 * img (disc z) v 0) +
    (9 - 25 * (discFun z 0 ^ 2 + discFun z 1 ^ 2)) *
      (discFun z 2 * img (disc z) v 3 - discFun z 3 * img (disc z) v 2) = 0 ↔ _
  rw [h0, h1]
  constructor <;> intro h <;> linarith

end Checks.OvertwistedSphere

namespace Checks

/-- **An overtwisted structure on a closed manifold.**  The three-sphere, a compact connected
manifold, has a positive contact form with an overtwisted disc. -/
theorem exists_isOvertwisted_sphere :
    CompactSpace S3 ∧ ConnectedSpace S3 ∧
      ∃ α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
        IsContactForm (sphereOrientation 3) α ∧ IsOvertwisted α :=
  ⟨inferInstance, connectedSpace_sphere 3, OvertwistedSphere.form,
    OvertwistedSphere.isContactForm_form, OvertwistedSphere.disc, OvertwistedSphere.isDisc_disc⟩

end Checks

end

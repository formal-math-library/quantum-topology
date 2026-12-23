import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.VectorBundle.ConnectionOfForm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The prequantum connections of a trivial line bundle

Over a vector space, the prequantum connections of the trivial Hermitian line bundle for a field
`Ω` of forms are the connections `d + a` with a one-form `a` that is smooth, has imaginary values
and satisfies `da = -√-1 Ω`: the connection is smooth, preserves the metric and has the right
curvature.

## Main results

* `Checks.TrivialPrequantum.exists_cov_eq_iff`: the criterion.
-/

open Bundle Bundle.Trivial Manifold Complex
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Checks.TrivialPrequantum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Π x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ}

/-- The covariant derivative is the derivative, corrected by that of the constant section `1`. -/
theorem cov_eq (P : PrequantumConnection 𝓘(ℝ, E) (Trivial E ℂ) Ω) {σ : E → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (x v : E) :
    P.cov σ x v = fderiv ℝ σ x v + P.cov (fun _ => (1 : ℂ)) x v * σ x := by
  let τ : ℂ → Π y : E, Trivial E ℂ y := fun c _ => c
  have hτ : ∀ c, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞ fun y => TotalSpace.mk' ℂ y (τ c y) :=
    fun c => contMDiff_section_iff.2 contDiff_const
  have hl : ∀ (g : E → ℝ), ContDiff ℝ ∞ g → ∀ c : ℂ, P.cov (g • τ c) x v =
      g x * (c * P.cov (τ 1) x v) + (fderiv ℝ g x v : ℂ) * c := fun g hg c => by
    have h1 := P.cov_smul c (τ 1) (hτ 1) x v
    rw [show c • τ 1 = τ c from funext fun y => mul_one c] at h1
    have h2 := P.cov.isCovariantDerivativeOnUniv.leibniz (x := x)
      ((hτ c).mdifferentiableAt (by simp)) (hg.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    rw [mvfderiv_eq_fderiv] at h2
    rw [h2]
    change g x • P.cov (τ c) x v + fderiv ℝ g x v • c = _
    rw [h1, real_smul, real_smul]
    rfl
  have hre : ContDiff ℝ ∞ fun y => (σ y).re := reCLM.contDiff.comp hσ
  have him : ContDiff ℝ ∞ fun y => (σ y).im := imCLM.contDiff.comp hσ
  have hσx := (hσ.differentiable (by simp) x).hasFDerivAt
  have hdre : fderiv ℝ (fun y => (σ y).re) x v = (fderiv ℝ σ x v).re :=
    congrArg (fun T => T v) (reCLM.hasFDerivAt.comp x hσx).fderiv
  have hdim : fderiv ℝ (fun y => (σ y).im) x v = (fderiv ℝ σ x v).im :=
    congrArg (fun T => T v) (imCLM.hasFDerivAt.comp x hσx).fderiv
  have hs : σ = (fun y => (σ y).re) • τ 1 + (fun y => (σ y).im) • τ I := by
    funext y
    change σ y = (σ y).re • (1 : ℂ) + (σ y).im • I
    rw [real_smul, real_smul, mul_one, re_add_im]
  have hsm : ∀ (g : E → ℝ), ContDiff ℝ ∞ g → ∀ c : ℂ,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ))
        (fun y => TotalSpace.mk' ℂ y ((g • τ c) y)) x := fun g hg c =>
    (contMDiff_section_iff.2 (hg.smul contDiff_const)).mdifferentiableAt (n := ∞) (by simp)
  have h := congrArg (fun T => T v)
    (P.cov.isCovariantDerivativeOnUniv.add (hsm _ hre 1) (hsm _ him I))
  calc P.cov σ x v = _ := congrArg (fun s => P.cov s x v) hs
    _ = _ := h
    _ = P.cov ((fun y => (σ y).re) • τ 1) x v + P.cov ((fun y => (σ y).im) • τ I) x v := rfl
    _ = _ := by
      rw [hl _ hre, hl _ him, hdre, hdim]
      change _ = fderiv ℝ σ x v + P.cov (τ 1) x v * σ x
      linear_combination re_add_im (fderiv ℝ σ x v) + P.cov (τ 1) x v * re_add_im (σ x)

/-- The one-form of a prequantum connection satisfies the three conditions. -/
theorem conditions_of_cov_eq (P : PrequantumConnection 𝓘(ℝ, E) (Trivial E ℂ) Ω)
    {a : E → E →L[ℝ] ℂ} (hP : ∀ σ : E → ℂ, ContDiff ℝ ∞ σ →
      ∀ x v : E, P.cov σ x v = fderiv ℝ σ x v + a x v * σ x) :
    ContDiff ℝ ∞ a ∧ (∀ x v, (a x v).re = 0) ∧
      ∀ x v w : E, fderiv ℝ a x v w - fderiv ℝ a x w v = -(I * Ω x v w) := by
  let e : Π y : E, Trivial E ℂ y := fun _ => (1 : ℂ)
  have he : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞ fun y => TotalSpace.mk' ℂ y (e y) :=
    contMDiff_section_iff.2 contDiff_const
  have ha : ∀ x v : E, P.cov e x v = a x v := fun x v => by
    rw [hP e contDiff_const x v, fderiv_fun_const]
    exact (zero_add _).trans (mul_one _)
  have has : ContDiff ℝ ∞ a := contDiff_iff_contDiffAt.2 fun x₀ => by
    have h := contMDiffOn_univ.1 (P.contMDiff_cov.contMDiff.contMDiff (σ := e)
      (contMDiffOn_univ.2 he)) x₀
    rw [contMDiffAt_hom_bundle] at h
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space,
      ContinuousLinearMap.id_comp] at h
    refine contMDiffAt_iff_contDiffAt.1 (h.2.congr_of_eventuallyEq (.of_forall fun x => ?_))
    exact ContinuousLinearMap.ext fun v => (ha x v).symm
  refine ⟨has, fun x v => ?_, fun x v w => ?_⟩
  · have h := P.cov_inner e e he he x v
    rw [ha] at h
    have h0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => ⟪e y, e y⟫_ℂ) x = 0 :=
      mfderiv_const (c := ⟪(1 : ℂ), 1⟫_ℂ)
    have h1 : (0 : ℂ) = ⟪a x v, (1 : ℂ)⟫_ℂ + ⟪(1 : ℂ), a x v⟫_ℂ :=
      (congrArg (fun T => T v) h0).symm.trans h
    have h2 := congrArg re h1
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one, add_re, conj_re, zero_re] at h2
    linarith
  · let X : E → Π y : E, TangentSpace 𝓘(ℝ, E) y := fun u _ => u
    have hX : ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun y => (⟨y, X u y⟩ : TangentBundle 𝓘(ℝ, E) E) := fun u =>
      contMDiff_vectorField_iff.2 contDiff_const
    have hb : VectorField.mlieBracket 𝓘(ℝ, E) (X v) (X w) x = 0 := by
      refine (mlieBracket_eq (X v) (X w) x).trans ?_
      change fderiv ℝ (fun _ : E => w) x v - fderiv ℝ (fun _ : E => v) x w = 0
      simp
    have hf : ∀ v w : E, P.cov (fun y => P.cov e y w) x v =
        fderiv ℝ a x v w + a x v * a x w := fun v w => by
      rw [show (fun y => P.cov e y w) = fun y => a y w from funext fun y => ha y w,
        hP _ (has.clm_apply contDiff_const) x v,
        ((has.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]
      simp
    have h := P.curvature e (X v) (X w) he (hX v) (hX w) x
    rw [hb, map_zero] at h
    have h1 : P.cov (fun y => P.cov e y w) x v - P.cov (fun y => P.cov e y v) x w - 0 =
      -(I * Ω x v w) * 1 := h
    rw [hf, hf] at h1
    linear_combination h1

/-- A correction by imaginary multiples keeps the product rule for the inner product. -/
theorem fderiv_inner {σ τ : E → ℂ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) {b : ℂ}
    (hb : b.re = 0) (x v : E) : fderiv ℝ (fun y => ⟪σ y, τ y⟫_ℂ) x v =
      ⟪fderiv ℝ σ x v + b * σ x, τ x⟫_ℂ + ⟪σ x, fderiv ℝ τ x v + b * τ x⟫_ℂ := by
  have hb' : (starRingEnd ℂ) b = -b := by
    apply Complex.ext <;> simp [hb]
  rw [((hσ.differentiable (by simp) x).hasFDerivAt.inner ℂ
    (hτ.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    RCLike.inner_apply, map_add, map_mul, hb']
  ring

/-- **The prequantum connections of the trivial line bundle.** -/
theorem exists_cov_eq_iff (a : E → E →L[ℝ] ℂ) :
    (∃ P : PrequantumConnection 𝓘(ℝ, E) (Trivial E ℂ) Ω, ∀ σ : E → ℂ, ContDiff ℝ ∞ σ →
        ∀ x v : E, P.cov σ x v = fderiv ℝ σ x v + a x v * σ x) ↔
      ContDiff ℝ ∞ a ∧ (∀ x v, (a x v).re = 0) ∧
        ∀ x v w : E, fderiv ℝ a x v w - fderiv ℝ a x w v = -(I * Ω x v w) := by
  refine ⟨fun ⟨P, hP⟩ => conditions_of_cov_eq P hP, fun ⟨has, hre, hd⟩ => ?_⟩
  let A : E → E →L[ℝ] ℂ →L[ℝ] ℂ := fun x => (ContinuousLinearMap.mul ℝ ℂ).comp (a x)
  have hA : ContDiff ℝ ∞ A := contDiff_const.clm_comp has
  have hcov : ∀ (σ : E → ℂ) (x v : E),
      connectionOfForm A σ x v = fderiv ℝ σ x v + a x v * σ x := fun σ x v => rfl
  have hsmul : ∀ (c : ℂ) (σ : E → ℂ), ContDiff ℝ ∞ σ → ∀ x v : E,
      fderiv ℝ (c • σ) x v + a x v * (c * σ x) = c * (fderiv ℝ σ x v + a x v * σ x) :=
    fun c σ hσ x v => by
      rw [fderiv_const_smul (hσ.differentiable (by simp) x), smul_apply, smul_eq_mul]
      ring
  refine ⟨{ cov := connectionOfForm A
            contMDiff_cov := contMDiffCovariantDerivative_connectionOfForm hA
            finrank_eq_one := fun _ => Module.finrank_self ℂ
            contMDiff_smul := fun c σ hσ =>
              contMDiff_section_iff.2 ((contMDiff_section_iff.1 hσ).const_smul c)
            cov_smul := fun c σ hσ x v => hsmul c σ (contMDiff_section_iff.1 hσ) x v
            contMDiff_inner := fun σ τ hσ hτ => contMDiff_iff_contDiff.2
              (ContDiff.inner ℂ (contMDiff_section_iff.1 hσ) (contMDiff_section_iff.1 hτ))
            cov_inner := fun σ τ hσ hτ x v => by
              rw [mfderiv_eq_fderiv]
              exact fderiv_inner (contMDiff_section_iff.1 hσ) (contMDiff_section_iff.1 hτ)
                (hre x v) x v
            curvature := fun σ X Y hσ hX hY x => ?_ }, fun σ _ x v => hcov σ x v⟩
  have h := connectionOfForm_curvature (A := A) (X := X) (Y := Y) (σ := σ) (x := x)
    (hA.differentiable (by simp) x) ((contMDiff_vectorField_iff.1 hX).differentiable (by simp) x)
    ((contMDiff_vectorField_iff.1 hY).differentiable (by simp) x)
    ((contMDiff_section_iff.1 hσ).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  refine h.trans ?_
  have hf : ∀ (v w : E) (z : ℂ), fderiv ℝ (fun y => A y w z) x v = fderiv ℝ a x v w * z :=
    fun v w z => by
      have h := ((has.differentiable (by simp) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const w x)).mul_const z
      change fderiv ℝ (fun y => a y w * z) x v = _
      rw [h.fderiv]
      simp [mul_comm]
  have hk : ∀ (v w : E) (z : ℂ), fderiv ℝ (fun y => A y w z) x v - fderiv ℝ (fun y => A y v z) x w +
      a x v * (a x w * z) - a x w * (a x v * z) = -(I * Ω x v w) * z := fun v w z => by
    rw [hf, hf]
    linear_combination z * hd x v w
  exact hk (X x) (Y x) (σ x)

end Checks.TrivialPrequantum

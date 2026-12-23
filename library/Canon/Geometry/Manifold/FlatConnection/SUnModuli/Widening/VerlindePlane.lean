import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Bundle VectorField Complex Manifold ContinuousLinearMap
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FlatConnection.SUnModuli.Widening.VerlindePlane

/-- `∞ ≠ 0` in `WithTop ℕ∞`. -/
lemma infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by
  simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]

/-- Multiplication by `i` on `ℂ`, as a real linear map. -/
def mulI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ

@[simp] lemma mulI_apply (v : ℂ) : mulI v = Complex.I * v := rfl

/-- The flat area form `(v, w) ↦ Im(v̄ w) = ⟪i v, w⟫_ℝ` on `ℂ`. -/
def flatFormC : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (innerSL ℝ (E := ℂ)).comp mulI

/-- The flat area form as a field of bilinear forms on the tangent spaces of `ℂ`. -/
def flatForm (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := flatFormC

lemma flatFormC_apply (v w : ℂ) : flatFormC v w = v.re * w.im - v.im * w.re := by
  change ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

lemma mvfderiv_eq_fderiv (g : ℂ → ℝ) (x : ℂ) : mvfderiv 𝓘(ℝ, ℂ) g x = fderiv ℝ g x := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  rfl

lemma lieBracketWithin_univ_apply (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ X Y .univ x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [lieBracketWithin_univ, lieBracket_eq]

lemma mlieBracket_apply (X Y : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z) (x : ℂ) :
    mlieBracket 𝓘(ℝ, ℂ) X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact lieBracketWithin_univ_apply X Y x

lemma nijenhuis_mulI (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ (fun y => Complex.I * X y) (fun y => Complex.I * Y y) .univ x -
      Complex.I * lieBracketWithin ℝ (fun y => Complex.I * X y) Y .univ x -
      Complex.I * lieBracketWithin ℝ X (fun y => Complex.I * Y y) .univ x -
      lieBracketWithin ℝ X Y .univ x = 0 := by
  have h (Z : ℂ → ℂ) : fderiv ℝ (fun y => Complex.I * Z y) x = Complex.I • fderiv ℝ Z x := by
    rw [show (fun y => Complex.I * Z y) = Complex.I • Z from rfl, fderiv_const_smul_field]; rfl
  simp only [lieBracketWithin_univ, lieBracket_eq, h, smul_apply, smul_eq_mul]
  linear_combination (fderiv ℝ X x (Y x) - fderiv ℝ Y x (X x)) * I_mul_I

attribute [local instance] Complex.finrank_real_complex_fact

/-- The area form `dx ∧ dy` on `ℂ` as a continuous alternating map. -/
def areaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.orientation.volumeForm.mkContinuous 1 fun m => by
    simpa only [Real.norm_eq_abs, one_mul] using Complex.orientation.abs_volumeForm_apply_le m

lemma areaForm_apply (v w : ℂ) : areaForm ![v, w] = v.re * w.im - v.im * w.re := by
  change Complex.orientation.volumeForm ![v, w] = _
  rw [← Complex.orientation.areaForm_to_volumeForm, Complex.areaForm]
  simp only [mul_im, conj_re, conj_im]; ring

/-- Every alternating 3-form on the real plane `ℂ` vanishes. -/
lemma alternating_three_eq_zero (f : ℂ [⋀^Fin 3]→L[ℝ] ℝ) : f = 0 := by
  ext v
  have hv : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [Complex.finrank_real_complex, Fintype.card_fin] at this
    omega
  exact f.toAlternatingMap.map_linearDependent v hv

/-- `dx ∧ dy` as a symplectic form on `ℂ`. -/
def flatSymplectic : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun _ := areaForm
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun _ => areaForm) x = fun _ => areaForm := by
      funext y
      have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
        exact mfderiv_id
      simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ, hm]
      rfl
    rw [h]
    exact contDiffWithinAt_const
  closed x := alternating_three_eq_zero _
  nondegenerate x (v : ℂ) hv := by
    have h := hv (Complex.I * v)
    change areaForm ![v, Complex.I * v] = 0 at h
    rw [areaForm_apply] at h
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add] at h
    show v = (0 : ℂ)
    exact Complex.ext (by rw [zero_re]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])
      (by rw [zero_im]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])

/-- The flat Kähler structure `(ℂ, dx ∧ dy, i)`. -/
def flatKahler : KahlerStructure 𝓘(ℝ, ℂ) flatForm where
  J _ := mulI
  contMDiff_J X hX := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
    exact mulI.contDiff.comp hX
  J_J x (v : ℂ) := by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  symplecticForm := flatSymplectic
  symplecticForm_apply x (v w : ℂ) := by
    change areaForm ![v, w] = flatFormC v w
    rw [areaForm_apply, flatFormC_apply]
  Ω_J x (v w : ℂ) := by
    change flatFormC (Complex.I * v) (Complex.I * w) = flatFormC v w
    simp only [flatFormC_apply, mul_re, mul_im, I_re, I_im]; ring
  Ω_pos x (v : ℂ) hv := by
    change 0 < flatFormC v (Complex.I * v)
    rw [flatFormC_apply]
    simp only [mul_re, mul_im, I_re, I_im]
    have := Complex.normSq_pos.mpr (show v ≠ 0 from hv)
    rw [Complex.normSq_apply] at this
    nlinarith
  nijenhuis X Y hX hY x := by
    simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact nijenhuis_mulI X Y x

/-- Sections of the trivial line bundle `ℂ × ℂ → ℂ`: `T% σ` is differentiable at `x` iff `σ` is. -/
lemma mdifferentiableAt_trivial_iff {σ : Π z : ℂ, Trivial ℂ ℂ z} {x : ℂ} :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun z => TotalSpace.mk' ℂ z (σ z)) x ↔
      DifferentiableAt ℝ (σ : ℂ → ℂ) x := by
  rw [mdifferentiableAt_section]
  simp [mdifferentiableAt_iff_differentiableAt]

/-- Sections of the trivial line bundle `ℂ × ℂ → ℂ`: `T% σ` is `C^n` iff `σ` is. -/
lemma contMDiff_trivial_iff {n : WithTop ℕ∞} {σ : Π z : ℂ, Trivial ℂ ℂ z} :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n (fun z => TotalSpace.mk' ℂ z (σ z)) ↔
      ContDiff ℝ n (σ : ℂ → ℂ) := by
  refine ⟨fun h => contDiff_iff_contDiffAt.mpr fun x => ?_, fun h x => ?_⟩
  · simpa [contMDiffAt_iff_contDiffAt] using (contMDiffAt_section x).mp (h x)
  · exact (contMDiffAt_section x).mpr (by simpa [contMDiffAt_iff_contDiffAt] using h.contDiffAt)

/-- Product rule for `y ↦ Dσ(y)(Y y)`. -/
lemma fderiv_fderiv_clm_apply {σ Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hY : ContDiff ℝ ∞ Y)
    (x v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x v =
      fderiv ℝ (fderiv ℝ σ) x v (Y x) + fderiv ℝ σ x (fderiv ℝ Y x v) := by
  have hσ' : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (contDiff_infty_iff_fderiv.mp hσ).2.differentiable (by simp) x
  rw [(hσ'.hasFDerivAt.clm_apply (hY.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- `d⟨σ, τ⟩ = ⟨dσ, τ⟩ + ⟨σ, dτ⟩` for smooth `σ`, `τ : ℂ → ℂ`. -/
lemma flat_inner {σ τ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) (x v : ℂ) :
    fderiv ℝ (fun y => ⟪σ y, τ y⟫_ℂ) x v = ⟪fderiv ℝ σ x v, τ x⟫_ℂ + ⟪σ x, fderiv ℝ τ x v⟫_ℂ := by
  rw [((hσ.differentiable (by simp) x).hasFDerivAt.inner ℂ
    (hτ.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  rw [add_comm]

/-- `d` is flat: `∇_X∇_Y σ − ∇_Y∇_X σ − ∇_{[X,Y]} σ = 0` (symmetry of `D²σ`). -/
lemma flat_curvature {σ X Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x (X x) -
      fderiv ℝ (fun y => fderiv ℝ σ y (X y)) x (Y x) -
      fderiv ℝ σ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) = 0 := by
  have hs := (hσ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [fderiv_fderiv_clm_apply hσ hY, fderiv_fderiv_clm_apply hσ hX, map_sub]
  linear_combination hs

/-- The connection `∇_v σ = Dσ(v) + i α(x, v) σ` on the trivial line bundle `ℂ × ℂ → ℂ`, for a
real bilinear form `α`. -/
def twistCov (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Trivial ℂ ℂ) where
  toFun σ x := fderiv ℝ (σ : ℂ → ℂ) x + (α x).smulRight (Complex.I * σ x)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ => by
        have h := fderiv_add (mdifferentiableAt_trivial_iff.mp hσ)
          (mdifferentiableAt_trivial_iff.mp hσ')
        ext v
        change fderiv ℝ ((σ : ℂ → ℂ) + σ') x v + α x v • (Complex.I * (σ x + σ' x)) =
          (fderiv ℝ (σ : ℂ → ℂ) x v + α x v • (Complex.I * σ x)) +
            (fderiv ℝ (σ' : ℂ → ℂ) x v + α x v • (Complex.I * σ' x))
        rw [h, add_apply, mul_add, smul_add]
        abel
      leibniz := fun {σ g x} hσ hg _ => by
        have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hg)
          (mdifferentiableAt_trivial_iff.mp hσ)
        rw [mvfderiv_eq_fderiv]
        ext v
        change fderiv ℝ (g • (σ : ℂ → ℂ)) x v + α x v • (Complex.I * (g x • σ x)) =
          g x • (fderiv ℝ (σ : ℂ → ℂ) x v + α x v • (Complex.I * σ x)) +
            fderiv ℝ g x v • σ x
        rw [h, add_apply, smul_apply, smulRight_apply]
        simp only [Complex.real_smul]
        ring }

lemma twistCov_apply (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ) :
    twistCov α σ x v = fderiv ℝ (σ : ℂ → ℂ) x v + (α x v : ℂ) * (Complex.I * σ x) := by
  change fderiv ℝ (σ : ℂ → ℂ) x v + α x v • (Complex.I * σ x) = _
  rw [Complex.real_smul]

/-- `∇ = d + i α` is smooth: it maps smooth sections to smooth `1`-forms. -/
theorem twistCov_contMDiff (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    CovariantDerivative.ContMDiffCovariantDerivative (twistCov α) ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space, id_comp]
  rw [contMDiff_trivial_iff] at hσ
  have h : ContDiff ℝ ∞ fun x => fderiv ℝ (σ : ℂ → ℂ) x + (α x).smulRight (Complex.I * σ x) :=
    (hσ.fderiv_right le_rfl).add (α.contDiff.smulRight (contDiff_const.mul hσ))
  exact (h.contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ContinuousLinearMap.comp_id _)

/-- The derivative of `y ↦ ∇_{Y y} σ` for `∇ = d + i α`. -/
lemma fderiv_twist_apply (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {σ Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (hY : ContDiff ℝ ∞ Y) (x u : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y) + (α y (Y y) : ℂ) * (Complex.I * σ y)) x u =
      fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x u +
        ((α u (Y x) + α x (fderiv ℝ Y x u) : ℝ) : ℂ) * (Complex.I * σ x) +
        (α x (Y x) : ℂ) * (Complex.I * fderiv ℝ σ x u) := by
  have hσ' : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (contDiff_infty_iff_fderiv.mp hσ).2.differentiable infty_ne_zero x
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ σ y (Y y)) x :=
    hσ'.clm_apply (hY.differentiable infty_ne_zero x)
  have hc : HasFDerivAt (fun y => α y (Y y)) ((α x).comp (fderiv ℝ Y x) + α.flip (Y x)) x :=
    α.hasFDerivAt.clm_apply (hY.differentiable infty_ne_zero x).hasFDerivAt
  have hc' : HasFDerivAt (fun y => ((α y (Y y) : ℝ) : ℂ))
      (ofRealCLM.comp ((α x).comp (fderiv ℝ Y x) + α.flip (Y x))) x :=
    ofRealCLM.hasFDerivAt.comp x hc
  have hf : HasFDerivAt (fun y => Complex.I * σ y) (Complex.I • fderiv ℝ σ x) x :=
    (hσ.differentiable infty_ne_zero x).hasFDerivAt.const_mul Complex.I
  have h2 := hc'.fun_mul hf
  rw [fderiv_fun_add h1 h2.differentiableAt, add_apply, h2.fderiv]
  simp only [add_apply, smul_apply, comp_apply, flip_apply, ofRealCLM_apply, smul_eq_mul,
    ofReal_add]
  ring

/-- The curvature of `∇ = d + i α` on the plane: `F_∇(X, Y) = i (α(X, Y) − α(Y, X))`. -/
lemma twist_curvature (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {σ X Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    twistCov α (fun y => twistCov α σ y (Y y)) x (X x) -
      twistCov α (fun y => twistCov α σ y (X y)) x (Y x) -
      twistCov α σ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) =
      ((α (X x) (Y x) - α (Y x) (X x) : ℝ) : ℂ) * (Complex.I * σ x) := by
  have eY : (fun y => twistCov α σ y (Y y)) =
      fun y => fderiv ℝ σ y (Y y) + (α y (Y y) : ℂ) * (Complex.I * σ y) :=
    funext fun y => twistCov_apply α σ y (Y y)
  have eX : (fun y => twistCov α σ y (X y)) =
      fun y => fderiv ℝ σ y (X y) + (α y (X y) : ℂ) * (Complex.I * σ y) :=
    funext fun y => twistCov_apply α σ y (X y)
  rw [twistCov_apply α (fun y => twistCov α σ y (Y y)),
    twistCov_apply α (fun y => twistCov α σ y (X y)), eY, eX, fderiv_twist_apply α hσ hY,
    fderiv_twist_apply α hσ hX]
  have hflat := flat_curvature hσ hX hY x
  simp only [twistCov_apply, map_sub, ofReal_sub, ofReal_add] at hflat ⊢
  linear_combination hflat

/-- `d⟨σ, τ⟩ = ⟨∇σ, τ⟩ + ⟨σ, ∇τ⟩` for `∇ = d + i α` on the plane (`i α` is imaginary). -/
lemma twist_inner (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {σ τ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (hτ : ContDiff ℝ ∞ τ) (x v : ℂ) :
    fderiv ℝ (fun y => ⟪σ y, τ y⟫_ℂ) x v =
      ⟪fderiv ℝ σ x v + α x v • (Complex.I * σ x), τ x⟫_ℂ +
        ⟪σ x, fderiv ℝ τ x v + α x v • (Complex.I * τ x)⟫_ℂ := by
  rw [flat_inner hσ hτ x v, inner_add_left, inner_add_right, Complex.real_smul,
    Complex.real_smul]
  simp only [RCLike.inner_apply, map_mul, conj_ofReal, conj_I]
  ring

/-- `∇(cσ) = c∇σ` for `∇ = d + i α` on the plane. -/
lemma twist_smul (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (c x v : ℂ) :
    fderiv ℝ (c • σ) x v + α x v • (Complex.I * (c * σ x)) =
      c * (fderiv ℝ σ x v + α x v • (Complex.I * σ x)) := by
  rw [fderiv_const_smul (hσ.differentiable infty_ne_zero x), smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.real_smul]
  ring

/-- The prequantum connection `∇ = d + i α` on the trivial line bundle over the plane, for a
form `Ω` with `Ω(v, w) = α(w, v) − α(v, w)`. -/
def twistPrequantum (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (Ω : Π x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ)
    (hΩ : ∀ x v w, Ω x v w = α w v - α v w) : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω where
  cov := twistCov α
  contMDiff_cov := twistCov_contMDiff α
  finrank_eq_one _ := Module.finrank_self ℂ
  contMDiff_smul c σ hσ := by
    rw [contMDiff_trivial_iff] at hσ ⊢
    exact hσ.const_smul c
  cov_smul c σ hσ x v := by
    rw [contMDiff_trivial_iff] at hσ
    exact twist_smul α hσ c x v
  contMDiff_inner σ τ hσ hτ := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [contMDiff_iff_contDiff]
    exact hσ.inner ℂ hτ
  cov_inner σ τ hσ hτ x v := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [mfderiv_eq_fderiv]
    exact twist_inner α hσ hτ x v
  curvature σ X Y hσ hX hY x := by
    rw [contMDiff_trivial_iff] at hσ
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    rw [mlieBracket_apply, hΩ]
    refine (twist_curvature α hσ hX hY x).trans ?_
    change _ = (-(Complex.I * ((α (Y x) (X x) - α (X x) (Y x) : ℝ) : ℂ))) * σ x
    push_cast
    ring

/-- The form `α(u, w) = ½ (Im u Re w − Re u Im w)`: `i α(x, ·) = (i/2)(y dx − x dy)`. -/
def gaussAlpha : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • reCLM.smulRight imCLM + (1 / 2 : ℝ) • imCLM.smulRight reCLM

lemma gaussAlpha_apply (u w : ℂ) :
    gaussAlpha u w = -(1 / 2) * (u.re * w.im) + 1 / 2 * (u.im * w.re) := by
  simp only [gaussAlpha, add_apply, smul_apply, smulRight_apply, reCLM_apply, imCLM_apply,
    smul_eq_mul]

/-- `D|z|²(y) v = 2 Re(ȳ v)`. -/
lemma fderiv_normSq_apply (y v : ℂ) :
    fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) y v = 2 * (y.re * v.re + y.im * v.im) := by
  have h : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2)
      (2 • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ ℂ)) y := (hasFDerivAt_id y).norm_sq
  rw [h.fderiv]
  simp [Complex.inner, mul_re, conj_re, conj_im]; ring

/-- `D e^{c|z|²}(x) v = 2c e^{c|x|²} (Re x Re v + Im x Im v)`. -/
lemma fderiv_gauss_apply (c : ℝ) (x v : ℂ) :
    fderiv ℝ (fun z : ℂ => ((Real.exp (c * ‖z‖ ^ 2) : ℝ) : ℂ)) x v =
      ((Real.exp (c * ‖x‖ ^ 2) * (2 * c * (x.re * v.re + x.im * v.im)) : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) x) x :=
    ((contDiff_norm_sq ℝ).differentiable infty_ne_zero x).hasFDerivAt
  have h2 := ofRealCLM.hasFDerivAt.comp x ((h1.const_mul c).exp)
  rw [show fderiv ℝ (fun z : ℂ => ((Real.exp (c * ‖z‖ ^ 2) : ℝ) : ℂ)) x =
    fderiv ℝ (ofRealCLM ∘ fun z : ℂ => Real.exp (c * ‖z‖ ^ 2)) x from rfl, h2.fderiv]
  simp only [comp_apply, ofRealCLM_apply, smul_apply, smul_eq_mul, fderiv_normSq_apply]
  push_cast
  ring

/-- Widening witness: on the flat Kähler plane `(ℂ, dx ∧ dy, i)` there is, at level `1`, a
prequantum connection whose space of holomorphic sections contains the nonzero Gaussian
`e^{−|z|²/4}`, although `ℂ`, unlike a moduli space, is not compact.
Catalogue: qt-def-verlinde-bundle. -/
theorem gaussian_mem_holomorphicSections_plane :
    (∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) (((1 : ℕ+) : ℝ) • flatForm),
      (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∈
          holomorphicSections flatKahler P) ∧
      (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ≠ 0 ∧
      ¬ CompactSpace ℂ := by
  have hΩ : ∀ (x : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      (((1 : ℕ+) : ℝ) • flatForm) x v w = gaussAlpha w v - gaussAlpha v w := by
    intro x (v : ℂ) (w : ℂ)
    change ((1 : ℕ+) : ℝ) * flatFormC v w = gaussAlpha w v - gaussAlpha v w
    rw [show ((1 : ℕ+) : ℝ) = 1 by norm_num, one_mul, flatFormC_apply, gaussAlpha_apply,
      gaussAlpha_apply]
    ring
  have hmem : (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∈
      holomorphicSections flatKahler (twistPrequantum gaussAlpha _ hΩ) := by
    refine ⟨contMDiff_trivial_iff.mpr (ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))), fun x (v : ℂ) => ?_⟩
    change twistCov gaussAlpha _ x (Complex.I * v) = Complex.I * twistCov gaussAlpha _ x v
    rw [twistCov_apply, twistCov_apply, fderiv_gauss_apply, fderiv_gauss_apply, gaussAlpha_apply,
      gaussAlpha_apply]
    apply Complex.ext <;>
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im] <;>
      ring
  refine ⟨⟨twistPrequantum gaussAlpha _ hΩ, hmem⟩, fun h => ?_,
    fun _ => noncompact_univ ℂ isCompact_univ⟩
  have h0 := congrFun h 0
  simp at h0

end FlatConnection.SUnModuli.Widening.VerlindePlane

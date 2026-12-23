import Canon.Geometry.Manifold.FlatConnection.SUnModuli.Sanity

noncomputable section

namespace FlatConnection.SUnModuli.FurtherChecks

open Bundle VectorField Complex FlatConnection Manifold
open scoped Manifold ContDiff InnerProductSpace Real

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I]

/-- Dictionary: a Hermitian line bundle `L` with a smooth, `ℂ`-linear connection `∇` compatible
with a smooth Hermitian metric, whose curvature is the page's `(√−1/2π) ω`, read with
`F_∇(X, Y) = ∇_X∇_Y − ∇_Y∇_X − ∇_{[X,Y]}`, is exactly a `PrequantumConnection` for
`Ω = −(1/2π) ω`: `∇` is the connection of such a term iff it satisfies each of these laws.
Catalogue: qt-con-prequantum-line-bundle-on-a-symplectic-manifold. -/
theorem exists_prequantumConnection_iff_source (cov : CovariantDerivative I ℂ L)
    (om : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∃ P : PrequantumConnection I L ((-(1 / (2 * π))) • om), P.cov = cov) ↔
      (CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
        (∀ x, Module.finrank ℂ (L x) = 1) ∧
        (∀ (c : ℂ) (σ : Π x, L x),
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (σ x)) →
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x ((c • σ) x))) ∧
        (∀ (c : ℂ) (σ : Π x, L x),
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (σ x)) →
          ∀ x v, cov (c • σ) x v = c • cov σ x v) ∧
        (∀ σ τ : Π x, L x,
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (σ x)) →
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (τ x)) →
          ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => ⟪σ y, τ y⟫_ℂ) ∧
        (∀ σ τ : Π x, L x,
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (σ x)) →
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (τ x)) → ∀ x v,
          mfderiv I 𝓘(ℝ, ℂ) (fun y => ⟪σ y, τ y⟫_ℂ) x v =
            ⟪cov σ x v, τ x⟫_ℂ + ⟪σ x, cov τ x v⟫_ℂ) ∧
        (∀ (σ : Π x, L x) (X Y : Π x : M, TangentSpace I x),
          ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (σ x)) →
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x, cov (fun y => cov σ y (Y y)) x (X x) -
            cov (fun y => cov σ y (X y)) x (Y x) - cov σ x (mlieBracket I X Y x) =
            ((Complex.I / (2 * π)) * om x (X x) (Y x)) • σ x)) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P.contMDiff_cov, P.finrank_eq_one, P.contMDiff_smul, P.cov_smul, P.contMDiff_inner,
      P.cov_inner, (Sanity.prequantum_curvature_law_iff_source P.cov om).mp P.curvature⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨cov, h1, h2, h3, h4, h5, h6,
      (Sanity.prequantum_curvature_law_iff_source cov om).mpr h7⟩, rfl⟩

end FlatConnection.SUnModuli.FurtherChecks

namespace FlatConnection.SUnModuli.FurtherChecks.Plane

open Bundle VectorField Complex FlatConnection Manifold ContinuousLinearMap
open FlatConnection.SUnModuli.Sanity.FubiniStudy FlatConnection.SUnModuli.Sanity.Conformal
open scoped Manifold ContDiff InnerProductSpace Real

/-- `∞ ≠ 0` in `WithTop ℕ∞`. -/
lemma infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by
  simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]

/-- The connection `∇_v σ = Dσ(v) + i α(x, v) σ` on the trivial line bundle `ℂ × ℂ → ℂ`, for a
real bilinear form `α`: its connection form in the frame `1` is `i α(x, ·)`. -/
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
instance twistCov_contMDiff (α : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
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

/-- The form `α(u, w) = (1/2π) Re u Im w`: `i α(x, ·) = (i/2π) x dy`. -/
def sourceAlpha : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (1 / (2 * π)) • reCLM.smulRight imCLM

lemma sourceAlpha_apply (u w : ℂ) : sourceAlpha u w = 1 / (2 * π) * (u.re * w.im) := by
  simp only [sourceAlpha, smul_apply, smulRight_apply, reCLM_apply, imCLM_apply, smul_eq_mul]

/-- The form `α(u, w) = ½ (Im u Re w − Re u Im w)`: `i α(x, ·) = (i/2)(y dx − x dy)`. -/
def gaussAlpha : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • reCLM.smulRight imCLM + (1 / 2 : ℝ) • imCLM.smulRight reCLM

lemma gaussAlpha_apply (u w : ℂ) :
    gaussAlpha u w = -(1 / 2) * (u.re * w.im) + 1 / 2 * (u.im * w.re) := by
  simp only [gaussAlpha, add_apply, smul_apply, smulRight_apply, reCLM_apply, imCLM_apply,
    smul_eq_mul]

lemma cfForm_one_apply (x v w : ℂ) :
    cfFormC (fun _ => (1 : ℝ)) x v w = v.re * w.im - v.im * w.re := by
  rw [cfForm_apply, one_mul]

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

/-- Frame sign check: on the plane with `ω = dx ∧ dy`, the connection
`∇ = d + (i/2π) x dy` on the trivial line bundle, whose curvature is the page's `(√−1/2π) ω`, is
the connection of a `PrequantumConnection` for `Ω = −ω/2π`, and of none for `Ω = ω`.
Catalogue: qt-con-prequantum-line-bundle-on-a-symplectic-manifold. -/
theorem plane_source_connection_sign :
    (∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ)
        ((-(1 / (2 * π))) • cfForm fun _ => (1 : ℝ)),
      ∀ (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ),
        P.cov σ x v = fderiv ℝ (σ : ℂ → ℂ) x v + Complex.I / (2 * π) * x.re * v.im * σ x) ∧
    ¬ ∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) (cfForm fun _ => (1 : ℝ)),
      ∀ (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ),
        P.cov σ x v = fderiv ℝ (σ : ℂ → ℂ) x v + Complex.I / (2 * π) * x.re * v.im * σ x := by
  have hΩ : ∀ (x : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      ((-(1 / (2 * π))) • cfForm fun _ => (1 : ℝ)) x v w = sourceAlpha w v - sourceAlpha v w := by
    intro x (v : ℂ) (w : ℂ)
    change -(1 / (2 * π)) * cfFormC (fun _ => (1 : ℝ)) x v w = sourceAlpha w v - sourceAlpha v w
    rw [cfForm_one_apply, sourceAlpha_apply, sourceAlpha_apply]
    ring
  have hcov : ∀ (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ), twistCov sourceAlpha σ x v =
      fderiv ℝ (σ : ℂ → ℂ) x v + Complex.I / (2 * π) * x.re * v.im * σ x := by
    intro σ x v
    rw [twistCov_apply, sourceAlpha_apply]
    push_cast
    ring
  refine ⟨⟨twistPrequantum sourceAlpha _ hΩ, hcov⟩, ?_⟩
  rintro ⟨P, hP⟩
  have e : ∀ (σ : Π z : ℂ, Trivial ℂ ℂ z) (x v : ℂ), P.cov σ x v = twistCov sourceAlpha σ x v :=
    fun σ x v => (hP σ x v).trans (hcov σ x v).symm
  have hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x ((fun _ => (1 : ℂ)) x : Trivial ℂ ℂ x)) :=
    contMDiff_trivial_iff.mpr contDiff_const
  have h := P.curvature _ (fun _ => (1 : ℂ)) (fun _ => Complex.I) hσ
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) 0
  have h' := (twistPrequantum sourceAlpha _ hΩ).curvature _ (fun _ => (1 : ℂ))
    (fun _ => Complex.I) hσ (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) 0
  have e' : ∀ (σ : Π z : ℂ, Trivial ℂ ℂ z) (x : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      P.cov σ x v = twistCov sourceAlpha σ x v :=
    fun σ x v => e σ x v
  simp only [e, e'] at h
  have h'' := h.symm.trans h'
  change (-(Complex.I * (cfFormC (fun _ => (1 : ℝ)) 0 1 Complex.I : ℂ))) • (1 : ℂ) =
    (-(Complex.I * ((-(1 / (2 * π))) * cfFormC (fun _ => (1 : ℝ)) 0 1 Complex.I : ℝ))) •
      (1 : ℂ) at h''
  rw [cfForm_one_apply] at h''
  have him := congrArg Complex.im h''
  simp only [one_re, one_im, I_re, I_im, mul_one, mul_zero, sub_zero, smul_eq_mul, neg_im,
    mul_im, ofReal_re, ofReal_im, one_mul] at him
  have hπ := Real.pi_pos
  field_simp at him
  nlinarith

/-- Positivity check in a frame: on the plane with `ω = dx ∧ dy` and `J = i` (so `ω(v, Jv) > 0`),
the library's normalisation `F_∇ = −iω` is met by `∇ = d + (i/2)(y dx − x dy)`, and for it the
Gaussian `e^{−|z|²/4}` is a holomorphic section: `∇_{Jv} s = i ∇_v s`.
Not claimed: positivity of a bundle in general; that `e^{−|z|²/4}` decays is read off its formula.
Catalogue: qt-con-prequantum-line-bundle-on-a-symplectic-manifold. -/
theorem gaussian_mem_holomorphicSections_plane :
    ∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) (cfForm fun _ => (1 : ℝ)),
      (fun z => ((Real.exp (-(1 / 4) * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∈
        holomorphicSections
          (cfKahler (ρ := fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos) P := by
  have hΩ : ∀ (x : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      (cfForm fun _ => (1 : ℝ)) x v w = gaussAlpha w v - gaussAlpha v w := by
    intro x (v : ℂ) (w : ℂ)
    change cfFormC (fun _ => (1 : ℝ)) x v w = gaussAlpha w v - gaussAlpha v w
    rw [cfForm_one_apply, gaussAlpha_apply, gaussAlpha_apply]
    ring
  refine ⟨twistPrequantum gaussAlpha _ hΩ, contMDiff_trivial_iff.mpr
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))),
    fun x (v : ℂ) => ?_⟩
  change twistCov gaussAlpha _ x (Complex.I * v) = Complex.I * twistCov gaussAlpha _ x v
  rw [twistCov_apply, twistCov_apply, fderiv_gauss_apply, fderiv_gauss_apply, gaussAlpha_apply,
    gaussAlpha_apply]
  apply Complex.ext <;>
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im] <;>
    ring

/-- Frame sign check, the other sign: with the same `J = i`, a `PrequantumConnection` for
`Ω = −ω` (`∇ = d − (i/2)(y dx − x dy)`) has `e^{|z|²/4}`, not `e^{−|z|²/4}`, as its holomorphic
frame of this form.
Not claimed: that no decaying holomorphic section exists for `Ω = −ω`.
Catalogue: qt-con-prequantum-line-bundle-on-a-symplectic-manifold. -/
theorem growing_mem_holomorphicSections_plane_neg :
    ∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) (-cfForm fun _ => (1 : ℝ)),
      (fun z => ((Real.exp (1 / 4 * ‖z‖ ^ 2) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∈
        holomorphicSections
          (cfKahler (ρ := fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos) P := by
  have hΩ : ∀ (x : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) x),
      (-cfForm fun _ => (1 : ℝ)) x v w = (-gaussAlpha) w v - (-gaussAlpha) v w := by
    intro x (v : ℂ) (w : ℂ)
    change -cfFormC (fun _ => (1 : ℝ)) x v w = -gaussAlpha w v - -gaussAlpha v w
    rw [cfForm_one_apply, gaussAlpha_apply, gaussAlpha_apply]
    ring
  refine ⟨twistPrequantum (-gaussAlpha) _ hΩ, contMDiff_trivial_iff.mpr
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))),
    fun x (v : ℂ) => ?_⟩
  change twistCov (-gaussAlpha) _ x (Complex.I * v) = Complex.I * twistCov (-gaussAlpha) _ x v
  rw [twistCov_apply, twistCov_apply, fderiv_gauss_apply, fderiv_gauss_apply]
  simp only [neg_apply, gaussAlpha_apply]
  apply Complex.ext <;>
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, ofReal_neg,
      neg_re, neg_im] <;>
    ring

end FlatConnection.SUnModuli.FurtherChecks.Plane

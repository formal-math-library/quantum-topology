/-
The linearised operator of a spin-c structure is the one of the frame model.
-/
import Canon.Lemmas.Checks.SeibergWitten.Equations
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.SeibergWitten.Linearization

/-!
# The linearised operator on the spinor bundle

Let `S` be the spinor bundle of a spin-c structure on a three-manifold with an orthonormal frame.
The linearised Seiberg-Witten operator with gauge fixing of a section of `S` and a spin-c
connection acts on a section of `S`, an imaginary valued one-form and an imaginary valued function.
In the frame model it is `SeibergWitten.linearizationSymbol`, applied to the jet of the triple, and
on a closed manifold `SeibergWitten.linearization`.

## Main definitions and results

* `Checks.SeibergWitten.linearizedOperator he c cov s φ θ f`: the linearised operator.
* `Checks.SeibergWitten.integral_codifferential_mul`: the codifferential in it is the formal adjoint
  of the derivative of functions.
* `Checks.SeibergWitten.IsGaugeField.linearizationSymbol_eq`: the operator of the frame model.
* `Checks.SeibergWitten.IsGaugeField.linearization_variation`: the same on classes of functions.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten MeasureTheory Manifold.FrameHodge
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The linearised Seiberg-Witten operator with gauge fixing `T_(s,A)` at the point `x`, for the
section `s` and the spin-c connection `A = cov`, on the section `φ`, the one-form `i θ` and the
function `i f`: the triple of the spinor `D_A φ + (1/2) c(i θ) s - i f s`, of the one-form
`q(s, φ) - ∗d(i θ) + 2 d(i f)` and of the function `2 d*(i θ) - i Im ⟨φ, s⟩`.  The one-form is given
by its components in the orthonormal frame `e`, and it and the function are divided by `i`. -/
def linearizedOperator (he : IsLocalFrameOn I E ∞ e univ)
    (c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x)
    (cov : ComplexVectorBundle.Connection I F S) (s φ : (x : M) → S x)
    (θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (f : M → ℝ) (x : M) :
    S x × (Fin 3 → ℝ) × ℝ :=
  (∑ i, c x (e i x) (cov.toFun φ x (e i x)) +
      (1 / 2 : ℝ) • Complex.I • c x (∑ i, θ x ![e i x] • e i x) (s x) - f x • Complex.I • s x,
    fun k => -(1 / 2) * (⟪φ x, c x (e k x) (s x)⟫_ℂ).im -
      extDeriv I θ x ![e (k + 1) x, e (k + 2) x] + 2 * frameDeriv e k f x,
    2 * codifferential he (fun i y => θ y ![e i y]) x - (⟪s x, φ x⟫_ℂ).im)

variable {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {cov : ComplexVectorBundle.Connection I F S}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

/-- **The linearised operator.** -/
theorem IsGaugeField.linearizationSymbol_eq [BoundarylessManifold I M]
    (h : IsFrameModel F he c u Φ) {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ cov a)
    (s : (x : M) → S x) {φ : (x : M) → S x} (hφ : CMDiff ∞ (T% φ))
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    (Φ x).prodCongr (LinearEquiv.refl ℝ ((Fin 3 → ℝ) × ℝ))
      (linearizationSymbol he u x ((Φ x).symm (s x)) (a x)
        (((Φ x).symm (φ x), fun i => θ x ![e i x], f x),
          fun i => frameDeriv e i (fun y => ((Φ y).symm (φ y), (fun i => θ y ![e i y]), f y)) x)) =
      linearizedOperator he c cov s φ θ f x := by
  have hψ := h.contMDiff_symm hφ
  have hb : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun y => θ y ![e i y] := fun i =>
    hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
  have hθ' : ofFrame he (fun i y => θ y ![e i y]) = θ := funext fun y =>
    form_ext_frame he fun v => by
      have hv : (fun i => e (v i) y) = ![e (v 0) y] := funext fun i => by
        rw [Subsingleton.elim i 0]
        rfl
      rw [hv, ofFrame_apply_frame]
  have hcurl := fun i j => extDeriv_ofFrame_apply he hb i j x
  rw [hθ'] at hcurl
  have hJ := (hψ.prodMk_space ((contMDiff_pi_space.2 hb).prodMk_space hf) x).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 : ∀ i, (frameDeriv e i (fun y => ((Φ y).symm (φ y), (fun i => θ y ![e i y]), f y)) x).1 =
      frameDeriv e i (fun y => (Φ y).symm (φ y)) x := fun i =>
    (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) hJ).symm
  have h2 : ∀ i j,
      (frameDeriv e i (fun y => ((Φ y).symm (φ y), (fun i => θ y ![e i y]), f y)) x).2.1 j =
        frameDeriv e i (fun y => θ y ![e j y]) x := fun i j =>
    (frameDeriv_clm_apply e i ((ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))) hJ).symm
  have h3 : ∀ i,
      (frameDeriv e i (fun y => ((Φ y).symm (φ y), (fun i => θ y ![e i y]), f y)) x).2.2 =
        frameDeriv e i f x := fun i =>
    (frameDeriv_clm_apply e i ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))) hJ).symm
  have h4 := ha.sum_clifford_eq_dirac h hψ x
  simp only [LinearEquiv.apply_symm_apply] at h4
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [linearizationSymbol, linearizationSpinor, linearizedOperator, h1, h4,
      h.map_spinorSMul, h.map_clifford]
  · have h5 := h.inner_map x (clifford (Pi.single k 1) ((Φ x).symm (s x))) ((Φ x).symm (φ x))
    simp only [h.map_clifford, LinearEquiv.apply_symm_apply] at h5
    simp [linearizationSymbol, linearizationForm, linearizedOperator, h2, h3, hcurl,
      SeibergWitten.quadraticPolar_eq, ← h5, Pi.single_apply, ite_smul]
  · simp [linearizationSymbol, linearizationFunction, linearizedOperator, h2, codifferential,
      ← h.inner_map]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The codifferential is the formal adjoint of the derivative of functions.** -/
theorem integral_codifferential_mul {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : IsSmoothForm I θ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∫ x, codifferential he (fun i y => θ y ![e i y]) x * f x ∂frameVolume e =
      ∫ x, ∑ i, θ x ![e i x] * frameDeriv e i f x ∂frameVolume e := by
  have h1 := (integral_sum_frameDeriv_mul_eq_neg he (c := fun x i => θ x ![e i x]) (fun i =>
    (hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))).of_le (by simp)) hf
    (HasCompactSupport.of_compactSpace f)).2
  simp only [mul_comm (θ _ _)]
  rw [h1, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [codifferential, mul_comm])

/-- The element of `L²_1` of the frame model that belongs to the section `φ` of the spinor bundle,
the one-form `i θ` and the function `i f`. -/
def variation (h : IsFrameModel F he c u Φ) {φ : (x : M) → S x} (hφ : CMDiff ∞ (T% φ))
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) :=
  smoothJet he (F := fun x => ((Φ x).symm (φ x), (fun i => θ x ![e i x]), f x))
    ((h.contMDiff_symm hφ).prodMk_space ((contMDiff_pi_space.2 fun i =>
      hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))).prodMk_space hf))

/-- **The linearised operator on `L²_1`.** -/
theorem IsGaugeField.linearization_variation (h : IsFrameModel F he c u Φ)
    {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ cov a) {s φ : (x : M) → S x}
    (hs : CMDiff ∞ (T% s)) (hφ : CMDiff ∞ (T% φ))
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    linearization he u (fun x => ((configuration h hs ha.contMDiff).1 x).1.1)
        (fun x => ((configuration h hs ha.contMDiff).1 x).1.2) (variation h hφ hθ hf) =
      ((fun x => ((Φ x).prodCongr (LinearEquiv.refl ℝ ((Fin 3 → ℝ) × ℝ))).symm
        (linearizedOperator he c cov s φ θ f x) : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [coeFn_smoothJet he ((h.contMDiff_symm hs).prodMk_space ha.contMDiff),
    coeFn_smoothJet he ((h.contMDiff_symm hφ).prodMk_space ((contMDiff_pi_space.2 fun i =>
      hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))).prodMk_space hf))]
    with x h1 h2
  rw [← ha.linearizationSymbol_eq h s hφ hθ hf x, LinearEquiv.symm_apply_apply]
  change linearizationSymbol he u x ((configuration h hs ha.contMDiff).1 x).1.1
    ((configuration h hs ha.contMDiff).1 x).1.2 ((variation h hφ hθ hf).1 x) = _
  rw [configuration, variation, h1, h2]

end Checks.SeibergWitten

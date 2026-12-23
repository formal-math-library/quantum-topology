import Canon.Analysis.InnerProductSpace.QuantumMechanics
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Exponential

section

open scoped InnerProductSpace LinearAlgebra.Projectivization
open Complex

noncomputable section

namespace QuantumMechanics

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `ψ_t = schrodingerEvolution ħ hħ H t ψ` has a derivative `ψ'` in `t` and solves the
Schrödinger equation in the printed form `i ħ ψ' = H ψ_t` (Rowell–Wang, p. 18).
The second part uses `ħ ≠ 0`. -/
theorem schrodingerEvolution_hasDerivAt (ħ : ℝ) (hħ : 0 < ħ) (H : E →L[ℂ] E) (ψ : E) (t : ℝ) :
    ∃ ψ' : E, HasDerivAt (fun s : ℝ => schrodingerEvolution ħ hħ H s ψ) ψ' t ∧
      (I * (ħ : ℂ)) • ψ' = H (schrodingerEvolution ħ hħ H t ψ) := by
  have hne : I * (ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hħ.ne')
  refine ⟨(I * (ħ : ℂ))⁻¹ • H (schrodingerEvolution ħ hħ H t ψ), ?_, ?_⟩
  · set X : E →L[ℂ] E := (-(ħ : ℂ)⁻¹ * I) • H with hX
    have hfun : ∀ s : ℝ, schrodingerEvolution ħ hħ H s = NormedSpace.exp ((s : ℂ) • X) := by
      intro s
      rw [schrodingerEvolution, hX, smul_smul]
      congr 2
      ring
    have h1 := (hasDerivAt_exp_smul_const' X (t : ℂ)).clm_apply (hasDerivAt_const (t : ℂ) ψ)
    have h2 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    simp only [hfun]
    refine h2.congr_deriv ?_
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, map_zero, add_zero, hX,
      mul_apply_eq_comp, smul_apply, mul_inv, Complex.inv_I]
    congr 1
    ring
  · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- For a self-adjoint Hamiltonian the evolution operator is unitary. -/
theorem schrodingerEvolution_mem_unitary (ħ : ℝ) (hħ : 0 < ħ) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (t : ℝ) : schrodingerEvolution ħ hħ H t ∈ unitary (E →L[ℂ] E) := by
  have hr : IsSelfAdjoint (((-(t / ħ) : ℝ) : ℂ)) := by
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  have ha : IsSelfAdjoint ((((-(t / ħ) : ℝ) : ℂ)) • H) := hr.smul hH
  have hu := (selfAdjoint.expUnitary (⟨_, ha⟩ : selfAdjoint (E →L[ℂ] E))).prop
  rw [selfAdjoint.expUnitary_coe] at hu
  have e : schrodingerEvolution ħ hħ H t =
      NormedSpace.exp (I • (((-(t / ħ) : ℝ) : ℂ) • H)) := by
    rw [schrodingerEvolution, smul_smul]
    congr 2
    push_cast
    ring
  rw [e]
  exact hu

end Evolution

section Measurement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A unit eigenvector of `M` with eigenvalue `μ` gives the outcome `μ` with probability one. -/
theorem measurementProbability_of_eigenvector (M : E →ₗ[ℂ] E) (ψ : E) (μ : ℝ)
    (hψ : M ψ = (μ : ℂ) • ψ) (hn : ‖ψ‖ = 1) : measurementProbability M ψ μ = 1 := by
  rw [measurementProbability,
    Submodule.starProjection_eq_self_iff.mpr (Module.End.mem_eigenspace_iff.mpr hψ), hn, one_pow]

/-- A row about the body off the unit sphere: the value is quadratic in the vector. For
`‖c‖ ≠ 1` one of `ψ`, `c • ψ` is not a normalised state, and the value there is not a
probability; for a unit phase `c` the value does not change. -/
theorem measurementProbability_smul (M : E →ₗ[ℂ] E) (c : ℂ) (ψ : E) (μ : ℝ) :
    measurementProbability M (c • ψ) μ = ‖c‖ ^ 2 * measurementProbability M ψ μ := by
  simp only [measurementProbability, map_smul, norm_smul, mul_pow]

/-- On the unit sphere the value is at most one, for every linear operator. -/
theorem measurementProbability_le_one (M : E →ₗ[ℂ] E) (ψ : E) (μ : ℝ) (hn : ‖ψ‖ = 1) :
    measurementProbability M ψ μ ≤ 1 := by
  have h1 : RCLike.re (inner ℂ ((Module.End.eigenspace M (μ : ℂ)).starProjection ψ) ψ) =
      ‖(Module.End.eigenspace M (μ : ℂ)).starProjection ψ‖ ^ 2 := by
    rw [Submodule.re_inner_starProjection_eq_normSq, Submodule.starProjection_apply]
    rfl
  have h2 := re_inner_le_norm (𝕜 := ℂ) ((Module.End.eigenspace M (μ : ℂ)).starProjection ψ) ψ
  rw [h1, hn, mul_one] at h2
  rw [measurementProbability]
  nlinarith [norm_nonneg ((Module.End.eigenspace M (μ : ℂ)).starProjection ψ),
    sq_nonneg (‖(Module.End.eigenspace M (μ : ℂ)).starProjection ψ‖ - 1)]

/-- Off the unit sphere the value is not a probability: on `ℂ`, for the identity, the vector `2`
and the eigenvalue `1`, it is `4`. -/
theorem measurementProbability_id_two :
    measurementProbability (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 2 1 = 4 := by
  have h1 : measurementProbability (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 1 = 1 :=
    measurementProbability_of_eigenvector _ _ _ (by simp) (by simp)
  have h2 := measurementProbability_smul (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 2 1 1
  simp only [h1, smul_eq_mul, mul_one] at h2
  rw [h2]
  norm_num

/-- A value that is not an eigenvalue is observed with probability zero. -/
theorem measurementProbability_of_not_hasEigenvalue (M : E →ₗ[ℂ] E) (ψ : E) (μ : ℝ)
    (h : ¬ Module.End.HasEigenvalue M (μ : ℂ)) : measurementProbability M ψ μ = 0 := by
  have hbot : Module.End.eigenspace M (μ : ℂ) = ⊥ := not_not.mp h
  obtain ⟨x, hx⟩ : ∃ x, (Module.End.eigenspace M (μ : ℂ)).starProjection ψ = x := ⟨_, rfl⟩
  have hm : x ∈ Module.End.eigenspace M (μ : ℂ) := hx ▸ Submodule.starProjection_apply_mem _ ψ
  rw [hbot, Submodule.mem_bot] at hm
  rw [measurementProbability, hx, hm, norm_zero]
  norm_num

/-- The identity of `ℂ²` is not a complete measurement: its eigenvalue `1` is degenerate. -/
theorem not_isCompleteMeasurement_id_two :
    ¬ IsCompleteMeasurement (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] _) := by
  rintro ⟨-, h⟩
  have h1 := h 1
  have htop : Module.End.eigenspace (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] _) 1 = ⊤ := by
    ext x
    simp
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
  norm_num at h1

/-- In dimension one the identity is a complete measurement. -/
theorem isCompleteMeasurement_id_one : IsCompleteMeasurement (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
  ⟨fun _ _ => rfl, fun _ => (Submodule.finrank_le _).trans (Module.finrank_self ℂ).le⟩

/-- `i · id` on `ℂ` has a single simple eigenvalue but is not Hermitian, so it is not a
measurement. -/
theorem not_isCompleteMeasurement_I_smul :
    ¬ IsCompleteMeasurement (I • LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
  rintro ⟨h, -⟩
  have := h 1 1
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one,
    RCLike.inner_apply, conj_I, mul_neg, one_mul, map_one, Complex.ext_iff, neg_re, I_re,
    neg_zero, neg_im, I_im, true_and] at this
  norm_num at this

/-- The Pauli matrix `σ_z = diag(1, -1)`, as an operator on `ℂ²`. -/
noncomputable def pauliZ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin !![1, 0; 0, -1]

lemma pauliZ_apply_zero (ψ : EuclideanSpace ℂ (Fin 2)) : pauliZ ψ 0 = ψ 0 := by
  simp [pauliZ, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

lemma pauliZ_apply_one (ψ : EuclideanSpace ℂ (Fin 2)) : pauliZ ψ 1 = -ψ 1 := by
  simp [pauliZ, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The Born rule at a non-degenerate eigenvalue: if the `μ`-eigenspace of `M` has dimension at
most one and `e` is a unit eigenvector for `μ`, then the outcome `μ` has probability
`|⟨e, ψ⟩|²` in the state `ψ`. -/
lemma measurementProbability_eq_norm_inner_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (M : E →ₗ[ℂ] E) (μ : ℝ)
    (hμ : Module.finrank ℂ (Module.End.eigenspace M (μ : ℂ)) ≤ 1) (e : E)
    (he : M e = (μ : ℂ) • e) (hn : ‖e‖ = 1) (ψ : E) :
    QuantumMechanics.measurementProbability M ψ μ = ‖⟪e, ψ⟫_ℂ‖ ^ 2 := by
  have hne : e ≠ 0 := fun h => by simp [h] at hn
  have hle : (ℂ ∙ e) ≤ Module.End.eigenspace M (μ : ℂ) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr he)
  have heq : (ℂ ∙ e) = Module.End.eigenspace M (μ : ℂ) :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hne]; exact hμ)
  simp only [QuantumMechanics.measurementProbability, ← heq]
  rw [Submodule.starProjection_unit_singleton ℂ hn, norm_smul, hn, mul_one]

/-- The Pauli observable `σ_z = diag(1, -1)` on `ℂ²` is a complete measurement in dimension two
(`IsCompleteMeasurement`: Hermitian, with the two simple eigenvalues `±1`), and in a normalised
state `ψ = (ψ₀, ψ₁)` its outcomes `+1` and `-1` have the Born probabilities `|ψ₀|²` and `|ψ₁|²`
(`measurementProbability`). -/
theorem isCompleteMeasurement_pauliZ_and_born :
    QuantumMechanics.IsCompleteMeasurement pauliZ ∧
      ∀ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 →
        QuantumMechanics.measurementProbability pauliZ ψ 1 = ‖ψ 0‖ ^ 2 ∧
          QuantumMechanics.measurementProbability pauliZ ψ (-1) = ‖ψ 1‖ ^ 2 := by
  have hsymm : pauliZ.IsSymmetric := by
    intro x y
    simp [PiLp.inner_apply, Fin.sum_univ_two, pauliZ_apply_zero, pauliZ_apply_one]
  have h0 : pauliZ (EuclideanSpace.single 0 1) = (1 : ℂ) • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [pauliZ_apply_zero, pauliZ_apply_one]
  have h1 : pauliZ (EuclideanSpace.single 1 1) = (-1 : ℂ) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [pauliZ_apply_zero, pauliZ_apply_one]
  have hfin : ∀ μ : ℂ, Module.finrank ℂ (Module.End.eigenspace pauliZ μ) ≤ 1 := by
    intro μ
    by_contra h
    have hle := Submodule.finrank_le (Module.End.eigenspace pauliZ μ)
    rw [finrank_euclideanSpace_fin] at hle
    have htop : Module.End.eigenspace pauliZ μ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
    have m0 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ Module.End.eigenspace pauliZ μ :=
      htop ▸ Submodule.mem_top
    have m1 : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ Module.End.eigenspace pauliZ μ :=
      htop ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at m0 m1
    have e0 : (1 : ℂ) = μ := by
      simpa [pauliZ_apply_zero] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) m0
    have e1 : (-1 : ℂ) = μ := by
      simpa [pauliZ_apply_one] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) m1
    have h2 : (1 : ℂ) = -1 := e0.trans e1.symm
    norm_num at h2
  refine ⟨⟨hsymm, hfin⟩, fun ψ _ => ⟨?_, ?_⟩⟩
  · rw [measurementProbability_eq_norm_inner_sq pauliZ 1 (hfin _) (EuclideanSpace.single 0 1)
      (by simpa using h0) (by simp) ψ, EuclideanSpace.inner_single_left]
    simp
  · rw [measurementProbability_eq_norm_inner_sq pauliZ (-1) (hfin _) (EuclideanSpace.single 1 1)
      (by simpa using h1) (by simp) ψ, EuclideanSpace.inner_single_left]
    simp

end Measurement

section Entanglement

/-- Over an empty index set every state is a product state (the empty tensor product is the
ground field, whose projectivization is a point). -/
theorem isProductState_of_isEmpty {K : Type*} [Field K] {ι : Type*} [IsEmpty ι]
    {L : ι → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module K (L i)]
    (s : ℙ K (PiTensorProduct K L)) : IsProductState s := by
  have h1 : PiTensorProduct.tprod K (isEmptyElim : ∀ i, L i) ≠ 0 := by
    intro h
    have := congrArg (PiTensorProduct.isEmptyEquiv ι) h
    simp at this
  refine ⟨isEmptyElim, h1, ?_⟩
  induction s using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨PiTensorProduct.isEmptyEquiv ι v, (PiTensorProduct.isEmptyEquiv ι).injective ?_⟩
    simp

/-- Two qubits `ℂ² ⊗ ℂ²`. -/
abbrev TwoQubits : Type := PiTensorProduct ℂ fun _ : Fin 2 => Fin 2 → ℂ

/-- The coefficient of `e_{j 0} ⊗ e_{j 1}` in a two-qubit vector. -/
def coeff (j : Fin 2 → Fin 2) : TwoQubits →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap fun i => LinearMap.proj (j i))

theorem coeff_tprod (j : Fin 2 → Fin 2) (ψ : Fin 2 → Fin 2 → ℂ) :
    coeff j (PiTensorProduct.tprod ℂ ψ) = ψ 0 (j 0) * ψ 1 (j 1) := by
  simp [coeff, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two]

/-- The Bell vector `e₀ ⊗ e₀ + e₁ ⊗ e₁`. -/
def bell : TwoQubits :=
  PiTensorProduct.tprod ℂ (fun _ => Pi.single 0 1) +
    PiTensorProduct.tprod ℂ (fun _ => Pi.single 1 1)

theorem coeff_bell_00 : coeff (fun _ => 0) bell = 1 := by simp [bell, coeff_tprod]
theorem coeff_bell_11 : coeff (fun _ => 1) bell = 1 := by simp [bell, coeff_tprod]
theorem coeff_bell_01 : coeff ![0, 1] bell = 0 := by simp [bell, coeff_tprod]
theorem coeff_bell_10 : coeff ![1, 0] bell = 0 := by simp [bell, coeff_tprod]

theorem bell_ne_zero : bell ≠ 0 := fun h => by
  have := coeff_bell_00
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The Bell state is entangled. -/
theorem isEntangled_bell : IsEntangled (Projectivization.mk ℂ bell bell_ne_zero) := by
  rintro ⟨ψ, hψ, h⟩
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have hc : ∀ j, coeff j bell = a * (ψ 0 (j 0) * ψ 1 (j 1)) := fun j => by
    rw [← ha, map_smul, coeff_tprod, smul_eq_mul]
  have key : coeff (fun _ => 0) bell * coeff (fun _ => 1) bell =
      coeff ![0, 1] bell * coeff ![1, 0] bell := by
    rw [hc, hc, hc ![0, 1], hc ![1, 0]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [coeff_bell_00, coeff_bell_11, coeff_bell_01, coeff_bell_10] at key
  norm_num at key

/-- The vector `e₀ ⊗ e₀ + e₀ ⊗ e₁`, a sum of two pure tensors. -/
def e00AddE01 : TwoQubits :=
  PiTensorProduct.tprod ℂ (fun _ => Pi.single 0 1) +
    PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1]

theorem e00AddE01_ne_zero : e00AddE01 ≠ 0 := fun h => by
  have : coeff (fun _ => 0) e00AddE01 = 1 := by simp [e00AddE01, coeff_tprod]
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The state `[e₀ ⊗ e₀ + e₀ ⊗ e₁]`, not written as a pure tensor, is a product state (not
entangled), by multilinearity of `⊗`: `e₀ ⊗ e₀ + e₀ ⊗ e₁ = e₀ ⊗ (e₀ + e₁)`. -/
theorem not_isEntangled_e00AddE01 :
    ¬ IsEntangled (Projectivization.mk ℂ e00AddE01 e00AddE01_ne_zero) := by
  have key : PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1 + Pi.single 1 1]
      = e00AddE01 := by
    have h := (PiTensorProduct.tprod ℂ).map_update_add
      ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] 1 (Pi.single 0 1) (Pi.single 1 1)
    have e1 : Function.update ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] 1
        (Pi.single 0 1 + Pi.single 1 1) = ![Pi.single 0 1, Pi.single 0 1 + Pi.single 1 1] := by
      funext i; fin_cases i <;> rfl
    have e2 : Function.update ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] 1 (Pi.single 0 1) =
        fun _ => Pi.single 0 1 := by
      funext i; fin_cases i <;> rfl
    have e3 : Function.update ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] 1 (Pi.single 1 1) =
        ![Pi.single 0 1, Pi.single 1 1] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2, e3] at h
    rw [h, e00AddE01]
  refine not_not.mpr ⟨_, key ▸ e00AddE01_ne_zero, ?_⟩
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, key]⟩

end Entanglement

/-- A particle at 10 GHz has quantum temperature about `0.48 K`. -/
theorem quantumTemperature_ten_gigahertz :
    0.47 < quantumTemperature 1e10 ∧ quantumTemperature 1e10 < 0.49 := by
  norm_num [quantumTemperature]

/-- The quantum temperature is proportional to the frequency. -/
theorem quantumTemperature_two_mul (ν : ℝ) :
    quantumTemperature (2 * ν) = 2 * quantumTemperature ν := by
  unfold quantumTemperature
  ring

/-- A positive frequency has a positive quantum temperature. -/
theorem quantumTemperature_pos {ν : ℝ} (hν : 0 < ν) : 0 < quantumTemperature ν := by
  unfold quantumTemperature
  positivity

end QuantumMechanics

namespace ContinuousLinearMap

section Helpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem finite_of_hilbertBasis [FiniteDimensional 𝕜 E] {ι : Type*} (b : HilbertBasis ι 𝕜 E) :
    Finite ι :=
  b.orthonormal.linearIndependent.finite

theorem infinite_of_hilbertBasis (hE : ¬ FiniteDimensional 𝕜 E) {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) : Infinite ι := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := Fintype.ofFinite ι
  exact hE (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

end Helpers

section HilbertSchmidt

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

omit [CompleteSpace E] in
/-- Parseval's identity `∑ᵢ ‖⟪eᵢ, x⟫‖² = ‖x‖²` for a Hilbert basis `(eᵢ)`. -/
theorem hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simp only [b.repr_apply_apply, LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat,
    Real.rpow_two] at h
  exact h

/-- If `T` is Hilbert–Schmidt, `(fⱼ)` is orthonormal and `⟪fⱼ, T x⟫ = ⟪gⱼ, x⟫` for all `x`
(so `gⱼ = T* fⱼ`), then `∑ⱼ ‖gⱼ‖² < ∞`: the Hilbert–Schmidt sum does not depend on the basis. -/
theorem IsHilbertSchmidt.summable_norm_sq {T : E →L[𝕜] F} (hT : IsHilbertSchmidt T)
    {κ : Type*} {f : κ → F} (hf : Orthonormal 𝕜 f) {g : κ → E}
    (hg : ∀ j x, ⟪f j, T x⟫_𝕜 = ⟪g j, x⟫_𝕜) : Summable fun j => ‖g j‖ ^ 2 := by
  obtain ⟨w, b, hb⟩ := hT
  have hφs : Summable fun p : w × κ => ‖⟪f p.2, T (b p.1)⟫_𝕜‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun p => by positivity).mpr
      ⟨fun i => hf.inner_products_summable (T (b i)), ?_⟩
    exact hb.of_nonneg_of_le (fun i => tsum_nonneg fun j => by positivity)
      fun i => hf.tsum_inner_products_le (T (b i))
  have hψs : Summable fun p : κ × w => ‖⟪f p.1, T (b p.2)⟫_𝕜‖ ^ 2 :=
    (Equiv.prodComm κ w).summable_iff.mpr hφs
  refine ((summable_prod_of_nonneg fun p => by positivity).mp hψs).2.congr fun j => ?_
  simp only [hg, norm_inner_symm (g j)]
  exact (hasSum_norm_inner_sq b (g j)).tsum_eq

/-- A rank-one operator `x ↦ ⟪u, x⟫ v` is Hilbert–Schmidt, on a Hilbert space of any
dimension. -/
theorem isHilbertSchmidt_smulRight_innerSL (u : E) (v : F) :
    IsHilbertSchmidt ((innerSL 𝕜 u).smulRight v) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  refine ⟨w, b, ?_⟩
  simp only [smulRight_apply, innerSL_apply_apply, norm_smul, mul_pow, norm_inner_symm u]
  exact (b.orthonormal.inner_products_summable u).mul_right _

end HilbertSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The identity of an infinite-dimensional Hilbert space is not Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_one (hH : ¬ FiniteDimensional ℂ H) :
    ¬ IsHilbertSchmidt (1 : H →L[ℂ] H) := by
  rintro ⟨w, b, hb⟩
  have := infinite_of_hilbertBasis hH b
  have hone : (fun i => ‖(1 : H →L[ℂ] H) (b i)‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext i
    simp [b.orthonormal.1 i]
  rw [hone, summable_const_iff] at hb
  exact one_ne_zero hb

/-- On a finite-dimensional space every operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_finiteDimensional {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (T : E →L[ℂ] F) : IsHilbertSchmidt T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  have := finite_of_hilbertBasis b
  exact ⟨w, b, Summable.of_finite⟩

/-- The identity of an infinite-dimensional Hilbert space is not trace class. -/
theorem not_isTraceClass_one (hH : ¬ FiniteDimensional ℂ H) :
    ¬ IsTraceClass (1 : H →L[ℂ] H) := by
  rintro ⟨w, b, hb⟩
  have := infinite_of_hilbertBasis hH b
  have hone : (fun i => ⟪b i, CFC.abs (1 : H →L[ℂ] H) (b i)⟫_ℂ) = fun _ => (1 : ℂ) := by
    funext i
    rw [CFC.abs_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [hone, summable_const_iff] at hb
  exact one_ne_zero hb

/-- On a finite-dimensional space every operator is trace class. -/
theorem isTraceClass_of_finiteDimensional [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    IsTraceClass T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have := finite_of_hilbertBasis b
  exact ⟨w, b, Summable.of_finite⟩

/-- The orthogonal projection onto a line is its own absolute value. -/
theorem abs_starProjection_span_singleton (v : H) :
    CFC.abs (ℂ ∙ v).starProjection = (ℂ ∙ v).starProjection := by
  have h := IsPositive.conj_starProjection (ℂ ∙ v) isPositive_one
  have e : (ℂ ∙ v).starProjection ∘L (1 : H →L[ℂ] H) ∘L (ℂ ∙ v).starProjection =
      (ℂ ∙ v).starProjection := by
    ext x
    simp only [comp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  rw [e] at h
  exact CFC.abs_of_nonneg _ ((nonneg_iff_isPositive _).mpr h)

/-- The orthogonal projection onto a line is trace class, on a Hilbert space of any
dimension. -/
theorem isTraceClass_starProjection_span_singleton (v : H) :
    IsTraceClass (ℂ ∙ v).starProjection := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  refine ⟨w, b, ?_⟩
  have hterm : ∀ i, ⟪b i, CFC.abs (ℂ ∙ v).starProjection (b i)⟫_ℂ =
      ((‖⟪v, b i⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [abs_starProjection_span_singleton, Submodule.starProjection_singleton, inner_smul_right,
      ← inner_conj_symm (b i) v, div_mul_eq_mul_div, Complex.mul_conj']
    norm_cast
    exact (Complex.ofReal_div _ _).symm
  simp only [hterm]
  exact Complex.ofRealCLM.summable
    (((b.orthonormal.inner_products_summable v).congr fun i => by
      rw [norm_inner_symm]).div_const _)

/-- With `H₊ = H` (`H₋ = 0`) every operator is quasi-bounded. -/
theorem isQuasiBounded_top (B : H →L[ℂ] H) : IsQuasiBounded (⊤ : Submodule ℂ H) B := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  refine ⟨⟨w, b, ?_⟩, ⟨w, b, ?_⟩⟩ <;> simp

/-- On a finite-dimensional space every operator is quasi-bounded, for every `H₊`. -/
theorem isQuasiBounded_of_finiteDimensional [FiniteDimensional ℂ H] (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (B : H →L[ℂ] H) : IsQuasiBounded K B :=
  ⟨isHilbertSchmidt_of_finiteDimensional _, isHilbertSchmidt_of_finiteDimensional _⟩

section Swap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The swap `(x, y) ↦ (y, x)` of the two halves of `E ⊕ E = WithLp 2 (E × E)`. -/
def swapHalves : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ E E).trans
    ((ContinuousLinearEquiv.prodComm ℂ E E).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm) :
    WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))

theorem swapHalves_apply (x : WithLp 2 (E × E)) :
    swapHalves x = WithLp.toLp 2 ((WithLp.ofLp x).2, (WithLp.ofLp x).1) :=
  rfl

/-- The first half `E × 0` of `E ⊕ E`: the closed span of one of the two copies of a Hilbert
basis of `E` making up a Hilbert basis of `E ⊕ E`. -/
def firstHalf : Submodule ℂ (WithLp 2 (E × E)) :=
  LinearMap.ker (((ContinuousLinearMap.snd ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E : WithLp 2 (E × E) →L[ℂ] E × E) :
      WithLp 2 (E × E) →L[ℂ] E) : WithLp 2 (E × E) →ₗ[ℂ] E)

theorem mem_firstHalf {x : WithLp 2 (E × E)} : x ∈ firstHalf ↔ (WithLp.ofLp x).2 = 0 :=
  Iff.rfl

instance [CompleteSpace E] : CompleteSpace (firstHalf (E := E)) :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

/-- In infinite dimensions the swap of the two halves of `E ⊕ E` is not quasi-bounded relative
to the first half: its off-diagonal block is a unitary between infinite-dimensional spaces. -/
theorem not_isQuasiBounded_swapHalves [CompleteSpace E] (hE : ¬ FiniteDimensional ℂ E) :
    ¬ IsQuasiBounded firstHalf (swapHalves : WithLp 2 (E × E) →L[ℂ] _) := by
  classical
  rintro ⟨h, -⟩
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ E
  have := infinite_of_hilbertBasis hE e
  let f : w → WithLp 2 (E × E) := fun j => WithLp.toLp 2 (e j, 0)
  let g : w → WithLp 2 (E × E) := fun j => WithLp.toLp 2 (0, e j)
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [f] using orthonormal_iff_ite.mp e.orthonormal i j
  have hg1 : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [g] using orthonormal_iff_ite.mp e.orthonormal i j
  have hfK : ∀ j, f j ∈ firstHalf := fun j => mem_firstHalf.mpr rfl
  have hgK : ∀ j, g j ∈ firstHalfᗮ := fun j =>
    (Submodule.mem_orthogonal _ _).mpr fun u hu => by
      simp [g, show u.snd = 0 from mem_firstHalf.mp hu]
  have hg : ∀ j x, ⟪f j, (firstHalf.starProjection ∘L swapHalves ∘L
      firstHalfᗮ.starProjection) x⟫_ℂ = ⟪g j, x⟫_ℂ := by
    intro j x
    rw [comp_apply, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hfK j), comp_apply]
    have hs : ∀ y, ⟪f j, swapHalves y⟫_ℂ = ⟪g j, y⟫_ℂ := fun y => by
      simp [f, g, swapHalves_apply]
    rw [hs, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hgK j)]
  have hsum := h.summable_norm_sq hf hg
  simp only [hg1.1, one_pow, summable_const_iff] at hsum
  exact one_ne_zero hsum

end Swap

/-- In infinite dimensions the identity with `H₊ = H` is quasi-bounded but not
quasi-trace-class. -/
theorem not_isQuasiTraceClass_one (hH : ¬ FiniteDimensional ℂ H) :
    ¬ IsQuasiTraceClass (⊤ : Submodule ℂ H) (1 : H →L[ℂ] H) := by
  rintro ⟨h, -, -⟩
  have h1 : (1 : H →L[ℂ] H).comp ((1 : H →L[ℂ] H).comp (1 : H →L[ℂ] H)) = 1 := by
    ext x
    simp
  rw [Submodule.starProjection_top', h1] at h
  exact not_isTraceClass_one hH h

/-- On a finite-dimensional space every operator is quasi-trace-class, for every `H₊`. -/
theorem isQuasiTraceClass_of_finiteDimensional [FiniteDimensional ℂ H] (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (A : H →L[ℂ] H) : IsQuasiTraceClass K A :=
  ⟨isTraceClass_of_finiteDimensional _, isTraceClass_of_finiteDimensional _,
    isQuasiBounded_of_finiteDimensional K A⟩

/-- The orthogonal projection onto a line is quasi-trace-class relative to `H₊ = H`, on a
Hilbert space of any dimension. -/
theorem isQuasiTraceClass_top_starProjection_span_singleton (v : H) :
    IsQuasiTraceClass (⊤ : Submodule ℂ H) (ℂ ∙ v).starProjection := by
  have h0 : (⊤ : Submodule ℂ H)ᗮ.starProjection = 0 := by
    rw [Submodule.starProjection_orthogonal', Submodule.starProjection_top', sub_self]
  refine ⟨?_, ?_, isQuasiBounded_top _⟩
  · have h1 : (1 : H →L[ℂ] H) ∘L (ℂ ∙ v).starProjection ∘L 1 = (ℂ ∙ v).starProjection := by
      ext x
      simp
    rw [Submodule.starProjection_top', h1]
    exact isTraceClass_starProjection_span_singleton v
  · rw [h0, comp_zero]
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
    exact ⟨w, b, by simp⟩

omit [CompleteSpace H] in
theorem tsum_inner_eq_trace [FiniteDimensional ℂ H] {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] H) : ∑' i, ⟪b i, T (b i)⟫_ℂ = LinearMap.trace ℂ H (T : H →ₗ[ℂ] H) := by
  have := finite_of_hilbertBasis b
  have := Fintype.ofFinite ι
  rw [tsum_fintype, LinearMap.trace_eq_sum_inner _ b.toOrthonormalBasis]
  simp [HilbertBasis.coe_toOrthonormalBasis]

/-- With `H₊ = 0` (all of `H` is `H₋`) the quasi-trace of the identity is `+ dim H`. -/
theorem quasiTrace_bot_one [FiniteDimensional ℂ H] :
    quasiTrace (⊥ : Submodule ℂ H) 1 = Module.finrank ℂ H := by
  have h1 : (⊥ : Submodule ℂ H)ᗮ.starProjection = 1 := by
    rw [Submodule.starProjection_orthogonal', Submodule.starProjection_bot, sub_zero]
  have h2 : (1 : H →L[ℂ] H).comp ((1 : H →L[ℂ] H).comp (1 : H →L[ℂ] H)) = 1 := by
    ext x
    simp
  simp only [quasiTrace, Submodule.starProjection_bot, h1, h2, ContinuousLinearMap.comp_zero,
    zero_apply, inner_zero_right, tsum_zero, zero_add]
  rw [tsum_inner_eq_trace, ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one]

/-- With `H₊ = H` the quasi-trace of the identity is `dim H`. -/
theorem quasiTrace_top_one [FiniteDimensional ℂ H] :
    quasiTrace (⊤ : Submodule ℂ H) 1 = Module.finrank ℂ H := by
  have h0 : (⊤ : Submodule ℂ H)ᗮ.starProjection = 0 := by
    rw [Submodule.starProjection_orthogonal', Submodule.starProjection_top', sub_self]
  have h2 : (1 : H →L[ℂ] H).comp ((1 : H →L[ℂ] H).comp (1 : H →L[ℂ] H)) = 1 := by
    ext x
    simp
  simp only [quasiTrace, Submodule.starProjection_top', h0, h2, ContinuousLinearMap.comp_zero,
    zero_apply, inner_zero_right, tsum_zero, add_zero]
  rw [tsum_inner_eq_trace, ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one]

end ContinuousLinearMap

end

end

namespace QuantumMechanicsSanity

open scoped InnerProductSpace lp

/-- The quasi-trace of the rank-one operator `|x⟩⟨y|` is its trace `⟨y, x⟩`, on a Hilbert space
of any dimension and for every splitting `H = Kᗮ ⊕ K`: a test of `quasiTrace`
(`Tr A₊₊ + Tr A₋₋`, with both blocks non-zero in general). -/
theorem quasiTrace_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x y : H) :
    ContinuousLinearMap.quasiTrace K (InnerProductSpace.rankOne ℂ x y) = inner ℂ y x := by
  have key : ∀ (L : Submodule ℂ H) [L.HasOrthogonalProjection] {ι : Type _}
      (b : HilbertBasis ι ℂ H),
      ∑' i, ⟪b i, (L.starProjection ∘L InnerProductSpace.rankOne ℂ x y ∘L L.starProjection)
        (b i)⟫_ℂ = ⟪y, L.starProjection x⟫_ℂ := by
    intro L _ ι b
    have hterm : ∀ i, ⟪b i, (L.starProjection ∘L InnerProductSpace.rankOne ℂ x y ∘L
        L.starProjection) (b i)⟫_ℂ =
        ⟪L.starProjection y, b i⟫_ℂ * ⟪b i, L.starProjection x⟫_ℂ := by
      intro i
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.rankOne_apply, map_smul, inner_smul_right,
        Submodule.inner_starProjection_left_eq_right]
    simp only [hterm]
    rw [b.tsum_inner_mul_inner, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem L x)]
  simp only [ContinuousLinearMap.quasiTrace]
  rw [key K, key Kᗮ, ← inner_add_right, Submodule.starProjection_add_starProjection_orthogonal]

end QuantumMechanicsSanity

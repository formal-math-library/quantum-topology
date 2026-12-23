import Canon.AlgebraicTopology.TQFT.Reflection.Wick
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Complex Filter Set Topology
open scoped ComplexOrder InnerProductSpace ComplexConjugate

noncomputable section

namespace WickSanity

/-- Multiplication by the real number `E` on `ℂ`. -/
def scalarOp (E : ℝ) : ℂ →L[ℂ] ℂ := (E : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Multiplication by `E`, as an everywhere-defined Hamiltonian. -/
def scalarHamiltonian (E : ℝ) : ℂ →ₗ.[ℂ] ℂ := (scalarOp E : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

theorem adjoint_smul_id (c : ℂ) : ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℂ ℂ) =
    conj c • ContinuousLinearMap.id ℂ ℂ :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => by simp; ring).symm

theorem isSelfAdjoint_scalarHamiltonian (E : ℝ) : IsSelfAdjoint (scalarHamiltonian E) := by
  rw [LinearPMap.isSelfAdjoint_def, scalarHamiltonian,
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense (scalarOp E)
      (by rw [Submodule.top_coe]; exact dense_univ), scalarOp, adjoint_smul_id, conj_ofReal]

theorem smul_id_mem_unitary {c : ℂ} (hc : conj c * c = 1) :
    c • ContinuousLinearMap.id ℂ ℂ ∈ unitary (ℂ →L[ℂ] ℂ) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_smul_id]
  refine ⟨ContinuousLinearMap.ext_ring ?_, ContinuousLinearMap.ext_ring ?_⟩
  · show conj c * (c * 1) = 1
    rw [mul_one, hc]
  · show c * (conj c * 1) = 1
    rw [mul_one, mul_comm, hc]

theorem conj_phase_mul (t E : ℝ) : conj (exp (-(I * (t * E)))) * exp (-(I * (t * E))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]; simp

theorem hasDerivAt_phase (E : ℝ) (x : ℂ) :
    HasDerivAt (fun t : ℝ => exp (-(I * (t * E))) * x) (-(I * E) * x) 0 := by
  have h := ((((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (E : ℂ)).const_mul I).neg.cexp.mul_const
    x).comp_ofReal
  simpa using h

/-- The one-dimensional system: `ℋ = ℂ`, `H = E`, `ℏ = 1`, `U_t = e^{-itE}`. -/
def scalarSystem (E : ℝ) : QuantumMechanicalSystem ℂ where
  planck := 1
  planck_pos := one_pos
  hamiltonian := scalarHamiltonian E
  isSelfAdjoint_hamiltonian := isSelfAdjoint_scalarHamiltonian E
  evolution t := ⟨exp (-(I * (t * E))) • ContinuousLinearMap.id ℂ ℂ,
    smul_id_mem_unitary (conj_phase_mul t E)⟩
  evolution_zero := Subtype.ext (ContinuousLinearMap.ext_ring (by
    show exp (-(I * (((0 : ℝ) : ℂ) * E))) * 1 = 1
    simp))
  evolution_add s t := Subtype.ext (ContinuousLinearMap.ext_ring (by
    show exp (-(I * (((s + t : ℝ) : ℂ) * E))) * 1 =
      exp (-(I * (s * E))) * (exp (-(I * (t * E))) * 1)
    rw [mul_one, mul_one, ← Complex.exp_add]
    congr 1
    push_cast; ring))
  continuous_evolution x := by
    show Continuous fun t : ℝ => exp (-(I * (t * E))) * x
    fun_prop
  hasDerivAt_evolution_iff x v := by
    show HasDerivAt (fun t : ℝ => exp (-(I * (t * E))) * x) v 0 ↔ _
    have hv : -(I / ((1 : ℝ) : ℂ)) • scalarHamiltonian E ⟨x, Submodule.mem_top⟩ =
        -(I * E) * x := by
      simp [scalarHamiltonian, scalarOp, mul_assoc]
    refine ⟨fun h => ⟨Submodule.mem_top, ((hasDerivAt_phase E x).unique h).symm.trans hv.symm⟩,
      fun ⟨_, h⟩ => ?_⟩
    rw [h, hv]
    exact hasDerivAt_phase E x

/-- Agreement: the one-dimensional system with Hamiltonian `E` and `U_t = e^{-itE}` (`ℏ = 1`) is a
quantum mechanical system (sign convention `e^{-itH/ℏ}` of the generator). -/
theorem exists_scalarSystem (E : ℝ) : ∃ Q : QuantumMechanicalSystem ℂ, Q.planck = 1 ∧
    Q.hamiltonian = scalarHamiltonian E ∧
      ∀ t x, (Q.evolution t : ℂ →L[ℂ] ℂ) x = exp (-(I * (t * E))) * x :=
  ⟨scalarSystem E, rfl, rfl, fun _ _ => rfl⟩

/-- Test (sign of the generator): for every system with `ℏ = 1` and Hamiltonian `E` on `ℂ`, the
evolution of `1` has derivative `-iE` at `t = 0`, as for `U_t = e^{-itE}`. -/
theorem hasDerivAt_evolution_scalar (Q : QuantumMechanicalSystem ℂ) (E : ℝ)
    (hp : Q.planck = 1) (hH : Q.hamiltonian = scalarHamiltonian E) :
    HasDerivAt (fun t => (Q.evolution t : ℂ →L[ℂ] ℂ) 1) (-(I * E)) 0 := by
  obtain ⟨ℏ, _, Hm, _, U, _, _, _, hgen⟩ := Q
  subst hH; subst hp
  refine (hgen 1 _).mpr ⟨Submodule.mem_top, ?_⟩
  simp [scalarHamiltonian, scalarOp]

/-- With zero Hamiltonian the time evolution is trivial, `U_t = 1` for all `t`. -/
theorem evolution_eq_one_of_hamiltonian_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (Q : QuantumMechanicalSystem H) (hQ : Q.hamiltonian = 0) (t : ℝ) : Q.evolution t = 1 := by
  obtain ⟨ℏ, _, Hm, _, U, hU0, hadd, _, hgen⟩ := Q
  subst hQ
  show U t = 1
  have h0 : ∀ x, HasDerivAt (fun s => (U s : H →L[ℂ] H) x) 0 0 := fun x =>
    (hgen x 0).mpr ⟨Submodule.mem_top, by
      rw [show (0 : H →ₗ.[ℂ] H) ⟨x, Submodule.mem_top⟩ = 0 from rfl, smul_zero]⟩
  have hd : ∀ x r, HasDerivAt (fun s => (U s : H →L[ℂ] H) x) 0 r := fun x r => by
    have h1 := ((U r : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0 x)
    rw [map_zero] at h1
    have h2 := HasDerivAt.comp_sub_const (f := fun s => (U r : H →L[ℂ] H) ((U s : H →L[ℂ] H) x))
      (f' := 0) r r (by rw [sub_self]; exact h1)
    convert h2 using 1
    funext s
    show _ = ((U r * U (s - r) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x
    rw [← hadd, show r + (s - r) = s by ring]
  apply Subtype.ext
  ext x
  have := is_const_of_deriv_eq_zero (fun r => (hd x r).differentiableAt)
    (fun r => (hd x r).deriv) t 0
  simpa [hU0] using this

theorem re_inner_scalarHamiltonian (E : ℝ) (x : (scalarHamiltonian E).domain) :
    re ⟪(x : ℂ), scalarHamiltonian E x⟫_ℂ = E * ‖(x : ℂ)‖ ^ 2 := by
  show re ⟪(x : ℂ), (E : ℂ) • (x : ℂ)⟫_ℂ = _
  rw [inner_smul_right, Complex.re_ofReal_mul]
  exact congrArg (E * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (x : ℂ))

/-- Positivity of energy for the one-dimensional system holds exactly when `E ≥ 0`. -/
theorem hasPositiveEnergy_scalarSystem_iff (E : ℝ) :
    (scalarSystem E).HasPositiveEnergy ↔ 0 ≤ E := by
  refine ⟨fun h => ?_, fun h x => le_of_le_of_eq (mul_nonneg h (sq_nonneg _))
    (re_inner_scalarHamiltonian E x).symm⟩
  have h1 := le_of_le_of_eq (h ⟨1, Submodule.mem_top⟩)
    (re_inner_scalarHamiltonian E ⟨1, Submodule.mem_top⟩)
  simpa using h1

/-- For `H = 0` every Wick rotation is constant, `e^{-τH/ℏ} = 1` for all `τ ≥ 0`. -/
theorem imaginaryTimeEvolution_eq_one_of_hamiltonian_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (Q : QuantumMechanicalSystem H) (hQ : Q.hamiltonian = 0) (W : Q.WickRotation) (τ : ℝ)
    (hτ : 0 ≤ τ) : W.imaginaryTimeEvolution τ = 1 := by
  have hs : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have h0 : W.toFun 0 = 1 := by simpa [Q.evolution_zero] using W.toFun_ofReal 0
  have hshift : ∀ z : ℂ, z.im ≤ 0 → ∀ t : ℝ, W.toFun (t + z) = W.toFun z := fun z hz t => by
    rw [add_comm, W.toFun_add z t hz (by simp), W.toFun_ofReal,
      evolution_eq_one_of_hamiltonian_eq_zero Q hQ, OneMemClass.coe_one, mul_one]
  have hderiv : ∀ z ∈ {z : ℂ | z.im < 0}, deriv W.toFun z = 0 := fun z hz => by
    have hd := (W.differentiableOn.differentiableAt (hs.mem_nhds hz)).hasDerivAt
    have hline := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).add_const z
    have h := HasFDerivAt.comp_hasDerivAt (l := W.toFun)
      (l' := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv W.toFun z)).restrictScalars ℝ)
      (f := fun y : ℝ => ((id y : ℝ) : ℂ) + z) (0 : ℝ)
      (by rw [id, ofReal_zero, zero_add]; exact hd.hasFDerivAt.restrictScalars ℝ) hline
    have h' : HasDerivAt (fun _ : ℝ => W.toFun z) _ 0 :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun t => (hshift z (le_of_lt hz) t).symm)
    simpa using h'.unique (hasDerivAt_const (0 : ℝ) (W.toFun z))
  have hconst : ∀ z ∈ {z : ℂ | z.im < 0}, W.toFun z = W.toFun (-I) := fun z hz =>
    hs.is_const_of_deriv_eq_zero
      (convex_halfSpace_lt (𝕜 := ℝ) (f := im) (.mk add_im smul_im) 0).isPreconnected
      W.differentiableOn hderiv hz (by simp)
  have hI : W.toFun (-I) = 1 := by
    ext x
    have hc : ContinuousWithinAt (fun τ : ℝ => W.toFun (-(τ * I)) x) (Ioi 0) 0 :=
      ((W.continuousOn x).comp (Continuous.continuousOn (by fun_prop)) (fun τ (h : τ ∈ Ici 0) =>
        by simpa using h)).continuousWithinAt self_mem_Ici |>.mono Ioi_subset_Ici_self
    have hlim := tendsto_nhds_unique hc.tendsto (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun τ (h : τ ∈ Ioi 0) =>
        show W.toFun (-I) x = W.toFun (-((τ : ℂ) * I)) x by
          rw [hconst (-((τ : ℂ) * I)) (by simpa using h)]))
    simpa [h0] using hlim.symm
  rcases hτ.lt_or_eq with h | h
  · exact (hconst _ (by simpa using h)).trans hI
  · simp [QuantumMechanicalSystem.WickRotation.imaginaryTimeEvolution, ← h, h0]

/-- Agreement: for `E ≥ 0` the one-dimensional system has the Wick rotation `z ↦ e^{-izE}`, whose
imaginary-time evolution is the decaying `τ ↦ e^{-τE}`. -/
theorem exists_wickRotation_scalarSystem (E : ℝ) (hE : 0 ≤ E) :
    ∃ W : (scalarSystem E).WickRotation, ∀ τ : ℝ,
      W.imaginaryTimeEvolution τ = exp (-((τ : ℂ) * E)) • ContinuousLinearMap.id ℂ ℂ := by
  refine ⟨{ toFun := fun z => exp (-(I * (z * E))) • ContinuousLinearMap.id ℂ ℂ
            toFun_ofReal := fun t => rfl
            toFun_add := fun z w _ _ => ContinuousLinearMap.ext_ring ?_
            norm_toFun_le := fun z hz => ?_
            differentiableOn := ((((differentiable_id.mul_const (E : ℂ)).const_mul I).neg.cexp
              ).smul_const (ContinuousLinearMap.id ℂ ℂ)).differentiableOn
            continuousOn := fun x => Continuous.continuousOn ?_ }, fun τ => ?_⟩
  · show exp (-(I * ((z + w) * E))) * 1 = exp (-(I * (z * E))) * (exp (-(I * (w * E))) * 1)
    rw [mul_one, mul_one, ← Complex.exp_add]
    congr 1
    ring
  · rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonpos_of_nonneg hz hE
  · show Continuous fun z : ℂ => exp (-(I * (z * E))) * x
    fun_prop
  · show exp (-(I * (-((τ : ℂ) * I) * E))) • _ = _
    rw [show -(I * (-((τ : ℂ) * I) * E)) = -((τ : ℂ) * E) by linear_combination (τ * E : ℂ) * I_sq]

/-- The constant theory: one operator, every correlation function `1`. -/
def oneTheory (n : ℕ) : EuclideanCorrelations n :=
  ⟨Unit, fun _ => id, fun _ _ _ => rfl, fun _ _ => 1⟩

/-- The constant theory with every correlation function `-1` (vacuum norm `-1`). -/
def negOneTheory (n : ℕ) : EuclideanCorrelations n :=
  ⟨Unit, fun _ => id, fun _ _ _ => rfl, fun _ _ => -1⟩

theorem negOneTheory_corr (n k : ℕ) (F : Fin k → (negOneTheory n).Op × EuclideanSpace ℝ (Fin n)) :
    (negOneTheory n).corr k F = -1 :=
  rfl

/-- Degenerate case: the constant theory `1` is reflection positive for every hyperplane, in every
dimension (`∑ⱼₗ conj aⱼ aₗ = |∑ aⱼ|² ≥ 0`). -/
theorem isReflectionPositive_oneTheory (n : ℕ) (ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1)
    (c : ℝ) : (oneTheory n).IsReflectionPositive ν c := by
  refine ⟨hν, fun k F _ => by simp [oneTheory], fun m k F a _ => ?_⟩
  rw [show (∑ j, ∑ l, conj (a j) * a l * (oneTheory n).corr (k j + k l)
      (Fin.append ((oneTheory n).reflect ν c ∘ F j) (F l))) = conj (∑ j, a j) * ∑ j, a j by
    simp [oneTheory, Finset.sum_mul_sum, map_sum], Complex.conj_mul', ← ofReal_pow]
  exact zero_le_real.mpr (sq_nonneg _)

/-- Non-instance: the constant theory `-1` on `E¹` is not reflection positive for the hyperplane
`x₀ = 0`. -/
theorem not_isReflectionPositive_negOneTheory :
    ¬ (negOneTheory 1).IsReflectionPositive (EuclideanSpace.single 0 1) 0 := by
  intro h
  have := h.2.2 1 (fun _ => 0) (fun _ => Fin.elim0) (fun _ => 1) (fun _ i => i.elim0)
  norm_num [negOneTheory_corr, Complex.le_def] at this

/-- Degenerate case: `E⁰` has no hyperplanes (no unit normal), so no theory on it is reflection
positive with respect to one. -/
theorem not_isReflectionPositive_of_dim_zero (T : EuclideanCorrelations 0)
    (ν : EuclideanSpace ℝ (Fin 0)) (c : ℝ) : ¬ T.IsReflectionPositive ν c :=
  fun h => absurd h.1 (by rw [show ν = 0 from PiLp.ext fun i => i.elim0, norm_zero]; simp)

/-- The linear reflection `v ↦ v - 2⟪ν, v⟫ν` in the hyperplane `ν^⊥`. -/
def reflectVec {n : ℕ} (ν v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v - (2 * ⟪ν, v⟫_ℝ) • ν

theorem real_inner_self_of_norm_eq_one {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ⟪ν, ν⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hν, one_pow]

theorem reflectVec_reflectVec {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : reflectVec ν (reflectVec ν v) = v := by
  simp only [reflectVec, inner_sub_right, real_inner_smul_right,
    real_inner_self_of_norm_eq_one hν]
  module

/-- The one-point function `⟨∂_v φ(x)⟩ = ⟪v, x⟫` of the derivative `∂_v φ` of a field. -/
def gradOnePoint {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪p.1, p.2⟫_ℝ

/-- The product theory of the derivatives `∂_v φ` of a field: the operators are the vectors `v`,
`Θ_ν` reflects `v` in `ν^⊥`, and `⟨∂_{v₁}φ(x₁) ⋯ ∂_{v_k}φ(x_k)⟩ = ∏ᵢ ⟪vᵢ, xᵢ⟫`. -/
def gradTheory (n : ℕ) : EuclideanCorrelations n :=
  ⟨EuclideanSpace ℝ (Fin n), reflectVec, fun _ hν => reflectVec_reflectVec hν,
    fun _ F => ((∏ i, gradOnePoint (F i) : ℝ) : ℂ)⟩

theorem gradTheory_corr (n k : ℕ) (F : Fin k → (gradTheory n).Op × EuclideanSpace ℝ (Fin n)) :
    (gradTheory n).corr k F = ((∏ i, gradOnePoint (F i) : ℝ) : ℂ) :=
  rfl

/-- Instance (the reflection of operators depends on the normal): the theory of derivatives
`∂_v φ` is reflection positive for every hyperplane through the origin, with `Θ_ν` the reflection
of `v` in `ν^⊥`. A reflection of operators independent of `ν` fails this already on `E²`: the
reflection with normal `e₀` must send `∂_{e₀}φ` to `-∂_{e₀}φ` (`⟨∂_{e₀}φ(e₀)⟩ = 1` and
`⟨∂_{e₀}φ(-e₀)⟩ = -1`), the one with normal `e₁` must fix it. -/
theorem isReflectionPositive_gradTheory (n : ℕ) (ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1) :
    (gradTheory n).IsReflectionPositive ν 0 := by
  have hone : ∀ p : (gradTheory n).Op × EuclideanSpace ℝ (Fin n),
      gradOnePoint ((gradTheory n).reflect ν 0 p) = gradOnePoint p := fun ⟨v, x⟩ => by
    change EuclideanSpace ℝ (Fin n) at v
    show ⟪reflectVec ν v, x - (2 * (⟪ν, x⟫_ℝ - 0)) • ν⟫_ℝ = ⟪v, x⟫_ℝ
    simp only [reflectVec, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_of_norm_eq_one hν, real_inner_comm v ν]
    ring
  have hcorr : ∀ (k : ℕ) (F : Fin k → (gradTheory n).Op × EuclideanSpace ℝ (Fin n)),
      (gradTheory n).corr k ((gradTheory n).reflect ν 0 ∘ F) = (gradTheory n).corr k F :=
    fun k F => by
      rw [gradTheory_corr, gradTheory_corr]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => hone (F i))
  refine ⟨hν, fun k F _ => by rw [hcorr, gradTheory_corr, conj_ofReal],
    fun m k F a _ => ?_⟩
  have hP : ∀ j, conj ((gradTheory n).corr (k j) (F j)) = (gradTheory n).corr (k j) (F j) :=
    fun j => by rw [gradTheory_corr, conj_ofReal]
  have happ : ∀ j l, (gradTheory n).corr (k j + k l)
      (Fin.append ((gradTheory n).reflect ν 0 ∘ F j) (F l)) =
        (gradTheory n).corr (k j) (F j) * (gradTheory n).corr (k l) (F l) := fun j l => by
    rw [gradTheory_corr, Fin.prod_univ_add, ofReal_mul]
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, hone,
      gradTheory_corr]
  rw [show (∑ j, ∑ l, conj (a j) * a l * (gradTheory n).corr (k j + k l)
      (Fin.append ((gradTheory n).reflect ν 0 ∘ F j) (F l))) =
        conj (∑ j, a j * (gradTheory n).corr (k j) (F j)) *
          ∑ j, a j * (gradTheory n).corr (k j) (F j) by
    simp only [happ, map_sum, map_mul, hP, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring,
    Complex.conj_mul', ← ofReal_pow]
  exact zero_le_real.mpr (sq_nonneg _)

section Diagonal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The diagonal operator `diag(φ)` on `ℂ^ι`. -/
def diagCLM (φ : ι → ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal φ)

theorem diagCLM_apply_apply (φ : ι → ℂ) (x : EuclideanSpace ℂ ι) (i : ι) :
    diagCLM φ x i = φ i * x i := by
  simp [diagCLM, Matrix.mulVec_diagonal]

theorem diagCLM_apply (φ : ι → ℂ) (x : EuclideanSpace ℂ ι) :
    diagCLM φ x = ∑ i, φ i • EuclideanSpace.single i (x i) := by
  ext j
  rw [diagCLM_apply_apply]
  simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

theorem diagCLM_eq_sum (φ : ι → ℂ) : diagCLM φ = ∑ i, φ i • diagCLM (Pi.single i 1) := by
  ext x j
  simp [diagCLM_apply_apply, Finset.sum_apply, WithLp.ofLp_sum, Pi.single_apply]

theorem star_diagCLM (φ : ι → ℂ) : star (diagCLM φ) = diagCLM (star φ) := by
  unfold diagCLM
  rw [← map_star (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)), Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]

theorem diagCLM_mul (φ ψ : ι → ℂ) : diagCLM φ * diagCLM ψ = diagCLM fun i => φ i * ψ i := by
  unfold diagCLM
  rw [← map_mul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)), Matrix.diagonal_mul_diagonal]

theorem diagCLM_one : diagCLM (1 : ι → ℂ) = 1 := by
  unfold diagCLM
  rw [Matrix.diagonal_one', map_one]

theorem norm_diagCLM_le (φ : ι → ℂ) (h : ∀ i, ‖φ i‖ ≤ 1) : ‖diagCLM φ‖ ≤ 1 := by
  refine (diagCLM φ).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagCLM_apply_apply, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (h i))

theorem diagCLM_mem_unitary (φ : ι → ℂ) (h : ∀ i, star (φ i) * φ i = 1) :
    diagCLM φ ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
  rw [Unitary.mem_iff, star_diagCLM, diagCLM_mul, diagCLM_mul, ← diagCLM_one (ι := ι)]
  refine ⟨congrArg diagCLM (funext fun i => h i), congrArg diagCLM (funext fun i => ?_)⟩
  show φ i * star (φ i) = 1
  rw [mul_comm]
  exact h i

/-- The diagonal `(e^{-izE_i})_i` of `e^{-izH}` for `H = diag(E)`. -/
def phase (E : ι → ℝ) (z : ℂ) : ι → ℂ := fun i => exp (-(I * (z * E i)))

theorem phase_zero (E : ι → ℝ) : phase E 0 = 1 := by
  funext i
  simp [phase]

theorem phase_add (E : ι → ℝ) (z w : ℂ) (i : ι) :
    phase E (z + w) i = phase E z i * phase E w i := by
  simp only [phase]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem star_phase_mul_self (E : ι → ℝ) (t : ℝ) (i : ι) :
    star (phase E t i) * phase E t i = 1 := by
  first
  | exact conj_phase_mul t (E i)
  | (rw [Complex.star_def]; exact conj_phase_mul t (E i))

theorem hasDerivAt_phase' (E : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => phase E t i) (-(I * E i)) 0 := by
  simpa only [phase, mul_one] using hasDerivAt_phase (E i) 1

theorem continuous_phase_smul (E : ι → ℝ) (i : ι) (v : EuclideanSpace ℂ ι) :
    Continuous fun t : ℝ => phase E t i • v := by
  show Continuous fun t : ℝ => exp (-(I * ((t : ℂ) * E i))) • v
  fun_prop

theorem continuous_phase_smul' (E : ι → ℝ) (i : ι) (v : EuclideanSpace ℂ ι) :
    Continuous fun z : ℂ => phase E z i • v := by
  show Continuous fun z : ℂ => exp (-(I * (z * E i))) • v
  fun_prop

theorem differentiable_phase (E : ι → ℝ) (i : ι) : Differentiable ℂ fun z => phase E z i :=
  ((differentiable_id.mul_const (E i : ℂ)).const_mul I).neg.cexp

/-- `diag(E)` as an everywhere-defined Hamiltonian on `ℂ^ι`. -/
def diagHamiltonian (E : ι → ℝ) : EuclideanSpace ℂ ι →ₗ.[ℂ] EuclideanSpace ℂ ι :=
  (diagCLM (fun i => (E i : ℂ)) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤

theorem adjoint_diagCLM_ofReal (E : ι → ℝ) :
    ContinuousLinearMap.adjoint (diagCLM fun i => (E i : ℂ)) = diagCLM fun i => (E i : ℂ) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_diagCLM]
  refine congrArg diagCLM (funext fun i => ?_)
  show star ((E i : ℝ) : ℂ) = (E i : ℂ)
  exact conj_ofReal (E i)

theorem isSelfAdjoint_diagHamiltonian (E : ι → ℝ) : IsSelfAdjoint (diagHamiltonian E) := by
  rw [LinearPMap.isSelfAdjoint_def, diagHamiltonian,
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense (diagCLM fun i => (E i : ℂ))
      (by rw [Submodule.top_coe]; exact dense_univ), adjoint_diagCLM_ofReal]

/-- The finite-level system `ℂ^ι` with Hamiltonian `diag(E)` (`ℏ = 1`), `U_t = diag(e^{-itE_i})`. -/
def diagSystem (E : ι → ℝ) : QuantumMechanicalSystem (EuclideanSpace ℂ ι) where
  planck := 1
  planck_pos := one_pos
  hamiltonian := diagHamiltonian E
  isSelfAdjoint_hamiltonian := isSelfAdjoint_diagHamiltonian E
  evolution t := ⟨diagCLM (phase E t), diagCLM_mem_unitary _ (star_phase_mul_self E t)⟩
  evolution_zero := Subtype.ext (by
    show diagCLM (phase E ((0 : ℝ) : ℂ)) = 1
    rw [ofReal_zero, phase_zero, diagCLM_one])
  evolution_add s t := Subtype.ext (by
    show diagCLM (phase E ((s + t : ℝ) : ℂ)) = diagCLM (phase E s) * diagCLM (phase E t)
    rw [diagCLM_mul, ofReal_add]
    exact congrArg diagCLM (funext fun i => phase_add E s t i))
  continuous_evolution x := by
    show Continuous fun t : ℝ => diagCLM (phase E t) x
    simp only [diagCLM_apply]
    exact continuous_finset_sum _ fun i _ => continuous_phase_smul E i _
  hasDerivAt_evolution_iff x v := by
    show HasDerivAt (fun t : ℝ => diagCLM (phase E t) x) v 0 ↔ _
    have hd : HasDerivAt (fun t : ℝ => diagCLM (phase E t) x)
        (∑ i, (-(I * E i)) • EuclideanSpace.single i (x i)) 0 := by
      simp only [diagCLM_apply]
      exact HasDerivAt.fun_sum fun i _ =>
        (hasDerivAt_phase' E i).smul_const (EuclideanSpace.single i (x i))
    have hv : -(I / ((1 : ℝ) : ℂ)) • diagHamiltonian E ⟨x, Submodule.mem_top⟩ =
        ∑ i, (-(I * E i)) • EuclideanSpace.single i (x i) := by
      show -(I / ((1 : ℝ) : ℂ)) • diagCLM (fun i => (E i : ℂ)) x = _
      rw [diagCLM_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ofReal_one, div_one, neg_mul]
    refine ⟨fun h => ⟨Submodule.mem_top, (hd.unique h).symm.trans hv.symm⟩, fun ⟨_, h⟩ => ?_⟩
    rw [h, hv]
    exact hd

theorem diagSystem_evolution_apply (E : ι → ℝ) (t : ℝ) (x : EuclideanSpace ℂ ι) (i : ι) :
    ((diagSystem E).evolution t : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) x i =
      exp (-(I * (t * E i))) * x i := by
  show diagCLM (phase E t) x i = _
  exact diagCLM_apply_apply _ x i

/-- The Wick rotation `z ↦ diag(e^{-izE_i})` of `diagSystem E` for a nonnegative spectrum `E`. -/
def diagWickRotation (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i) : (diagSystem E).WickRotation where
  toFun z := diagCLM (phase E z)
  toFun_ofReal _ := rfl
  toFun_add z w _ _ := by
    rw [diagCLM_mul]
    exact congrArg diagCLM (funext fun i => phase_add E z w i)
  norm_toFun_le z hz := norm_diagCLM_le _ fun i => by
    show ‖exp (-(I * (z * E i)))‖ ≤ 1
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonpos_of_nonneg hz (hE i)
  differentiableOn := by
    have h : Differentiable ℂ fun z => ∑ i, phase E z i • diagCLM (Pi.single i 1) :=
      Differentiable.fun_sum fun i _ =>
        (differentiable_phase E i).smul_const (diagCLM (Pi.single i 1))
    have h' : (fun z => ∑ i, phase E z i • diagCLM (Pi.single i 1)) =
        fun z => diagCLM (phase E z) :=
      funext fun z => (diagCLM_eq_sum (phase E z)).symm
    rw [h'] at h
    exact h.differentiableOn
  continuousOn x := by
    show ContinuousOn (fun z => diagCLM (phase E z) x) {z | z.im ≤ 0}
    simp only [diagCLM_apply]
    exact (continuous_finset_sum _ fun i _ => continuous_phase_smul' E i _).continuousOn

/-- Agreement: the imaginary-time evolution of `diagWickRotation E hE` is `τ ↦ diag(e^{-τE_i})`,
i.e. `e^{-τH}`. -/
theorem imaginaryTimeEvolution_diagWickRotation (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i) (τ : ℝ) :
    (diagWickRotation E hE).imaginaryTimeEvolution τ =
      diagCLM fun i => exp (-((τ : ℂ) * E i)) := by
  show diagCLM (phase E (-((τ : ℂ) * I))) = _
  refine congrArg diagCLM (funext fun i => ?_)
  show exp (-(I * (-((τ : ℂ) * I) * E i))) = _
  congr 1
  linear_combination ((τ : ℂ) * E i) * I_sq

end Diagonal

/-- The eigenvalues `(1, -1)` of the Pauli matrix `σ_z`. -/
def pauliZ : Fin 2 → ℝ := ![1, -1]

theorem pauliZ_zero_ne_one : pauliZ 0 ≠ pauliZ 1 := by
  norm_num [pauliZ]

/-- The spectrum `(2, 0)` of `1 + σ_z`. -/
def oneAddPauliZ : Fin 2 → ℝ := fun i => 1 + pauliZ i

theorem oneAddPauliZ_nonneg (i : Fin 2) : 0 ≤ oneAddPauliZ i := by
  fin_cases i <;> norm_num [oneAddPauliZ, pauliZ]

/-- Example: the qubit `ℂ²` with Hamiltonian the Pauli matrix `σ_z = diag(1, -1)` (`ℏ = 1`), so
`U_t = diag(e^{-it}, e^{it})`. The Hamiltonian is not a scalar (`pauliZ_zero_ne_one`).
See more: Freed–Hopkins §3.1, opening paragraph, p. 18; Freed (3.1), p. 8. -/
def pauliZSystem : QuantumMechanicalSystem (EuclideanSpace ℂ (Fin 2)) := diagSystem pauliZ

/-- Example: the Wick rotation `z ↦ diag(e^{-2iz}, 1)` of the qubit with Hamiltonian
`H = 1 + σ_z = diag(2, 0)`. Its imaginary-time evolution is `τ ↦ e^{-τH} = diag(e^{-2τ}, 1)`.
See more: Freed–Hopkins §3.1, sentence after (3.2), p. 18; Freed p. 9. -/
def twoLevelWickRotation : (diagSystem oneAddPauliZ).WickRotation :=
  diagWickRotation oneAddPauliZ oneAddPauliZ_nonneg

/-- The observables of the qubit: bounded operators on `ℂ²`. -/
abbrev QubitOp : Type := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

/-- The ground state `e₁` of `H = 1 + σ_z = diag(2, 0)` (energy `0`). -/
def groundState : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- The Euclidean product `A_k e^{-(τ_k-τ_{k-1})H} ⋯ A_2 e^{-(τ_2-τ_1)H} A_1` of insertions
`(A_1, τ_1), …, (A_k, τ_k)` listed in increasing Euclidean time, `H = 1 + σ_z`. -/
def euclideanProduct : List (QubitOp × ℝ) → QubitOp
  | [] => 1
  | [(A, _)] => A
  | (A, τ) :: rest@(p :: _) =>
    euclideanProduct rest * twoLevelWickRotation.imaginaryTimeEvolution (p.2 - τ) * A

/-- The insertions `O_i(x_i)` on `E¹` listed in increasing Euclidean time `x_i`. -/
def timeOrdered {k : ℕ} (F : Fin k → QubitOp × EuclideanSpace ℝ (Fin 1)) : List (QubitOp × ℝ) :=
  (List.ofFn fun i => ((F i).1, (F i).2 0)).mergeSort fun p q => decide (p.2 ≤ q.2)

/-- Example: the Euclidean correlation functions on `E¹` of the qubit with `H = 1 + σ_z`.
* The operators are the bounded operators on `ℂ²`.
* `Θ_ν` is the adjoint, since time reversal is complex conjugation ((3.5)–(3.7)).
* With `Ω = e₁` the ground state and the times in increasing order,
  `⟨O_1(τ_1) ⋯ O_k(τ_k)⟩ = ⟪Ω, O_{(k)} e^{-(τ_{(k)}-τ_{(k-1)})H}
  ⋯ e^{-(τ_{(2)}-τ_{(1)})H} O_{(1)} Ω⟫`.
See more: Freed–Hopkins §3.1 (3.2) with §3.2 (3.8)–(3.10), pp. 18–20. -/
def qubitCorrelations : EuclideanCorrelations 1 where
  Op := QubitOp
  reflectOp _ A := star A
  reflectOp_involutive _ _ A := star_star A
  corr _ F := ⟪groundState, euclideanProduct (timeOrdered F) groundState⟫_ℂ

/-- The empty correlation function is `⟪Ω, Ω⟫ = 1` (the vacuum is normalised). -/
theorem qubitCorrelations_corr_zero (F : Fin 0 → QubitOp × EuclideanSpace ℝ (Fin 1)) :
    qubitCorrelations.corr 0 F = 1 := by
  simp [qubitCorrelations, timeOrdered, euclideanProduct, groundState,
    EuclideanSpace.inner_single_left]

/-- The one-point function is the vacuum expectation value `⟪Ω, A Ω⟫`. -/
theorem qubitCorrelations_corr_one (A : QubitOp) (x : EuclideanSpace ℝ (Fin 1)) :
    qubitCorrelations.corr 1 (fun _ => (A, x)) = ⟪groundState, A groundState⟫_ℂ := by
  simp [qubitCorrelations, timeOrdered, euclideanProduct]

/-- Model (a second, reflection-positive one): the product theory of derivatives `∂_v φ` on `E²`
(`isReflectionPositive_gradTheory 2`). -/
def gradTheoryTwo : EuclideanCorrelations 2 := gradTheory 2

/-- Test for `reflect`: in the theory of derivatives on `E¹`, the insertion `∂_{e₀}φ(0)`
reflected in the hyperplane `x₀ = 1` is `∂_{-e₀}φ(2e₀)` — neither the insertion itself (the
identity fallback) nor a zero insertion.
Catalogue: qt-def-reflection-positivity-2. -/
theorem reflect_gradTheory_single :
    (gradTheory 1).reflect (EuclideanSpace.single 0 1) 1
        ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), 0) =
      ((-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
        (2 : ℝ) • EuclideanSpace.single 0 1) := by
  refine Prod.ext ?_ ?_
  · show reflectVec (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    rw [reflectVec, real_inner_self_of_norm_eq_one (by simp)]
    module
  · show (0 : EuclideanSpace ℝ (Fin 1)) -
        (2 * (⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), 0⟫_ℝ - 1)) •
          EuclideanSpace.single 0 1 = (2 : ℝ) • EuclideanSpace.single 0 1
    rw [inner_zero_right]
    module

end WickSanity

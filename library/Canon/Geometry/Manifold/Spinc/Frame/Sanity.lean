import Canon.Geometry.Manifold.Spinc.Frame
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Lemmas.Geometry.SpincPauliModel
import Canon.Manifold.FrameCalculus.Sanity

open scoped Manifold

noncomputable section

namespace SpincFrame.Checks

open SpincFrame Matrix

/-- `σ_j² = 1` for the three Pauli matrices (pdf p. 13). -/
theorem pauli_mul_self (j : Fin 3) : pauli j * pauli j = 1 := by
  fin_cases j <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_1 σ_2 = i σ_3`: as we read it, the printed `σ_2` does not satisfy this, and its sign looks like a misprint (pdf p. 13). -/
theorem pauli_zero_mul_one : pauli 0 * pauli 1 = Complex.I • pauli 2 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In the basis itself, `c(e_j) = −iσ_j` (pdf p. 13). -/
theorem cliffordMul_basis (b : OrthonormalBasis (Fin 3) ℝ V) (j : Fin 3) :
    cliffordMul b (b j) = -Complex.I • pauli j := by
  simp only [cliffordMul, LinearMap.coe_mk, AddHom.coe_mk, OrthonormalBasis.repr_self,
    PiLp.single_apply]
  simp [ite_smul]

/-- The complex volume element `ω^c = −e_1e_2e_3` acts as the identity on `∆` (pdf p. 13): this
is the print's choice of `−iσ_j` among the two representations. -/
theorem neg_volume_eq_one (b : OrthonormalBasis (Fin 3) ℝ V) :
    -(cliffordMul b (b 0) * cliffordMul b (b 1) * cliffordMul b (b 2)) = 1 := by
  simp only [cliffordMul_basis]
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [pauli]

/-- Non-example (pdf p. 13): for the other representation `e_j ↦ iσ_j`, `ω^c` acts as `−1`. -/
theorem neg_volume_other_eq_neg_one :
    -((Complex.I • pauli 0) * (Complex.I • pauli 1) * (Complex.I • pauli 2)) = -1 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [pauli]

/-- Clifford multiplication is skew Hermitian (pdf p. 13): `c(v)ᴴ = −c(v)`. -/
theorem cliffordMul_conjTranspose (b : OrthonormalBasis (Fin 3) ℝ V) (v : V) :
    (cliffordMul b v)ᴴ = -cliffordMul b v := by
  simp only [cliffordMul, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [pauli, Matrix.conjTranspose_apply] <;> ring

/-- The Clifford relation `c(v)² = −|v|² id` (pdf p. 14, proof of Lemma (I, 1.1)). -/
theorem cliffordMul_mul_self (b : OrthonormalBasis (Fin 3) ℝ V) (v : V) :
    cliffordMul b v * cliffordMul b v = (-(‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hn : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hn]
  simp only [cliffordMul, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

/-- A value at a named input: in the standard basis of `ℝ³`, `c(e_1 + e_2) = −i(σ_1 + σ_2)`, the
matrix `[[0, −1 − i], [1 − i, 0]]`. -/
theorem cliffordMul_basisFun_e1_add_e2 :
    cliffordMul (EuclideanSpace.basisFun (Fin 3) ℝ)
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
      !![0, -1 - Complex.I; 1 - Complex.I, 0] := by
  rw [map_add, ← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
    cliffordMul_basis, cliffordMul_basis]
  ext a c
  fin_cases a <;> fin_cases c <;> simp [pauli] <;> ring

/-- The concrete square: `c(e_1 + e_2)² = −2`, as `|e_1 + e_2|² = 2`. -/
theorem cliffordMul_basisFun_e1_add_e2_sq :
    cliffordMul (EuclideanSpace.basisFun (Fin 3) ℝ)
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) *
      cliffordMul (EuclideanSpace.basisFun (Fin 3) ℝ)
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) = (-2 : ℂ) • 1 := by
  rw [cliffordMul_basisFun_e1_add_e2]
  ext a c
  fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

section Derivative

open InnerProductSpace Manifold
open scoped ContDiff TensorProduct InnerProductSpace

/-- The form of `Cl(ℝⁿ)` is `-|v|²`. -/
theorem negNormSq_apply' {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    negNormSq (EuclideanSpace ℝ (Fin n)) v = -‖v‖ ^ 2 := by
  simp [negNormSq]

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {ρ : SpinRepresentation (EuclideanSpace ℝ (Fin n))} {U : ρ.Δ ≃ₗ[ℂ] S}

/-- `c(v)` depends linearly on `v`. -/
theorem cliffordOp_add (v w : EuclideanSpace ℝ (Fin n)) :
    cliffordOp ρ U (v + w) = cliffordOp ρ U v + cliffordOp ρ U w := by
  ext s
  simp [cliffordOp, TensorProduct.tmul_add]

/-- The Clifford relation `c(v)² = -|v|²`. -/
theorem cliffordOp_sq (v : EuclideanSpace ℝ (Fin n)) (s : S) :
    cliffordOp ρ U v (cliffordOp ρ U v s) = (-‖v‖ ^ 2 : ℝ) • s := by
  have h : ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (negNormSq (EuclideanSpace ℝ (Fin n))) v) *
      (1 ⊗ₜ CliffordAlgebra.ι (negNormSq (EuclideanSpace ℝ (Fin n))) v) =
      ((-‖v‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, CliffordAlgebra.ι_sq_scalar, one_mul,
      negNormSq_apply', Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, ← algebraMap_smul ℂ, Complex.coe_algebraMap,
      Algebra.TensorProduct.one_def]
  show U (ρ.clifford _ (U.symm (U (ρ.clifford _ (U.symm s))))) = _
  rw [U.symm_apply_apply, ← Module.End.mul_apply, ← map_mul, h, map_smul,
    map_one, LinearMap.smul_apply, Module.End.one_apply, map_smul, U.apply_symm_apply,
    Complex.coe_smul]

/-- Polarised: `c(e_i) c(e_j) + c(e_j) c(e_i) = -2 δ_ij` on the standard basis. -/
theorem cliffordOp_single_mul_add (i j : Fin n) (s : S) :
    cliffordOp ρ U (EuclideanSpace.single i 1) (cliffordOp ρ U (EuclideanSpace.single j 1) s) +
      cliffordOp ρ U (EuclideanSpace.single j 1) (cliffordOp ρ U (EuclideanSpace.single i 1) s) =
      (if i = j then (-2 : ℝ) else 0) • s := by
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1 with hv
  set w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1 with hw
  have h := cliffordOp_sq (ρ := ρ) (U := U) (v + w) s
  simp only [cliffordOp_add, LinearMap.add_apply, map_add, cliffordOp_sq] at h
  have hn : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 + (if i = j then (2 : ℝ) else 0) := by
    rw [norm_add_sq_real, hv, hw, EuclideanSpace.inner_single_left]
    by_cases hij : i = j <;> simp [hij, add_right_comm, mul_comm]
  rw [hn] at h
  by_cases hij : i = j
  · simp only [hij, if_true] at h ⊢
    linear_combination (norm := module) h
  · simp only [hij, if_false] at h ⊢
    linear_combination (norm := module) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin n → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e Set.univ) (hU : IsUnitarySpinModel ρ U)

/-- (D, 22) on the frame vector `e k`: only the forms `g (∇ e i, e j)` with `i < j` enter, with
the factor `1/2`, and so does `A`. -/
theorem spincDerivative_frame (a : (x : M) → TangentSpace I x →L[ℝ] ℝ) (ψ : M → S) (x : M)
    (k : Fin n) :
    spincDerivative he ρ U hU a ψ x (e k x) = frameDeriv e k ψ x
      + (1 / 2 : ℝ) • ∑ i, ∑ j with i < j, frameLeviCivitaCoeff he k i j x •
          cliffordOp ρ U (EuclideanSpace.single i 1)
            (cliffordOp ρ U (EuclideanSpace.single j 1) (ψ x))
      + (1 / 2 : ℝ) • (a x (e k x) • (Complex.I • ψ x)) := by
  have hk : ∀ (f : Fin n → ℝ) (v : S),
      ∑ l, (f l * he.coeff l x (e k x)) • v = f k • v := fun f v => by
    simp [IsLocalFrameOn.coeff_self he (Set.mem_univ x)]
  simp only [spincDerivative, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, smul_eq_mul, Finset.sum_smul, hk]
  rfl

/-- In a unitary model the connection forms and `A` act by skew-adjoint operators: for constant
spinors `⟪∇ s, t⟫ + ⟪s, ∇ t⟫ = 0`, so `∇^A` is a Hermitian connection. -/
theorem spincDerivative_skew (a : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (k : Fin n)
    (s t : S) :
    ⟪spincDerivative he ρ U hU a (fun _ => s) x (e k x), t⟫_ℂ +
      ⟪s, spincDerivative he ρ U hU a (fun _ => t) x (e k x)⟫_ℂ = 0 := by
  have hsk : ∀ (i j : Fin n), i < j → ∀ u w : S,
      ⟪cliffordOp ρ U (EuclideanSpace.single i 1) (cliffordOp ρ U (EuclideanSpace.single j 1) u),
        w⟫_ℂ + ⟪u, cliffordOp ρ U (EuclideanSpace.single i 1)
          (cliffordOp ρ U (EuclideanSpace.single j 1) w)⟫_ℂ = 0 := by
    intro i j hij u w
    rw [hU, hU, neg_neg, ← inner_add_right]
    have h := cliffordOp_single_mul_add (ρ := ρ) (U := U) j i w
    rw [if_neg (ne_of_gt hij), zero_smul] at h
    rw [h, inner_zero_right]
  rw [spincDerivative_frame, spincDerivative_frame, frameDeriv_const, frameDeriv_const]
  simp only [zero_add, inner_add_left, inner_add_right, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum, Complex.conj_ofReal, Complex.conj_I]
  have h0 : ∑ i, ∑ j with i < j, (frameLeviCivitaCoeff he k i j x : ℂ) *
      (⟪cliffordOp ρ U (EuclideanSpace.single i 1) (cliffordOp ρ U (EuclideanSpace.single j 1) s),
        t⟫_ℂ + ⟪s, cliffordOp ρ U (EuclideanSpace.single i 1)
          (cliffordOp ρ U (EuclideanSpace.single j 1) t)⟫_ℂ) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
      rw [hsk i j (Finset.mem_filter.1 hj).2 s t, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at h0
  linear_combination ((1 / 2 : ℝ) : ℂ) * h0

/-- The three Clifford factors `c_i c_j c_m` commuted past `c_m`. -/
theorem cliffordOp_pair_comm (i j m : Fin n) (s : S) :
    cliffordOp ρ U (EuclideanSpace.single i 1) (cliffordOp ρ U (EuclideanSpace.single j 1)
        (cliffordOp ρ U (EuclideanSpace.single m 1) s)) =
      cliffordOp ρ U (EuclideanSpace.single m 1) (cliffordOp ρ U (EuclideanSpace.single i 1)
        (cliffordOp ρ U (EuclideanSpace.single j 1) s))
      + (if i = m then (2 : ℝ) else 0) • cliffordOp ρ U (EuclideanSpace.single j 1) s
      - (if j = m then (2 : ℝ) else 0) • cliffordOp ρ U (EuclideanSpace.single i 1) s := by
  have h1 := cliffordOp_single_mul_add (ρ := ρ) (U := U) j m s
  have h2 := cliffordOp_single_mul_add (ρ := ρ) (U := U) i m
    (cliffordOp ρ U (EuclideanSpace.single j 1) s)
  have h1' := congrArg (cliffordOp ρ U (EuclideanSpace.single i 1)) h1
  simp only [map_add, ← Complex.coe_smul, map_smul] at h1'
  simp only [← Complex.coe_smul] at h2 ⊢
  split_ifs at h1' h2 ⊢ <;> push_cast at h1' h2 ⊢ <;>
    linear_combination (norm := module) h1' - h2

/-- `∇^A` is the connection induced by the Levi-Civita connection: it obeys the Leibniz rule
`∇(c(e_m) ψ) = c(∇ e_m) ψ + c(e_m) ∇ψ` with `∇_{e k} e m = ∑ j, g(∇_{e k} e_m, e_j) e j`. -/
theorem spincDerivative_cliffordOp [FiniteDimensional ℂ S]
    (a : (x : M) → TangentSpace I x →L[ℝ] ℝ) (ψ : M → S) (x : M)
    (hψ : MDifferentiableAt I 𝓘(ℝ, S) ψ x) (k m : Fin n) :
    spincDerivative he ρ U hU a (fun y => cliffordOp ρ U (EuclideanSpace.single m 1) (ψ y)) x
        (e k x) =
      (∑ j, frameLeviCivitaCoeff he k m j x • cliffordOp ρ U (EuclideanSpace.single j 1) (ψ x))
        + cliffordOp ρ U (EuclideanSpace.single m 1)
            (spincDerivative he ρ U hU a ψ x (e k x)) := by
  have : FiniteDimensional ℝ S := FiniteDimensional.trans ℝ ℂ S
  set c := fun i => cliffordOp ρ U (EuclideanSpace.single i 1) with hc
  have hd : frameDeriv e k (fun y => c m (ψ y)) x = c m (frameDeriv e k ψ x) :=
    frameDeriv_clm_comp e k (LinearMap.toContinuousLinearMap ((c m).restrictScalars ℝ)) hψ
  set Γ := fun i j => frameLeviCivitaCoeff he k i j x with hΓdef
  have hΓ : ∀ i j, Γ i j + Γ j i = 0 := fun i j => by
    simp only [hΓdef]
    exact frameLeviCivitaCoeff_add_swap he k i j x
  have key : ∑ i, ∑ j with i < j, Γ i j • c i (c j (c m (ψ x))) =
      c m (∑ i, ∑ j with i < j, Γ i j • c i (c j (ψ x)))
        + (2 : ℝ) • ∑ j, Γ m j • c j (ψ x) := by
    simp only [hc, map_sum, LinearMap.map_smul_of_tower]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      show Γ i j • _ = _ from congrArg (Γ i j • ·) (cliffordOp_pair_comm i j m (ψ x))]
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ i, ∑ j with i < j, Γ i j • (if i = m then (2 : ℝ) else 0) • c j (ψ x) =
        (2 : ℝ) • ∑ j with m < j, Γ m j • c j (ψ x) := by
      rw [Finset.sum_eq_single m]
      · simp [Finset.smul_sum, smul_comm (2 : ℝ)]
      · intro i _ hi; simp [hi]
      · simp
    have hB : ∑ i, ∑ j with i < j, Γ i j • (if j = m then (2 : ℝ) else 0) • c i (ψ x) =
        (2 : ℝ) • ∑ i with i < m, Γ i m • c i (ψ x) := by
      simp only [ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_comm (2 : ℝ)]
    simp only [hc] at hA hB
    rw [hA, hB]
    have hsplit : ∑ j, Γ m j • c j (ψ x) =
        ∑ j with m < j, Γ m j • c j (ψ x) - ∑ i with i < m, Γ i m • c i (ψ x) := by
      simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy m j with h | h | h
      · simp [h, h.not_gt]
      · subst h
        have := hΓ m m
        simp [show Γ m m = 0 by linarith]
      · rw [if_neg h.not_gt, if_pos h, zero_sub, ← neg_smul,
          show Γ m j = -Γ j m by linarith [hΓ m j]]
    rw [hsplit]
    module
  simp only [hc, hΓdef] at key hd
  rw [spincDerivative_frame, spincDerivative_frame, hd, key]
  simp only [map_add, map_sum, ← Complex.coe_smul, map_smul]
  simp only [Complex.coe_smul]
  module

/-- Changing `a` (so `A = i a`) by `b` changes the derivative by `1/2 i b ψ`: the computation
behind `D_{A + ib} = D_A + 1/2 c(ib)`. -/
theorem spincDerivative_add_form (a b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (ψ : M → S) (x : M)
    (k : Fin n) :
    spincDerivative he ρ U hU (fun y => a y + b y) ψ x (e k x) =
      spincDerivative he ρ U hU a ψ x (e k x) +
        (1 / 2 : ℝ) • (b x (e k x) • (Complex.I • ψ x)) := by
  rw [spincDerivative_frame, spincDerivative_frame]
  simp only [_root_.add_apply, add_smul, smul_add]
  abel

omit [IsManifold I ∞ M] in
/-- (D, 24): for `γ` with `γ⁻¹ dγ = i β` at `x`, `γ⁻¹ ∇^A (γ ψ) = ∇^{A + 2iβ} ψ`. -/
theorem spincDerivative_gauge {f : Fin n → (x : E) → TangentSpace 𝓘(ℝ, E) x}
    (hf : IsLocalFrameOn 𝓘(ℝ, E) E ∞ f Set.univ) (a β : E → E →L[ℝ] ℝ) (ψ : E → S) (γ : E → ℂ)
    (x : E) (hγ : HasFDerivAt γ ((β x).smulRight (Complex.I * γ x)) x) (hγx : γ x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ x) (k : Fin n) :
    (γ x)⁻¹ • spincDerivative hf ρ U hU a (fun y => γ y • ψ y) x (f k x) =
      spincDerivative hf ρ U hU (fun y => a y + (2 : ℝ) • β y) ψ x (f k x) := by
  have hd : fderiv ℝ (fun y => γ y • ψ y) x =
      γ x • fderiv ℝ ψ x + ((β x).smulRight (Complex.I * γ x)).smulRight (ψ x) :=
    (hγ.smul hψ.hasFDerivAt).fderiv
  have hfd : ∀ φ : E → S, frameDeriv f k φ x = fderiv ℝ φ x (f k x) := fun φ => by
    rw [frameDeriv, mfderiv_eq_fderiv]
    rfl
  have hsum : ∑ i, ∑ j with i < j, frameLeviCivitaCoeff hf k i j x •
        cliffordOp ρ U (EuclideanSpace.single i 1)
          (cliffordOp ρ U (EuclideanSpace.single j 1) (γ x • ψ x)) =
      γ x • ∑ i, ∑ j with i < j, frameLeviCivitaCoeff hf k i j x •
        cliffordOp ρ U (EuclideanSpace.single i 1)
          (cliffordOp ρ U (EuclideanSpace.single j 1) (ψ x)) := by
    simp only [map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have key : ∀ (X : E) (z : S),
      (γ x)⁻¹ • ((γ x • fderiv ℝ ψ x + ((β x).smulRight (Complex.I * γ x)).smulRight (ψ x)) X +
          (1 / 2 : ℝ) • γ x • z + (1 / 2 : ℝ) • (a x X • (Complex.I • γ x • ψ x))) =
        fderiv ℝ ψ x X + (1 / 2 : ℝ) • z +
          (1 / 2 : ℝ) • ((a x + (2 : ℝ) • β x) X • (Complex.I • ψ x)) := by
    intro X z
    simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    simp only [← Complex.coe_smul, smul_add, smul_smul]
    simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    match_scalars <;> field_simp
    ring
  erw [spincDerivative_frame, spincDerivative_frame, hfd, hfd, hd, hsum]
  exact key _ _

end Derivative

section Example

open InnerProductSpace Manifold InnerProductSpace.SpinRepresentation
open scoped ContDiff TensorProduct InnerProductSpace

/-- For the module `c(e_j) = -iσ_j` the Clifford multiplication of the derivative is
`SpincFrame.cliffordMul` in the standard basis. -/
theorem cliffordOp_pauliModel (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordOp pauliModel pauliModelEquiv v =
      Matrix.toEuclideanLin (cliffordMul (EuclideanSpace.basisFun (Fin 3) ℝ) v) := by
  have hM : pauliModelMap v = cliffordMul (EuclideanSpace.basisFun (Fin 3) ℝ) v := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliModelMap, cliffordMul, Fin.sum_univ_three, pauli] <;> ring
  ext1 s
  exact (pauliModel_clifford_apply v s).trans (by rw [hM]; rfl)

/-- A value: `c(e₂) (1, 0) = (-i, 0)`, not its negative. -/
theorem cliffordOp_pauliModel_two :
    cliffordOp pauliModel pauliModelEquiv (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 (-Complex.I) := by
  rw [cliffordOp_pauliModel]
  ext i
  fin_cases i <;> simp [cliffordMul, pauli, Fin.sum_univ_three, Matrix.toLpLin_apply, dotProduct]

/-- A real example: the module `-iσ_j` on `ℂ²` is a unitary spin representation. -/
theorem isUnitarySpinModel_pauliModel : IsUnitarySpinModel pauliModel pauliModelEquiv :=
  pauliModel_skew

/-- Non-example: with the Hermitian product stretched along the second axis the same
representation is not unitary. -/
theorem not_isUnitarySpinModel_stretch :
    ¬ IsUnitarySpinModel pauliModel
      ((LinearEquiv.piCongrRight fun i : Fin 2 =>
          LinearEquiv.smulOfUnit (if i = 1 then Units.mk0 (2 : ℂ) two_ne_zero else 1)).trans
        pauliModelEquiv) := by
  intro h
  have h := h (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have he0 : pauliModel.clifford (1 ⊗ₜ CliffordAlgebra.ι (negNormSq (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single 0 1)) = Matrix.toLinAlgEquiv' (-Complex.I • pauli 0) := by
    refine (pauliModelHom_ι _).trans (congrArg _ ?_)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliModelMap, pauli]
  set D : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.piCongrRight fun i : Fin 2 =>
    LinearEquiv.smulOfUnit (if i = 1 then Units.mk0 (2 : ℂ) two_ne_zero else 1) with hD
  have hv : ∀ u : EuclideanSpace ℂ (Fin 2),
      cliffordOp pauliModel (D.trans pauliModelEquiv) (EuclideanSpace.single 0 1) u =
        WithLp.toLp 2 (D (Matrix.toLinAlgEquiv' (-Complex.I • pauli 0) (D.symm u.ofLp))) := by
    intro u
    show pauliModelEquiv (D (pauliModel.clifford _ (D.symm u.ofLp))) = _
    rw [he0]
    rfl
  rw [hv, hv] at h
  simp [hD, pauli, PiLp.inner_apply, Fin.sum_univ_two, dotProduct,
    Matrix.toLinAlgEquiv'_apply, LinearEquiv.piCongrRight_symm, LinearEquiv.smulOfUnit,
    Units.smul_def] at h
  norm_num [Complex.ext_iff] at h

/-- On the coordinate frame, which is orthonormal for the flat metric, the forms vanish:
`∇^A ψ = dψ + 1/2 i a ψ`. -/
theorem spincDerivative_stdFrame
    (a : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x →L[ℝ] ℝ)
    (ψ : (Fin 3 → ℝ) → EuclideanSpace ℂ (Fin 2)) (x : Fin 3 → ℝ) (k : Fin 3) :
    spincDerivative isLocalFrameOn_stdFrame pauliModel pauliModelEquiv isUnitarySpinModel_pauliModel a ψ x
        (stdFrame k x) =
      frameDeriv stdFrame k ψ x + (1 / 2 : ℝ) • (a x (stdFrame k x) • (Complex.I • ψ x)) := by
  rw [spincDerivative_frame]
  simp [frameLeviCivitaCoeff_stdFrame]

/-- A value with curvature: on the frame `∂₀, exp x₀ ∂₁, ∂₂` one has `g (∇ e₀, e₁) = -1` along
`e₁`, so a constant spinor `(1, 0)` has derivative `-1/2 c(e₀) c(e₁) (1, 0) = (i/2, 0)` there. -/
theorem spincDerivative_expFrame_one (x : Fin 3 → ℝ) :
    spincDerivative isLocalFrameOn_expFrame pauliModel pauliModelEquiv isUnitarySpinModel_pauliModel
        (fun _ => 0) (fun _ => EuclideanSpace.single 0 1) x (expFrame 1 x) =
      EuclideanSpace.single 0 (Complex.I / 2) := by
  rw [spincDerivative_frame, frameDeriv_const]
  simp [Finset.sum_filter, Fin.sum_univ_three, frameLeviCivitaCoeff, structureFunction_expFrame,
    cliffordOp_pauliModel, cliffordMul, pauli]
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct]
  ring

/-- A value of the flat connection with `a = dx₀`: on `∂₀` the spinor `(x₀, 0)` has derivative
`(1 + i x₀ / 2, 0)`. -/
theorem spincDerivative_stdFrame_zero (x : Fin 3 → ℝ) :
    spincDerivative isLocalFrameOn_stdFrame pauliModel pauliModelEquiv isUnitarySpinModel_pauliModel
        (fun _ => ContinuousLinearMap.proj 0)
        (fun y => (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) x (stdFrame 0 x) =
      EuclideanSpace.single 0 (1 + Complex.I * (x 0 : ℂ) / 2) := by
  have hd : frameDeriv stdFrame 0
      (fun y : Fin 3 → ℝ => (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) x =
      EuclideanSpace.single 0 1 := by
    rw [frameDeriv, mfderiv_eq_fderiv, stdFrame, diagFrame_apply]
    erw [((hasFDerivAt_apply (0 : Fin 3) x).smul_const _).fderiv]
    show ((1 : ℝ) • Pi.single 0 1 : Fin 3 → ℝ) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = _
    simp
  erw [spincDerivative_stdFrame, hd, ContinuousLinearMap.proj_apply]
  rw [stdFrame, diagFrame_apply]
  ext i
  fin_cases i <;> simp
  ring

end Example

end SpincFrame.Checks

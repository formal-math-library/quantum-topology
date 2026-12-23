import Canon.Algebra.Vertex.Conformal.Segal
import Canon.Algebra.Vertex.Virasoro.TorusPartition
import Canon.Lemmas.Virasoro.JointSpectrum
import Canon.Lemmas.Virasoro.OscillatorTorus

/-!
# Tests for the torus partition function

General properties (the form in `q` and `q̄`, the sum over an eigenbasis, invariance under
`τ ↦ τ + 1` for integral spins), the topological case (trivial action), and the free boson with
both chiralities on the tensor product of two Fock spaces.
-/

noncomputable section

namespace VirasoroAlgebra

open scoped UpperHalfPlane TensorProduct
open Complex Module

section General

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- The central charges of a module over two copies of the Virasoro algebra are the central
charges, in the sense of `HasCentralCharge`, of the two modules over one copy obtained by
restricting along the two inclusions. -/
theorem hasCentralCharges_iff_hasCentralCharge (c cbar : ℂ) :
    HasCentralCharges H c cbar ↔
      @HasCentralCharge H _ _
        (LieRingModule.compLieHom H (LieHom.inl ℂ VirasoroAlgebra VirasoroAlgebra)) c ∧
      @HasCentralCharge H _ _
        (LieRingModule.compLieHom H (LieHom.inr ℂ VirasoroAlgebra VirasoroAlgebra)) cbar :=
  Iff.rfl

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- On a nonzero state space the central charges are determined by the module. -/
theorem HasCentralCharges.unique [Nontrivial H] {c cbar c' cbar' : ℂ}
    (h : HasCentralCharges H c cbar) (h' : HasCentralCharges H c' cbar') :
    c = c' ∧ cbar = cbar' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact ⟨smul_left_injective ℂ hv ((h.1 v).symm.trans (h'.1 v)),
    smul_left_injective ℂ hv ((h.2 v).symm.trans (h'.2 v))⟩

/-- The partition function depends only on the state space: on a nonzero state space the action
determines the central charges, so any two proofs of `HasCentralCharges` give the same
function. -/
theorem torusPartitionFunction_eq_of_hasCentralCharges [Nontrivial H] {c cbar c' cbar' : ℂ}
    (hc : HasCentralCharges H c cbar) (hc' : HasCentralCharges H c' cbar') (τ : ℍ) :
    torusPartitionFunction H hc τ = torusPartitionFunction H hc' τ := by
  obtain ⟨rfl, rfl⟩ := hc.unique hc'
  rfl

/-- The zero modes of the two copies of the Virasoro algebra commute. -/
theorem commute_toEnd_zeroModes :
    Commute (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L 0, 0))
      (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (0, L 0)) := by
  have h : ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra),
      ((0, L 0) : VirasoroAlgebra × VirasoroAlgebra)⁆ = 0 := by
    rw [LieAlgebra.Prod.bracket_apply]
    simp
  ext v
  have h2 : ⁅⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra),
      ((0, L 0) : VirasoroAlgebra × VirasoroAlgebra)⁆, v⁆ = 0 := by
    rw [h, zero_lie]
  rw [lie_lie, sub_eq_zero] at h2
  exact h2

/-- The Hamiltonian and the rotation generator add up to `2 (L₀ - c/24)`. -/
theorem hamiltonian_add_rotationGenerator (c cbar : ℂ) :
    hamiltonian H c cbar + rotationGenerator H c cbar =
      (2 : ℂ) • (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L 0, 0) -
        (c / 24) • (1 : Module.End ℂ H)) := by
  unfold hamiltonian rotationGenerator
  module

/-- The Hamiltonian minus the rotation generator is `2 (L̄₀ - c̄/24)`. -/
theorem hamiltonian_sub_rotationGenerator (c cbar : ℂ) :
    hamiltonian H c cbar - rotationGenerator H c cbar =
      (2 : ℂ) • (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (0, L 0) -
        (cbar / 24) • (1 : Module.End ℂ H)) := by
  unfold hamiltonian rotationGenerator
  module

/-- The weight of the pair `(E, p) = (h + h̄ - (c + c̄)/24, h - h̄ - (c - c̄)/24)` in the trace is
`q^{h - c/24} q̄^{h̄ - c̄/24}` with `q = e^{2πiτ}`. -/
theorem exp_weight_eq (τ : ℍ) (h hbar c cbar : ℂ) :
    cexp (I * (2 * Real.pi * τ.re) * (h - hbar - (c - cbar) / 24) -
        2 * Real.pi * τ.im * (h + hbar - (c + cbar) / 24)) =
      cexp (2 * Real.pi * I * τ * (h - c / 24)) *
        cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ * (hbar - cbar / 24))) := by
  rw [← Complex.exp_add]
  congr 1
  have hτ : (τ : ℂ) = τ.re + τ.im * I := Complex.ext (by simp) (by simp)
  have hτ' : (starRingEnd ℂ) (τ : ℂ) = τ.re - τ.im * I := Complex.ext (by simp) (by simp)
  rw [hτ', hτ]
  linear_combination (-(2 * Real.pi * τ.im * (h - c / 24 + hbar - cbar / 24))) * Complex.I_sq

/-- The partition function written in terms of `q = e^{2πiτ}`: the trace of
`q^{L₀ - c/24} q̄^{L̄₀ - c̄/24}`, taken over the joint spectrum of the zero modes `L₀` and `L̄₀`. -/
theorem torusPartitionFunction_eq_tsum_weights {c cbar : ℂ} (hc : HasCentralCharges H c cbar)
    (τ : ℍ) :
    torusPartitionFunction H hc τ = ∑' p : ℂ × ℂ,
      (finrank ℂ ↥((LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H
          (L 0, 0)).maxGenEigenspace p.1 ⊓
        (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H
          (0, L 0)).maxGenEigenspace p.2) : ℂ) *
        (cexp (2 * Real.pi * I * τ * (p.1 - c / 24)) *
          cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ * (p.2 - cbar / 24)))) := by
  let φ : ℂ × ℂ ≃ ℂ × ℂ :=
    { toFun := fun p => (p.1 + p.2 - (c + cbar) / 24, p.1 - p.2 - (c - cbar) / 24)
      invFun := fun p => ((p.1 + p.2) / 2 + c / 24, (p.1 - p.2) / 2 + cbar / 24)
      left_inv := fun p => Prod.ext (by ring) (by ring)
      right_inv := fun p => Prod.ext (by ring) (by ring) }
  unfold torusPartitionFunction
  rw [← φ.tsum_eq]
  refine tsum_congr fun p => ?_
  have hsec : (hamiltonian H c cbar).maxGenEigenspace (φ p).1 ⊓
      (rotationGenerator H c cbar).maxGenEigenspace (φ p).2 =
      (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L 0, 0)).maxGenEigenspace p.1 ⊓
        (LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (0, L 0)).maxGenEigenspace p.2 :=
    Module.End.maxGenEigenspace_add_sub_smul_inf commute_toEnd_zeroModes p.1 p.2 _ _
  rw [hsec]
  congr 1
  exact exp_weight_eq τ p.1 p.2 c cbar

/-- If the state space has a basis of joint eigenvectors of `L₀` and `L̄₀`, with eigenvalues
`h i` and `h̄ i`, the partition function is the sum of the diagonal entries
`q^{h i - c/24} q̄^{h̄ i - c̄/24}` of `q^{L₀ - c/24} q̄^{L̄₀ - c̄/24}` in this basis, whenever that
sum converges. -/
theorem torusPartitionFunction_eq_tsum_basis {ι : Type*} (b : Basis ι ℂ H) (h hbar : ι → ℂ)
    (hL : ∀ i, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), b i⁆ = h i • b i)
    (hLbar : ∀ i, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), b i⁆ = hbar i • b i)
    {c cbar : ℂ} (hc : HasCentralCharges H c cbar) (τ : ℍ)
    (hs : Summable fun i => cexp (2 * Real.pi * I * τ * (h i - c / 24)) *
      cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ * (hbar i - cbar / 24)))) :
    torusPartitionFunction H hc τ = ∑' i, cexp (2 * Real.pi * I * τ * (h i - c / 24)) *
      cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ * (hbar i - cbar / 24))) := by
  have hf : ∀ i, hamiltonian H c cbar (b i) = (h i + hbar i - (c + cbar) / 24) • b i := by
    intro i
    simp only [hamiltonian, LinearMap.sub_apply, LinearMap.add_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, Module.End.one_apply, hL, hLbar]
    module
  have hg : ∀ i, rotationGenerator H c cbar (b i) = (h i - hbar i - (c - cbar) / 24) • b i := by
    intro i
    simp only [rotationGenerator, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, Module.End.one_apply, hL, hLbar]
    module
  have key := Module.End.tsum_finrank_maxGenEigenspace_inf_mul b hf hg
    (fun p : ℂ × ℂ => cexp (I * (2 * Real.pi * τ.re) * p.2 - 2 * Real.pi * τ.im * p.1))
    (by simpa only [exp_weight_eq] using hs)
  unfold torusPartitionFunction
  rw [key]
  exact tsum_congr fun i => exp_weight_eq τ (h i) (hbar i) c cbar

/-- Modular invariance under `τ ↦ τ + 1`: if the rotation generator has integral spectrum (all
spins `h - h̄ - (c - c̄)/24` are integers), the partition function has period `1`. -/
theorem torusPartitionFunction_vadd_one {c cbar : ℂ} (hc : HasCentralCharges H c cbar)
    (hspin : ∀ E p : ℂ, (hamiltonian H c cbar).maxGenEigenspace E ⊓
      (rotationGenerator H c cbar).maxGenEigenspace p ≠ ⊥ → ∃ n : ℤ, p = n) (τ : ℍ) :
    torusPartitionFunction H hc ((1 : ℝ) +ᵥ τ) = torusPartitionFunction H hc τ := by
  unfold torusPartitionFunction
  refine tsum_congr fun p => ?_
  by_cases hp : (hamiltonian H c cbar).maxGenEigenspace p.1 ⊓
      (rotationGenerator H c cbar).maxGenEigenspace p.2 = ⊥
  · rw [hp, finrank_bot, Nat.cast_zero, zero_mul, zero_mul]
  · obtain ⟨n, hn⟩ := hspin p.1 p.2 hp
    congr 1
    rw [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, hn]
    have e : I * (2 * Real.pi * ((1 + τ.re : ℝ) : ℂ)) * (n : ℂ) - 2 * Real.pi * τ.im * p.1 =
        I * (2 * Real.pi * τ.re) * (n : ℂ) - 2 * Real.pi * τ.im * p.1 +
          (n : ℂ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- A trivial action has central charges `0`. -/
theorem hasCentralCharges_zero_of_isTrivial
    [LieModule.IsTrivial (VirasoroAlgebra × VirasoroAlgebra) H] : HasCentralCharges H 0 0 :=
  ⟨fun v => by rw [trivial_lie_zero, zero_smul], fun v => by rw [trivial_lie_zero, zero_smul]⟩

/-- The topological case: if both copies of the Virasoro algebra act trivially, the partition
function is constant, equal to the dimension of the state space; for a state space of infinite
dimension the trace diverges and the value is `0`, as `finrank` is. -/
theorem torusPartitionFunction_of_isTrivial
    [LieModule.IsTrivial (VirasoroAlgebra × VirasoroAlgebra) H]
    (hc : HasCentralCharges H 0 0) (τ : ℍ) :
    torusPartitionFunction H hc τ = finrank ℂ H := by
  let b := Basis.ofVectorSpace ℂ H
  have hf : ∀ i, hamiltonian H 0 0 (b i) = (0 : ℂ) • b i := by
    intro i
    simp [hamiltonian, trivial_lie_zero]
  have hg : ∀ i, rotationGenerator H 0 0 (b i) = (0 : ℂ) • b i := by
    intro i
    simp [rotationGenerator, trivial_lie_zero]
  unfold torusPartitionFunction
  rw [tsum_eq_single (0, 0)]
  · rw [Module.End.finrank_maxGenEigenspace_inf_of_basis b hf hg, finrank_eq_nat_card_basis b]
    simp
  · intro p hp
    rw [Module.End.finrank_maxGenEigenspace_inf_of_basis b hf hg]
    have hemp : IsEmpty {i : Basis.ofVectorSpaceIndex ℂ H // (0 : ℂ) = p.1 ∧ (0 : ℂ) = p.2} :=
      ⟨fun i => hp (Prod.ext i.2.1.symm i.2.2.symm)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]

/-- A state space of infinite dimension with trivial action is outside the domain of the
notion: the trace diverges, and the value is the default `0`. -/
theorem torusPartitionFunction_of_isTrivial_of_not_finite
    [LieModule.IsTrivial (VirasoroAlgebra × VirasoroAlgebra) H] (hH : ¬ Module.Finite ℂ H)
    (hc : HasCentralCharges H 0 0) (τ : ℍ) : torusPartitionFunction H hc τ = 0 := by
  rw [torusPartitionFunction_of_isTrivial hc τ, finrank_of_not_finite hH, Nat.cast_zero]

end General

section Trivial

/-- The one-dimensional theory: on `ℂ` with the trivial action the partition function is `1`. -/
theorem torusPartitionFunction_complex [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) ℂ]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) ℂ]
    [LieModule.IsTrivial (VirasoroAlgebra × VirasoroAlgebra) ℂ] (hc : HasCentralCharges ℂ 0 0)
    (τ : ℍ) : torusPartitionFunction ℂ hc τ = 1 := by
  rw [torusPartitionFunction_of_isTrivial hc τ, finrank_self, Nat.cast_one]

end Trivial

section FreeBoson

open Virasoro.Oscillator

/-- On a module over two copies of the Virasoro algebra whose zero modes are those of the free
boson of momenta `(μ, ν)` and whose central charges are `(1, 1)`, the Hamiltonian and the
rotation generator are combinations of the two oscillator zero modes and the identity. -/
theorem hamiltonian_rotationGenerator_freeBoson (μ ν : ℂ)
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    (hL : ∀ v : Fock ⊗[ℂ] Fock, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L μ 0).rTensor Fock v)
    (hL' : ∀ v : Fock ⊗[ℂ] Fock, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L ν 0).lTensor Fock v) :
    hamiltonian (Fock ⊗[ℂ] Fock) 1 1 =
        (1 : ℂ) • (Virasoro.Oscillator.L μ 0).rTensor Fock +
          (1 : ℂ) • (Virasoro.Oscillator.L ν 0).lTensor Fock +
          (-(1 / 12) : ℂ) • (1 : Module.End ℂ (Fock ⊗[ℂ] Fock)) ∧
      rotationGenerator (Fock ⊗[ℂ] Fock) 1 1 =
        (1 : ℂ) • (Virasoro.Oscillator.L μ 0).rTensor Fock +
          (-1 : ℂ) • (Virasoro.Oscillator.L ν 0).lTensor Fock +
          (0 : ℂ) • (1 : Module.End ℂ (Fock ⊗[ℂ] Fock)) := by
  have e₁ : LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock) (L 0, 0) =
      (Virasoro.Oscillator.L μ 0).rTensor Fock := LinearMap.ext hL
  have e₂ : LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock) (0, L 0) =
      (Virasoro.Oscillator.L ν 0).lTensor Fock := LinearMap.ext hL'
  constructor
  · rw [hamiltonian, e₁, e₂]
    module
  · rw [rotationGenerator, e₁, e₂]
    module

/-- The partition function of the free boson of momenta `(μ, ν)`:
`Z(τ) = q^{μ²/2 - 1/24} q̄^{ν²/2 - 1/24} χ(q) χ(q̄)` with `χ(z) = ∑ z^{level}` over all
monomials of the Fock space (the generating function of partitions, `∏ (1 - zⁿ)⁻¹`), for every
`τ` in the upper half-plane.  Only the zero modes and the central charges enter. -/
theorem torusPartitionFunction_freeBoson (μ ν : ℂ)
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    (hL : ∀ v : Fock ⊗[ℂ] Fock, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L μ 0).rTensor Fock v)
    (hL' : ∀ v : Fock ⊗[ℂ] Fock, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L ν 0).lTensor Fock v)
    (hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1) (τ : ℍ) :
    torusPartitionFunction (Fock ⊗[ℂ] Fock) hc τ =
      cexp (2 * Real.pi * I * τ * (μ ^ 2 / 2 - 1 / 24)) *
        cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ * (ν ^ 2 / 2 - 1 / 24))) *
        (∑' s : ℕ →₀ ℕ, cexp (2 * Real.pi * I * τ) ^ level s) *
        ∑' s : ℕ →₀ ℕ, cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ)) ^ level s := by
  obtain ⟨hF, hG⟩ := hamiltonian_rotationGenerator_freeBoson μ ν hL hL'
  have hU : (2 * Real.pi * I * (τ : ℂ)).re < 0 := by
    have h : (2 * Real.pi * I * (τ : ℂ)).re = -(2 * Real.pi * τ.im) := by simp
    rw [h]
    have := τ.im_pos
    have := Real.pi_pos
    nlinarith
  have hW : (-(2 * Real.pi * I * (starRingEnd ℂ) (τ : ℂ))).re < 0 := by
    have h : (-(2 * Real.pi * I * (starRingEnd ℂ) (τ : ℂ))).re = -(2 * Real.pi * τ.im) := by simp
    rw [h]
    have := τ.im_pos
    have := Real.pi_pos
    nlinarith
  have key := tsum_finrank_maxGenEigenspace_inf_mul_fock μ ν hF hG
    (fun p : ℂ × ℂ => cexp (I * (2 * Real.pi * τ.re) * p.2 - 2 * Real.pi * τ.im * p.1)) hU hW
    (2 * Real.pi * I * τ * (μ ^ 2 / 2 - 1 / 24) +
      -(2 * Real.pi * I * (starRingEnd ℂ) τ * (ν ^ 2 / 2 - 1 / 24)))
    (fun m n => by
      have hτ : (τ : ℂ) = τ.re + τ.im * I := Complex.ext (by simp) (by simp)
      have hτ' : (starRingEnd ℂ) (τ : ℂ) = τ.re - τ.im * I := Complex.ext (by simp) (by simp)
      rw [hτ', hτ]
      congr 1
      linear_combination (-(2 * Real.pi * τ.im *
        ((m : ℂ) + μ ^ 2 / 2 + ((n : ℂ) + ν ^ 2 / 2) - 1 / 12))) * Complex.I_sq)
  rw [Complex.exp_add] at key
  exact key

/-- Under `τ ↦ τ + 1` the partition function of the free boson of momenta `(μ, ν)` is multiplied
by `e^{πi(μ² - ν²)}`, the phase of the spin `(μ² - ν²)/2` of the momentum sector. -/
theorem torusPartitionFunction_freeBoson_vadd_one (μ ν : ℂ)
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    (hL : ∀ v : Fock ⊗[ℂ] Fock, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L μ 0).rTensor Fock v)
    (hL' : ∀ v : Fock ⊗[ℂ] Fock, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L ν 0).lTensor Fock v)
    (hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1) (τ : ℍ) :
    torusPartitionFunction (Fock ⊗[ℂ] Fock) hc ((1 : ℝ) +ᵥ τ) =
      cexp (Real.pi * I * (μ ^ 2 - ν ^ 2)) * torusPartitionFunction (Fock ⊗[ℂ] Fock) hc τ := by
  rw [torusPartitionFunction_freeBoson μ ν hL hL' hc τ,
    torusPartitionFunction_freeBoson μ ν hL hL' hc ((1 : ℝ) +ᵥ τ), UpperHalfPlane.coe_vadd]
  have e1 : cexp (2 * Real.pi * I * (((1 : ℝ) : ℂ) + τ)) = cexp (2 * Real.pi * I * τ) := by
    have h := Complex.exp_periodic (2 * Real.pi * I * τ)
    rw [← h]
    congr 1
    push_cast
    ring
  have e2 : cexp (-(2 * Real.pi * I * (starRingEnd ℂ) (((1 : ℝ) : ℂ) + τ))) =
      cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ)) := by
    have h := Complex.exp_periodic (-(2 * Real.pi * I * (starRingEnd ℂ) (((1 : ℝ) : ℂ) + τ)))
    rw [← h]
    congr 1
    rw [map_add, Complex.conj_ofReal]
    push_cast
    ring
  have e3 : cexp (2 * Real.pi * I * (((1 : ℝ) : ℂ) + τ) * (μ ^ 2 / 2 - 1 / 24)) *
      cexp (-(2 * Real.pi * I * (starRingEnd ℂ) (((1 : ℝ) : ℂ) + τ) * (ν ^ 2 / 2 - 1 / 24))) =
      cexp (Real.pi * I * (μ ^ 2 - ν ^ 2)) * (cexp (2 * Real.pi * I * τ * (μ ^ 2 / 2 - 1 / 24)) *
        cexp (-(2 * Real.pi * I * (starRingEnd ℂ) τ * (ν ^ 2 / 2 - 1 / 24)))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, map_add, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3]
  ring

/-- The free boson at `τ = k + i` for an integer `k`: the partition function is
`e^{πik(μ² - ν²)} e^{-2π((μ² + ν²)/2 - 1/12)} χ(e^{-2π})²`.  The spin `(μ² - ν²)/2` of the momentum
sector enters the phase, the vacuum energy `-(c + c̄)/24 = -1/12` the modulus. -/
theorem torusPartitionFunction_freeBoson_intCast_vadd_I (μ ν : ℂ)
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    (hL : ∀ v : Fock ⊗[ℂ] Fock, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L μ 0).rTensor Fock v)
    (hL' : ∀ v : Fock ⊗[ℂ] Fock, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L ν 0).lTensor Fock v)
    (hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1) (k : ℤ) :
    torusPartitionFunction (Fock ⊗[ℂ] Fock) hc ((k : ℝ) +ᵥ UpperHalfPlane.I) =
      cexp (Real.pi * I * k * (μ ^ 2 - ν ^ 2) - 2 * Real.pi * ((μ ^ 2 + ν ^ 2) / 2 - 1 / 12)) *
        ((∑' s : ℕ →₀ ℕ, Real.exp (-(2 * Real.pi)) ^ level s : ℝ) : ℂ) ^ 2 := by
  obtain ⟨hF, hG⟩ := hamiltonian_rotationGenerator_freeBoson μ ν hL hL'
  exact tsum_finrank_maxGenEigenspace_inf_mul_fock_of_int μ ν hF hG
    (fun p : ℂ × ℂ => cexp (I * (2 * Real.pi * ((k : ℝ) +ᵥ UpperHalfPlane.I).re) * p.2 -
      2 * Real.pi * ((k : ℝ) +ᵥ UpperHalfPlane.I).im * p.1)) k (-k)
    (Real.pi * I * k * (μ ^ 2 - ν ^ 2) - 2 * Real.pi * ((μ ^ 2 + ν ^ 2) / 2 - 1 / 12))
    (fun m n => by
      simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, UpperHalfPlane.I_re,
        UpperHalfPlane.I_im]
      congr 1
      push_cast
      ring)

/-- The free boson with both chiralities exists, and its partition function is computed with
nothing assumed: two copies of the Virasoro algebra act on the tensor product of two Fock spaces,
the holomorphic copy on the first factor by the oscillator operators of momentum `μ`, the
antiholomorphic copy on the second factor by those of momentum `ν`, with central charges `(1, 1)`,
and at `τ = k + i` the partition function of this state space is
`e^{πik(μ² - ν²)} e^{-2π((μ² + ν²)/2 - 1/12)} χ(e^{-2π})²`. -/
theorem exists_freeBoson (μ ν : ℂ) :
    ∃ (_ : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock))
      (_ : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock))
      (hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1),
      (∀ (n : ℤ) (v : Fock ⊗[ℂ] Fock),
        ⁅((L n, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
          (Virasoro.Oscillator.L μ n).rTensor Fock v) ∧
      (∀ (n : ℤ) (v : Fock ⊗[ℂ] Fock),
        ⁅((0, L n) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
          (Virasoro.Oscillator.L ν n).lTensor Fock v) ∧
      ∀ k : ℤ, torusPartitionFunction (Fock ⊗[ℂ] Fock) hc ((k : ℝ) +ᵥ UpperHalfPlane.I) =
        cexp (Real.pi * I * k * (μ ^ 2 - ν ^ 2) - 2 * Real.pi * ((μ ^ 2 + ν ^ 2) / 2 - 1 / 12)) *
          ((∑' s : ℕ →₀ ℕ, Real.exp (-(2 * Real.pi)) ^ level s : ℝ) : ℂ) ^ 2 := by
  obtain ⟨i₁, i₂, h₁, h₂, h₃, h₄⟩ := exists_lieModule_fock_tensor_fock μ ν
  have hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1 :=
    ⟨fun v => by rw [h₃ v, one_smul], fun v => by rw [h₄ v, one_smul]⟩
  exact ⟨i₁, i₂, hc, h₁, h₂, fun k =>
    torusPartitionFunction_freeBoson_intCast_vadd_I μ ν (h₁ 0) (h₂ 0) hc k⟩

/-- On the imaginary axis, at `τ = i`, the partition function of the free boson is
`e^{-2π((μ² + ν²)/2 - 1/12)} χ(e^{-2π})²`: the vacuum energy `-(c + c̄)/24 = -1/12` enters the
exponent. -/
theorem torusPartitionFunction_freeBoson_I (μ ν : ℂ)
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    (hL : ∀ v : Fock ⊗[ℂ] Fock, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L μ 0).rTensor Fock v)
    (hL' : ∀ v : Fock ⊗[ℂ] Fock, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L ν 0).lTensor Fock v)
    (hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1) :
    torusPartitionFunction (Fock ⊗[ℂ] Fock) hc UpperHalfPlane.I =
      cexp (-(2 * Real.pi * ((μ ^ 2 + ν ^ 2) / 2 - 1 / 12))) *
        ((∑' s : ℕ →₀ ℕ, Real.exp (-(2 * Real.pi)) ^ level s : ℝ) : ℂ) ^ 2 := by
  have h := torusPartitionFunction_freeBoson_intCast_vadd_I μ ν hL hL' hc 0
  rw [Int.cast_zero, zero_vadd] at h
  rw [h]
  congr 2
  push_cast
  ring

/-- The partition function of the free boson does not vanish at `τ = i`. -/
theorem torusPartitionFunction_freeBoson_I_ne_zero (μ ν : ℂ)
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    (hL : ∀ v : Fock ⊗[ℂ] Fock, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L μ 0).rTensor Fock v)
    (hL' : ∀ v : Fock ⊗[ℂ] Fock, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L ν 0).lTensor Fock v)
    (hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1) :
    torusPartitionFunction (Fock ⊗[ℂ] Fock) hc UpperHalfPlane.I ≠ 0 := by
  rw [torusPartitionFunction_freeBoson_I μ ν hL hL' hc]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 tsum_exp_neg_two_pi_pow_level_pos.ne'))

/-- The momentum sector `(1, 0)` of the free boson has spin `1/2`: its partition function changes
sign under `τ ↦ τ + 1`, so it is not invariant. -/
theorem torusPartitionFunction_freeBoson_one_zero_vadd_one_ne
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)]
    (hL : ∀ v : Fock ⊗[ℂ] Fock, ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L 1 0).rTensor Fock v)
    (hL' : ∀ v : Fock ⊗[ℂ] Fock, ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      (Virasoro.Oscillator.L 0 0).lTensor Fock v)
    (hc : HasCentralCharges (Fock ⊗[ℂ] Fock) 1 1) :
    torusPartitionFunction (Fock ⊗[ℂ] Fock) hc ((1 : ℝ) +ᵥ UpperHalfPlane.I) ≠
      torusPartitionFunction (Fock ⊗[ℂ] Fock) hc UpperHalfPlane.I := by
  intro h
  have h1 := torusPartitionFunction_freeBoson_vadd_one 1 0 hL hL' hc UpperHalfPlane.I
  have h2 := torusPartitionFunction_freeBoson_I_ne_zero 1 0 hL hL' hc
  rw [h] at h1
  have h3 : cexp (Real.pi * I * ((1 : ℂ) ^ 2 - 0 ^ 2)) = -1 := by
    rw [show (Real.pi : ℂ) * I * ((1 : ℂ) ^ 2 - 0 ^ 2) = Real.pi * I by ring, Complex.exp_pi_mul_I]
  rw [h3] at h1
  exact h2 (by linear_combination (1 / 2 : ℂ) * h1)

end FreeBoson

end VirasoroAlgebra

end

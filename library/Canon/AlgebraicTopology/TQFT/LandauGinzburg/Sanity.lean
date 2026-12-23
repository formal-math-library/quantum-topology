import Canon.AlgebraicTopology.TQFT.LandauGinzburg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace LandauGinzburgSanity

section Multivariable

open MvPolynomial

/-- The cubic superpotential `X³ − 3X` in one variable. -/
def cubicMv : MvPolynomial (Fin 1) ℂ := X 0 ^ 3 - C 3 * X 0

/-- The saddle `X₀ X₁` in two variables. -/
def saddle : MvPolynomial (Fin 2) ℂ := X 0 * X 1

lemma pderiv_cubicMv : pderiv 0 cubicMv = C 3 * (X 0 ^ 2 - 1) := by
  have h3 : (C 3 : MvPolynomial (Fin 1) ℂ) = 3 := map_ofNat C 3
  rw [cubicMv, map_sub, pderiv_pow, pderiv_C_mul, pderiv_X_self, h3]
  norm_num
  ring

lemma hessianDet_cubicMv : hessianDet cubicMv = 6 * X 0 := by
  have h3 : (C 3 : MvPolynomial (Fin 1) ℂ) = 3 := map_ofNat C 3
  rw [hessianDet, Matrix.det_fin_one]
  simp only [Matrix.of_apply]
  rw [pderiv_cubicMv, pderiv_C_mul, map_sub, pderiv_pow, pderiv_X_self, pderiv_one, h3]
  norm_num
  ring

lemma pderiv_saddle_zero : pderiv 0 saddle = X 1 := by
  rw [saddle, pderiv_mul, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    one_mul, mul_zero, add_zero]

lemma pderiv_saddle_one : pderiv 1 saddle = X 0 := by
  rw [saddle, pderiv_mul, pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    zero_mul, zero_add, mul_one]

lemma one_ne_neg_one_fun : (fun _ : Fin 1 => (1 : ℂ)) ≠ fun _ => -1 := fun h => by
  have := congr_fun h 0
  norm_num at this

/-- The Jacobian ring of `X³ − 3X` is not the zero ring (its Tjurina algebra is). -/
theorem jacobianRing_cubicMv_one_ne_zero : (1 : JacobianRing cubicMv) ≠ 0 := by
  rw [← map_one (Ideal.Quotient.mk (jacobianIdeal cubicMv)), Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have hle : jacobianIdeal cubicMv ≤ RingHom.ker (aeval fun _ : Fin 1 => (1 : ℂ)) :=
    Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [pderiv_cubicMv])
  simpa using hle h

/-- In the Jacobian ring of `X³ − 3X`, `X² = 1`. -/
theorem jacobianRing_cubicMv_X_sq :
    Ideal.Quotient.mk (jacobianIdeal cubicMv) (X 0 ^ 2) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (jacobianIdeal cubicMv)), Ideal.Quotient.eq]
  have : X 0 ^ 2 - 1 = C 3⁻¹ * pderiv 0 cubicMv := by
    rw [pderiv_cubicMv, ← mul_assoc, ← C_mul, inv_mul_cancel₀ three_ne_zero, C_1, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

/-- The critical points of `X³ − 3X` are `±1`. -/
theorem criticalPoints_cubicMv : criticalPoints cubicMv = {fun _ => 1, fun _ => -1} := by
  ext p
  simp only [criticalPoints, Set.mem_ofPred_eq, Fin.forall_fin_one, pderiv_cubicMv,
    Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff]
  simp [sub_eq_zero]

/-- The Hessian determinant of the saddle `X₀X₁` is `−1`. -/
theorem hessianDet_saddle : hessianDet saddle = -1 := by
  rw [hessianDet, Matrix.det_fin_two]
  simp only [Matrix.of_apply, pderiv_saddle_zero, pderiv_saddle_one, pderiv_X_self,
    pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  ring

/-- The Morse trace of `X` in the Jacobian ring of `X³ − 3X` is `1/6 + 1/6 = 1/3`. -/
theorem morseTrace_cubicMv_X : morseTrace cubicMv (Ideal.Quotient.mk _ (X 0)) = 1 / 3 := by
  show (∑ᶠ p ∈ criticalPoints cubicMv, (eval p (hessianDet cubicMv))⁻¹ •
    (aeval p).toLinearMap) (X 0) = 1 / 3
  rw [criticalPoints_cubicMv, finsum_mem_pair one_ne_neg_one_fun, hessianDet_cubicMv]
  norm_num

/-- `X³ − 3X` is Morse. -/
theorem isMorse_cubicMv : IsMorse cubicMv := by
  unfold IsMorse
  rw [criticalPoints_cubicMv, hessianDet_cubicMv]
  rintro p (rfl | rfl) <;> norm_num

/-- The `A₂` singularity `X³` is not Morse: `0` is a degenerate critical point. -/
theorem not_isMorse_X_pow_three : ¬ IsMorse (X 0 ^ 3 : MvPolynomial (Fin 1) ℂ) := fun h =>
  h 0 (by
      simp only [criticalPoints, Set.mem_ofPred_eq]
      intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp)
    (by
      rw [hessianDet, Matrix.det_fin_one]
      simp)

/-- Degenerate: `W = X` has no critical point, so its Jacobian ideal is the unit ideal and the
Jacobian ring is `0`. -/
theorem jacobianIdeal_X_eq_top : jacobianIdeal (X 0 : MvPolynomial (Fin 1) ℚ) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, pderiv_X_self 0⟩

end Multivariable

section OneVariable

open Polynomial

/-- The cubic superpotential `X³ − 3X`. -/
def cubic : ℂ[X] := X ^ 3 - 3 * X

lemma derivative_cubic : derivative cubic = C 3 * (X ^ 2 - 1) := by
  have h3 : (C 3 : ℂ[X]) = 3 := map_ofNat C 3
  rw [cubic, derivative_sub, derivative_X_pow, derivative_mul, derivative_ofNat, derivative_X,
    Nat.cast_ofNat, h3, show (3 - 1 : ℕ) = 2 from rfl]
  ring

lemma monic_X_sq_sub_one : (X ^ 2 - 1 : ℂ[X]).Monic := by
  have := monic_X_pow_sub_C (1 : ℂ) (n := 2) two_ne_zero
  rwa [C_1] at this

lemma natDegree_X_sq_sub_one : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
  rw [← C_1, natDegree_X_pow_sub_C]

lemma derivative_cubic_ne_zero : derivative cubic ≠ 0 := by
  rw [derivative_cubic]
  exact mul_ne_zero (C_ne_zero.mpr three_ne_zero) monic_X_sq_sub_one.ne_zero

lemma leadingCoeff_derivative_cubic : (derivative cubic).leadingCoeff = 3 := by
  have h : (C (3 : ℂ)).leadingCoeff * (X ^ 2 - 1 : ℂ[X]).leadingCoeff = 3 := by
    rw [leadingCoeff_C, monic_X_sq_sub_one.leadingCoeff, mul_one]
  rw [derivative_cubic, leadingCoeff_mul' (by rw [h]; norm_num), h]

lemma derivative_cubic_mul_C : derivative cubic * C 3⁻¹ = X ^ 2 - 1 := by
  rw [derivative_cubic, mul_right_comm, ← C_mul, mul_inv_cancel₀ three_ne_zero, C_1, one_mul]

lemma natDegree_derivative_cubic : (derivative cubic).natDegree = 2 := by
  rw [derivative_cubic, natDegree_C_mul three_ne_zero, natDegree_X_sq_sub_one]

lemma degree_X_lt : (X : ℂ[X]).degree < (X ^ 2 - 1 : ℂ[X]).degree :=
  degree_lt_degree (by rw [natDegree_X, natDegree_X_sq_sub_one]; norm_num)

lemma X_pow_three_modByMonic : (X ^ 3 : ℂ[X]) %ₘ (X ^ 2 - 1) = X :=
  (div_modByMonic_unique X X monic_X_sq_sub_one ⟨by ring, degree_X_lt⟩).2

lemma roots_derivative_cubic : (derivative cubic).roots.toFinset = {1, -1} := by
  ext x
  rw [Multiset.mem_toFinset, mem_roots derivative_cubic_ne_zero, IsRoot.def, derivative_cubic]
  simp [sub_eq_zero]

lemma basis_cubic_one :
    Lagrange.basis (derivative cubic).roots.toFinset id 1 = C 2⁻¹ * (X + 1) := by
  rw [roots_derivative_cubic, Lagrange.basis_pair_left (v := id) (show (1 : ℂ) ≠ -1 by norm_num),
    Lagrange.basisDivisor]
  norm_num

lemma basis_cubic_neg_one :
    Lagrange.basis (derivative cubic).roots.toFinset id (-1) = C (-2⁻¹) * (X - 1) := by
  rw [roots_derivative_cubic, Lagrange.basis_pair_right (v := id) (show (1 : ℂ) ≠ -1 by norm_num),
    Lagrange.basisDivisor]
  norm_num

lemma C_three_inv_mul : C (3⁻¹ : ℂ) * C 3 = 1 := by
  rw [← C_mul, inv_mul_cancel₀ three_ne_zero, C_1]

/-- The residue trace of `X` for `W = X³ − 3X` is `1/3` (`= 1/W''(1) − 1/W''(−1)`). -/
theorem residueTrace_cubic_X : residueTrace cubic (Ideal.Quotient.mk _ X) = 1 / 3 := by
  show residueAtInfinity (derivative cubic) X = 1 / 3
  rw [residueAtInfinity, LinearMap.smul_apply, LinearMap.comp_apply, modByMonicHom_apply,
    leadingCoeff_derivative_cubic, derivative_cubic_mul_C, natDegree_derivative_cubic,
    (modByMonic_eq_self_iff monic_X_sq_sub_one).mpr degree_X_lt, lcoeff_apply, smul_eq_mul]
  norm_num

/-- The residue trace of `X³` for `W = X³ − 3X` is `1/3`: it is computed modulo `W'`. -/
theorem residueTrace_cubic_X_pow_three :
    residueTrace cubic (Ideal.Quotient.mk _ (X ^ 3)) = 1 / 3 := by
  show residueAtInfinity (derivative cubic) (X ^ 3) = 1 / 3
  rw [residueAtInfinity, LinearMap.smul_apply, LinearMap.comp_apply, modByMonicHom_apply,
    leadingCoeff_derivative_cubic, derivative_cubic_mul_C, natDegree_derivative_cubic,
    X_pow_three_modByMonic, lcoeff_apply, smul_eq_mul]
  norm_num

/-- Degenerate: the residue at infinity of `φ / c` for a constant `c` is `0` (for `W` linear,
`W' = c` and the residue trace is `0`; for `c = 0` the residue is `0` by convention). -/
theorem residueAtInfinity_C (c : ℂ) : residueAtInfinity (C c) = 0 := by
  ext φ
  by_cases hc : c = 0
  · simp only [residueAtInfinity, hc, map_zero, leadingCoeff_zero, inv_zero, zero_smul]
  · have h1 : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
    simp only [residueAtInfinity, leadingCoeff_C, LinearMap.smul_apply, LinearMap.comp_apply,
      modByMonicHom_apply, h1, modByMonic_one, map_zero, smul_zero, LinearMap.zero_apply]

/-- The Lagrange idempotent `ε₁ = (X + 1)/2` of `X³ − 3X` is idempotent in `ℂ[X]/(W')`. -/
theorem lagrangeIdempotent_cubic_isIdempotentElem :
    IsIdempotentElem (lagrangeIdempotent cubic 1) := by
  unfold IsIdempotentElem lagrangeIdempotent
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, basis_cubic_one, derivative_cubic]
  have ht : C (2⁻¹ : ℂ) * 2 = 1 := by
    rw [show (2 : ℂ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
  exact ⟨C 3⁻¹ * C 2⁻¹ ^ 2, by
    linear_combination (C 2⁻¹ * (X + 1)) * ht - (C 2⁻¹ ^ 2 * (X ^ 2 - 1)) * C_three_inv_mul⟩

/-- The Lagrange idempotents `ε₁`, `ε₋₁` of `X³ − 3X` are orthogonal. -/
theorem lagrangeIdempotent_cubic_mul :
    lagrangeIdempotent cubic 1 * lagrangeIdempotent cubic (-1) = 0 := by
  unfold lagrangeIdempotent
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, basis_cubic_one,
    basis_cubic_neg_one, derivative_cubic]
  exact ⟨C 3⁻¹ * (C 2⁻¹ * C (-2⁻¹)), by
    linear_combination -(C 2⁻¹ * C (-2⁻¹) * (X ^ 2 - 1)) * C_three_inv_mul⟩

/-- The residue trace of `ε₁` for `W = X³ − 3X` is the dilaton `1/W''(1) = 1/6`. -/
theorem residueTrace_lagrangeIdempotent_cubic :
    residueTrace cubic (lagrangeIdempotent cubic 1) = 1 / 6 := by
  unfold lagrangeIdempotent
  rw [basis_cubic_one]
  show residueAtInfinity (derivative cubic) (C 2⁻¹ * (X + 1)) = 1 / 6
  have hdeg : (C (2⁻¹ : ℂ) * (X + 1)).degree < (X ^ 2 - 1 : ℂ[X]).degree :=
    degree_lt_degree (by
      rw [natDegree_X_sq_sub_one]
      exact lt_of_le_of_lt (show (C (2⁻¹ : ℂ) * (X + 1)).natDegree ≤ 1 by compute_degree)
        (by norm_num))
  rw [residueAtInfinity, LinearMap.smul_apply, LinearMap.comp_apply, modByMonicHom_apply,
    leadingCoeff_derivative_cubic, derivative_cubic_mul_C, natDegree_derivative_cubic,
    (modByMonic_eq_self_iff monic_X_sq_sub_one).mpr hdeg, lcoeff_apply, smul_eq_mul]
  norm_num [coeff_C_mul, coeff_X_one, coeff_one]

/-- Degenerate: for a constant `W`, `W' = 0` has no roots and the Lagrange idempotent is the
empty product `1`. -/
theorem lagrangeIdempotent_C (c β : ℂ) : lagrangeIdempotent (C c) β = 1 := by
  have h : (derivative (C c)).roots.toFinset = ∅ := by
    rw [derivative_C, roots_zero, Multiset.toFinset_zero]
  rw [lagrangeIdempotent, h, Lagrange.basis_empty, map_one]

/-- At `a = 0` the `A_n` unfolding has `W' = Xⁿ`: the normalisation `x^{n+1}/(n+1)`. -/
theorem derivative_anUnfolding_zero (n : ℕ) :
    derivative (anUnfolding n (0 : Fin (n + 1) → ℂ)) = X ^ n := by
  have h : ((n : ℂ) + 1)⁻¹ * ((n + 1 : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_add_one, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n)]
  simp only [anUnfolding, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
    derivative_C_mul_X_pow, h, C_1, one_mul, Nat.add_sub_cancel]

/-- The constant term of the `A_n` unfolding is `a₀`: `W_a(0) = a₀`. -/
theorem eval_zero_anUnfolding (n : ℕ) (a : Fin (n + 1) → ℂ) : eval 0 (anUnfolding n a) = a 0 := by
  simp [anUnfolding, eval_finsetSum, Fin.sum_univ_succ]

end OneVariable

section Fermat

open MvPolynomial

lemma pderiv_mem_jacobianIdeal {σ R : Type*} [CommRing R] (W : MvPolynomial σ R) (i : σ) :
    pderiv i W ∈ jacobianIdeal W := by
  unfold jacobianIdeal
  exact Ideal.subset_span ⟨i, rfl⟩

lemma jacobianIdeal_le {σ R : Type*} [CommRing R] (W : MvPolynomial σ R)
    (I : Ideal (MvPolynomial σ R)) (h : ∀ i, pderiv i W ∈ I) : jacobianIdeal W ≤ I := by
  unfold jacobianIdeal
  exact Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact h i)

/-- The exponent vector with entries `f i < d`. -/
def boxMonomial {n d : ℕ} (f : Fin n → Fin d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

lemma boxMonomial_injective {n d : ℕ} : Function.Injective (boxMonomial (n := n) (d := d)) := by
  intro f g h
  funext i
  have := DFunLike.congr_fun h i
  exact Fin.ext (by simpa [boxMonomial] using this)

/-- The coefficients of a polynomial at the monomials of the box `[0, d)ⁿ`. -/
def boxCoeff (n d : ℕ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ((Fin n → Fin d) → ℂ) :=
  LinearMap.pi fun f => lcoeff ℂ (boxMonomial f)

lemma boxCoeff_surjective (n d : ℕ) : Function.Surjective (boxCoeff n d) := by
  intro c
  refine ⟨∑ f, monomial (boxMonomial f) (c f), ?_⟩
  funext g
  simp only [boxCoeff, LinearMap.pi_apply, lcoeff_apply, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single g]
  · simp
  · intro f _ hfg
    rw [if_neg fun h => hfg (boxMonomial_injective h)]
  · simp

/-- The Fermat potential `X₁^{d+1} + ⋯ + Xₙ^{d+1}`. -/
def fermat (n d : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, X i ^ (d + 1)

lemma pderiv_fermat (n d : ℕ) (i : Fin n) :
    pderiv i (fermat n d) = C ((d : ℂ) + 1) * monomial (Finsupp.single i d) 1 := by
  rw [fermat, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, ← X_pow_eq_monomial]
    simp
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · simp

lemma jacobianIdeal_fermat (n d : ℕ) :
    jacobianIdeal (fermat n d) =
      Ideal.span ((fun s => monomial s (1 : ℂ)) '' Set.range fun i : Fin n => Finsupp.single i d) := by
  have hd : ((d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
  rw [jacobianIdeal]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change pderiv i (fermat n d) ∈ _
    rw [pderiv_fermat]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have : monomial (Finsupp.single i d) (1 : ℂ) = C ((d : ℂ) + 1)⁻¹ * pderiv i (fermat n d) := by
      rw [pderiv_fermat, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]
    change monomial (Finsupp.single i d) (1 : ℂ) ∈ _
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma ker_boxCoeff (n d : ℕ) :
    LinearMap.ker (boxCoeff n d) = (jacobianIdeal (fermat n d)).restrictScalars ℂ := by
  ext p
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, jacobianIdeal_fermat,
    mem_ideal_span_monomial_image]
  constructor
  · intro h m hm
    by_contra hcon
    have hlt : ∀ i, m i < d := fun i => by
      by_contra hi
      exact hcon ⟨_, ⟨i, rfl⟩, by
        rw [Finsupp.single_le_iff]
        exact not_lt.mp hi⟩
    have hm' : m = boxMonomial fun i => ⟨m i, hlt i⟩ := by
      ext i
      simp [boxMonomial]
    have := congr_fun h fun i => ⟨m i, hlt i⟩
    simp only [boxCoeff, LinearMap.pi_apply, lcoeff_apply, Pi.zero_apply, ← hm'] at this
    exact (mem_support_iff.mp hm) this
  · intro h
    funext f
    simp only [boxCoeff, LinearMap.pi_apply, lcoeff_apply, Pi.zero_apply]
    by_contra hne
    obtain ⟨_, ⟨i, rfl⟩, hle⟩ := h _ (mem_support_iff.mpr hne)
    have := hle i
    simp [boxMonomial] at this
    exact absurd (f i).isLt (not_lt.mpr this)

/-- The coefficients in the box identify the Jacobian ring of the Fermat potential with
`ℂ^(dⁿ)`. -/
def jacobianRingFermatEquiv (n d : ℕ) :
    JacobianRing (fermat n d) ≃ₗ[ℂ] ((Fin n → Fin d) → ℂ) :=
  (Submodule.Quotient.restrictScalarsEquiv ℂ (jacobianIdeal (fermat n d))).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_boxCoeff n d).symm ≪≫ₗ
    (boxCoeff n d).quotKerEquivOfSurjective (boxCoeff_surjective n d)

/-- The Milnor number of the Fermat potential `X₁^{d+1} + ⋯ + Xₙ^{d+1}` is `dⁿ`. -/
theorem finrank_jacobianRing_fermat (n d : ℕ) :
    Module.finrank ℂ (JacobianRing (∑ i, X i ^ (d + 1) : MvPolynomial (Fin n) ℂ)) = d ^ n := by
  change Module.finrank ℂ (JacobianRing (fermat n d)) = d ^ n
  rw [(jacobianRingFermatEquiv n d).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp

/-- The Fermat potential has isolated critical points: its Jacobian ring is finite-dimensional. -/
theorem finite_jacobianRing_fermat (n d : ℕ) :
    Module.Finite ℂ (JacobianRing (∑ i, X i ^ (d + 1) : MvPolynomial (Fin n) ℂ)) :=
  Module.Finite.equiv (jacobianRingFermatEquiv n d).symm

/-- The Fermat cubic `X₀³ + X₁³` (the singularity `D₄`) has Milnor number `4`. -/
theorem finrank_jacobianRing_fermatCubic :
    Module.finrank ℂ (JacobianRing (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℂ)) = 4 := by
  have h := finrank_jacobianRing_fermat 2 2
  rwa [Fin.sum_univ_two] at h

/-- The singularity `A_d`, that is `X^{d+1}` in one variable, has Milnor number `d`. -/
theorem finrank_jacobianRing_X_pow (d : ℕ) :
    Module.finrank ℂ (JacobianRing (X 0 ^ (d + 1) : MvPolynomial (Fin 1) ℂ)) = d := by
  have h := finrank_jacobianRing_fermat 1 d
  rwa [Fin.sum_univ_one, pow_one] at h

/-- In the Jacobian ring of `X³` the class of `X` is nilpotent but not zero: the ring is
`ℂ[X]/(X²)`, not the reduced ring of functions on the critical point. -/
theorem jacobianRing_X_pow_three_X :
    algebraMap (MvPolynomial (Fin 1) ℂ) (JacobianRing (X 0 ^ 3 : MvPolynomial (Fin 1) ℂ)) (X 0) ≠ 0 ∧
      algebraMap (MvPolynomial (Fin 1) ℂ) (JacobianRing (X 0 ^ 3 : MvPolynomial (Fin 1) ℂ)) (X 0) ^ 2
        = 0 := by
  have hp : pderiv 0 (X 0 ^ 3 : MvPolynomial (Fin 1) ℂ) = C 3 * X 0 ^ 2 := by
    rw [pderiv_pow, pderiv_X_self, mul_one, map_ofNat C 3]
    norm_num
  constructor
  · rw [Ideal.Quotient.algebraMap_eq, Ne, Ideal.Quotient.eq_zero_iff_mem]
    intro h
    have hle : jacobianIdeal (X 0 ^ 3 : MvPolynomial (Fin 1) ℂ) ≤
        Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 1) ℂ)} :=
      jacobianIdeal_le _ _ fun i => by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [hp]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle h)
    rw [X_pow_eq_monomial] at hc
    have h1 := congr_arg (coeff (Finsupp.single 0 1)) hc
    have hnle : ¬ (Finsupp.single (0 : Fin 1) 2 ≤ Finsupp.single 0 1) := fun hle' => by
      have := hle' 0
      simp at this
    rw [coeff_monomial_mul', if_neg hnle, coeff_X, if_pos rfl] at h1
    exact one_ne_zero h1
  · rw [Ideal.Quotient.algebraMap_eq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have : (X 0 ^ 2 : MvPolynomial (Fin 1) ℂ) = C 3⁻¹ * pderiv 0 (X 0 ^ 3) := by
      rw [hp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ three_ne_zero, C_1, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (pderiv_mem_jacobianIdeal _ 0)

end Fermat

section Characterisation

open MvPolynomial

/-- A ring homomorphism out of the polynomial ring factors through the Jacobian ring exactly
when it kills every first partial derivative of `W`. -/
theorem exists_jacobianRing_hom_iff {σ R S : Type*} [CommRing R] [CommRing S]
    (W : MvPolynomial σ R) (f : MvPolynomial σ R →+* S) :
    (∃ g : JacobianRing W →+* S, g.comp (algebraMap (MvPolynomial σ R) (JacobianRing W)) = f) ↔
      ∀ i, f (pderiv i W) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ i
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (pderiv_mem_jacobianIdeal W i), map_zero]
  · intro h
    exact ⟨Ideal.Quotient.lift (jacobianIdeal W) f fun a ha =>
        RingHom.mem_ker.mp
          (jacobianIdeal_le W (RingHom.ker f) (fun i => RingHom.mem_ker.mpr (h i)) ha),
      RingHom.ext fun a => by
      rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk]⟩

/-- A ring homomorphism out of the Jacobian ring is determined by its values on polynomials. -/
theorem jacobianRing_hom_ext {σ R S : Type*} [CommRing R] [CommRing S]
    (W : MvPolynomial σ R) (g₁ g₂ : JacobianRing W →+* S)
    (h : g₁.comp (algebraMap (MvPolynomial σ R) (JacobianRing W)) =
      g₂.comp (algebraMap (MvPolynomial σ R) (JacobianRing W))) :
    g₁ = g₂ :=
  Ideal.Quotient.ringHom_ext h

/-- The points of the Jacobian ring are the critical points: evaluation at `p` descends to the
Jacobian ring exactly when every first partial derivative of `W` vanishes at `p`. -/
theorem exists_jacobianRing_algHom_iff {σ K : Type*} [Field K] (W : MvPolynomial σ K)
    (p : σ → K) :
    (∃ φ : JacobianRing W →ₐ[K] K,
        ∀ i, φ (algebraMap (MvPolynomial σ K) (JacobianRing W) (X i)) = p i) ↔
      ∀ i, eval p (pderiv i W) = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩ i
    have h : (φ.comp (Ideal.Quotient.mkₐ K (jacobianIdeal W))) = aeval p :=
      algHom_ext fun j => by
        rw [aeval_X, ← hφ j]
        rfl
    have h2 := DFunLike.congr_fun h (pderiv i W)
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (pderiv_mem_jacobianIdeal W i), map_zero] at h2
    rw [← aeval_eq_eval, ← h2]
  · intro h
    refine ⟨Ideal.Quotient.liftₐ (jacobianIdeal W) (aeval p) fun a ha =>
      RingHom.mem_ker.mp
        (jacobianIdeal_le W (RingHom.ker (aeval p)) (fun i => RingHom.mem_ker.mpr (h i)) ha),
      fun i => ?_⟩
    rw [Ideal.Quotient.algebraMap_eq]
    change aeval p (X i) = p i
    rw [aeval_X]

end Characterisation

section Examples

open MvPolynomial

/-- `X³ − 3X` has the two critical points `±1`: the class `x` of `X` in its Jacobian ring
satisfies `x² = 1` but is neither `1` nor `−1` (the ring is `ℂ × ℂ`, not a domain). -/
theorem jacobianRing_cubicMv_X :
    algebraMap (MvPolynomial (Fin 1) ℂ) (JacobianRing cubicMv) (X 0) ^ 2 = 1 ∧
      algebraMap (MvPolynomial (Fin 1) ℂ) (JacobianRing cubicMv) (X 0) ≠ 1 ∧
      algebraMap (MvPolynomial (Fin 1) ℂ) (JacobianRing cubicMv) (X 0) ≠ -1 := by
  have key : ∀ (c : ℂ), c ^ 2 = 1 → ∃ φ : JacobianRing cubicMv →ₐ[ℂ] ℂ,
      φ (algebraMap (MvPolynomial (Fin 1) ℂ) (JacobianRing cubicMv) (X 0)) = c := fun c hc => by
    obtain ⟨φ, hφ⟩ := (exists_jacobianRing_algHom_iff cubicMv fun _ => c).mpr (fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [pderiv_cubicMv, hc])
    exact ⟨φ, hφ 0⟩
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [Ideal.Quotient.algebraMap_eq, ← map_pow]
    exact jacobianRing_cubicMv_X_sq
  · obtain ⟨φ, hφ⟩ := key (-1) (by norm_num)
    rw [h, map_one] at hφ
    norm_num at hφ
  · obtain ⟨φ, hφ⟩ := key 1 (by norm_num)
    rw [h, map_neg, map_one] at hφ
    norm_num at hφ

/-- The saddle `X₀X₁` has one nondegenerate critical point: its Jacobian ring is `ℂ`. -/
theorem finrank_jacobianRing_saddle : Module.finrank ℂ (JacobianRing saddle) = 1 := by
  have h : jacobianIdeal saddle = jacobianIdeal (fermat 2 1) := by
    rw [jacobianIdeal_fermat, jacobianIdeal]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change pderiv 0 saddle ∈ _
        rw [pderiv_saddle_zero]
        exact Ideal.subset_span ⟨_, ⟨1, rfl⟩, rfl⟩
      · change pderiv 1 saddle ∈ _
        rw [pderiv_saddle_one]
        exact Ideal.subset_span ⟨_, ⟨0, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · change X 0 ∈ _
        rw [← pderiv_saddle_one]
        exact Ideal.subset_span ⟨1, rfl⟩
      · change X 1 ∈ _
        rw [← pderiv_saddle_zero]
        exact Ideal.subset_span ⟨0, rfl⟩
  rw [(Ideal.quotientEquivAlgOfEq ℂ h).toLinearEquiv.finrank_eq,
    (jacobianRingFermatEquiv 2 1).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp

/-- Degenerate: `W = X` has no critical point, and its Jacobian ring is the zero ring. -/
theorem subsingleton_jacobianRing_X :
    Subsingleton (JacobianRing (X 0 : MvPolynomial (Fin 1) ℚ)) :=
  Ideal.Quotient.subsingleton_iff.mpr jacobianIdeal_X_eq_top

/-- Outside the source's regime: `X₀²` in two variables has the non-isolated critical locus
`{x₀ = 0}`, and its Jacobian ring `ℂ[X₁]` is not finite-dimensional. -/
theorem not_finite_jacobianRing_X_sq :
    ¬ Module.Finite ℂ (JacobianRing (X 0 ^ 2 : MvPolynomial (Fin 2) ℂ)) := by
  intro hfin
  have hker : ∀ a ∈ jacobianIdeal (X 0 ^ 2 : MvPolynomial (Fin 2) ℂ),
      aeval ![(0 : Polynomial ℂ), Polynomial.X] a = 0 := fun a ha => by
    refine jacobianIdeal_le _ (RingHom.ker (aeval ![(0 : Polynomial ℂ), Polynomial.X]))
      (fun i => ?_) ha
    fin_cases i
    · simp
    · simp [pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  have hsurj : Function.Surjective
      (Ideal.Quotient.liftₐ (jacobianIdeal (X 0 ^ 2 : MvPolynomial (Fin 2) ℂ)) _ hker) :=
    fun q => ⟨Ideal.Quotient.mk _ (Polynomial.aeval (X 1) q), by
      change aeval ![(0 : Polynomial ℂ), Polynomial.X] (Polynomial.aeval (X 1) q) = q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n a => simp [Polynomial.C_mul_X_pow_eq_monomial]⟩
  exact Polynomial.not_finite
    (Module.Finite.of_surjective (Ideal.Quotient.liftₐ _ _ hker).toLinearMap hsurj)

/-- The critical locus of `X₀²` in two variables is a line, so it is not finite. -/
theorem criticalPoints_X_sq_infinite :
    (criticalPoints (X 0 ^ 2 : MvPolynomial (Fin 2) ℂ)).Infinite := by
  have hinj : Function.Injective fun n : ℕ => (![0, (n : ℂ)] : Fin 2 → ℂ) := fun m n h => by
    have := congr_fun h 1
    simpa using this
  refine Set.infinite_of_injective_forall_mem hinj fun n i => ?_
  fin_cases i
  · simp
  · simp [pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

end Examples

end LandauGinzburgSanity

end

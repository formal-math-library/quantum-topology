import Canon.Lemmas.Cluster.ToricFrameCriterion
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The form of a toric frame

Everything here is a helper for proofs; no notion of the library is defined in this file.

Two values of a toric frame commute up to a power of the unit `v` of the ground ring. When `v`
is not a root of unity, the exponents are the values of a unique integer matrix on the two
vectors, and that matrix is the Gram matrix of the form of the lattice transported by a lattice
isomorphism of the frame. The standard frame of a skew-symmetric matrix is a toric frame whose
matrix is the given one.

## Main results

* `Cluster.IsToricFrame.commutation_unique`: the matrix of the commutation rule of a toric
  frame is unique.
* `Cluster.IsToricFrame.mul_of_commutation`: the multiplication rule from the commutation rule.
* `Cluster.IsToricFrame.form_eq_of_mul`, `Cluster.IsToricFrame.exists_form_eq`: the matrix of
  the commutation rule is the transported form of the lattice.
* `Cluster.TorusModel.isToricFrame_monomial`, `Cluster.TorusModel.monomial_commutation`: the
  standard frame of a matrix.
* `LaurentPolynomial.val_zpow_of_val_eq_T`, `LaurentPolynomial.zpow_eq_one_of_val_eq_T`: the
  powers of the variable of the Laurent polynomials over the integers, which is not a root of
  unity.
-/

/-- The powers of a unit of the ring of Laurent polynomials over the integers whose value is
the variable are the powers of the variable. -/
theorem LaurentPolynomial.val_zpow_of_val_eq_T {u : (LaurentPolynomial ℤ)ˣ}
    (hu : (u : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) (m : ℤ) :
    ((u ^ m : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T m := by
  induction m using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ m ih => rw [zpow_add_one, Units.val_mul, ih, hu, LaurentPolynomial.T_add]
  | pred m ih =>
    have hinv : ((u⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T (-1) := by
      have h1 : (u : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
        rw [hu, ← LaurentPolynomial.T_add]
        exact LaurentPolynomial.T_zero
      exact (Units.inv_eq_of_mul_eq_one_right h1)
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add]
    rfl

/-- A unit of the ring of Laurent polynomials over the integers whose value is the variable is
not a root of unity. -/
theorem LaurentPolynomial.zpow_eq_one_of_val_eq_T {u : (LaurentPolynomial ℤ)ˣ}
    (hu : (u : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) {n : ℤ} (h : u ^ n = 1) : n = 0 := by
  have h1 := congrArg (fun w : (LaurentPolynomial ℤ)ˣ => (w : LaurentPolynomial ℤ)) h
  simp only [LaurentPolynomial.val_zpow_of_val_eq_T hu, Units.val_one,
    ← LaurentPolynomial.T_zero] at h1
  exact LaurentPolynomial.T_injective h1

namespace Cluster

open Skein Matrix

/-- The bilinear form of a skew-symmetric integer matrix is skew-symmetric. -/
theorem dotProduct_mulVec_skew {ι : Type*} [Fintype ι] {Λ' : Matrix ι ι ℤ}
    (h : ∀ i j, Λ' i j = -Λ' j i) (c d : ι → ℤ) : c ⬝ᵥ Λ' *ᵥ d = -(d ⬝ᵥ Λ' *ᵥ c) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

variable {R : Type*} [CommRing R] [IsDomain R] {v : Rˣ} {L : Type*} [AddCommGroup L]
  [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*}
  {M : (ι → ℤ) → QuantumTorus.FractionField R v ω}

/-- Two powers of a unit that is not a root of unity, acting in the same way on a value of a
toric frame, have the same exponent. -/
theorem IsToricFrame.zpow_eq_of_smul_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    (hM : IsToricFrame v ω M) {a b : ℤ} {c : ι → ℤ} (h : v ^ a • M c = v ^ b • M c) : a = b := by
  rw [Units.smul_def, Units.smul_def] at h
  have h1 := Units.ext (hM.linearIndependent.smul_left_injective c h)
  have h2 : v ^ (a - b) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
  have := hv _ h2
  omega

/-- The sum of the values of a toric frame at two different vectors is not a value of the
frame. -/
theorem IsToricFrame.add_ne (hM : IsToricFrame v ω M) {p m : ι → ℤ} (hne : p ≠ m)
    (a : ι → ℤ) : M p + M m ≠ M a := by
  classical
  intro h
  have h1 : Finsupp.linearCombination R M (Finsupp.single p 1 + Finsupp.single m 1) =
      Finsupp.linearCombination R M (Finsupp.single a 1) := by
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul, h]
  have h2 := hM.linearIndependent h1
  have h3 := DFunLike.congr_fun h2 p
  have h4 := DFunLike.congr_fun h2 m
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg hne,
    if_neg (Ne.symm hne), add_zero, zero_add] at h3 h4
  have hp : a = p := by
    by_contra hap
    rw [if_neg hap] at h3
    exact one_ne_zero h3
  have hm : a = m := by
    by_contra ham
    rw [if_neg ham] at h4
    exact one_ne_zero h4
  exact hne (hp.symm.trans hm)

variable [Fintype ι]

/-- A map whose values multiply by the rule of the quantum torus of a skew-symmetric matrix
obeys the commutation rule of that matrix. -/
theorem commutation_of_mul {Λ' : Matrix ι ι ℤ} (hΛ : ∀ i j, Λ' i j = -Λ' j i)
    (hmul : ∀ c d, M c * M d = v ^ (c ⬝ᵥ Λ' *ᵥ d) • M (c + d)) (c d : ι → ℤ) :
    M c * M d = v ^ (2 * (c ⬝ᵥ Λ' *ᵥ d)) • (M d * M c) := by
  rw [hmul c d, hmul d c, smul_smul, ← zpow_add, dotProduct_mulVec_skew hΛ d c, add_comm d c]
  congr 2
  ring

/-- A toric frame of a lattice with a skew-symmetric form that obeys the commutation rule of a
matrix has that matrix as the Gram matrix of the form transported by any lattice isomorphism
through which it multiplies, when the unit of the ground ring is not a root of unity. -/
theorem IsToricFrame.form_eq_of_mul (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    (hω : ∀ a b, ω a b = -ω b a) (hM : IsToricFrame v ω M) {Λ' : Matrix ι ι ℤ}
    (h : ∀ c d, M c * M d = v ^ (2 * (c ⬝ᵥ Λ' *ᵥ d)) • (M d * M c)) {η : (ι → ℤ) ≃+ L}
    (hη : ∀ c d, M c * M d = (v ^ ω (η c) (η d)) • M (c + d)) (c d : ι → ℤ) :
    ω (η c) (η d) = c ⬝ᵥ Λ' *ᵥ d := by
  have h1 := h c d
  rw [hη c d, hη d c, smul_smul, ← zpow_add, add_comm d c] at h1
  have h2 := hM.zpow_eq_of_smul_eq hv h1
  have := hω (η d) (η c)
  omega

/-- A toric frame of a lattice with a skew-symmetric form that obeys the commutation rule of a
matrix has that matrix as the Gram matrix of the form transported by a lattice isomorphism of
the frame, when the unit of the ground ring is not a root of unity. -/
theorem IsToricFrame.exists_form_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    (hω : ∀ a b, ω a b = -ω b a) (hM : IsToricFrame v ω M) {Λ' : Matrix ι ι ℤ}
    (h : ∀ c d, M c * M d = v ^ (2 * (c ⬝ᵥ Λ' *ᵥ d)) • (M d * M c)) :
    ∃ η : (ι → ℤ) ≃+ L, (∀ c d, M c * M d = (v ^ ω (η c) (η d)) • M (c + d)) ∧
      ∀ c d, ω (η c) (η d) = c ⬝ᵥ Λ' *ᵥ d := by
  obtain ⟨η, hη⟩ := hM.exists_mul
  exact ⟨η, hη, hM.form_eq_of_mul hv hω h hη⟩

/-- A toric frame of a lattice with a skew-symmetric form that obeys the commutation rule of a
matrix multiplies by the rule of the quantum torus of that matrix, when the unit of the ground
ring is not a root of unity. -/
theorem IsToricFrame.mul_of_commutation (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    (hω : ∀ a b, ω a b = -ω b a) (hM : IsToricFrame v ω M) {Λ' : Matrix ι ι ℤ}
    (h : ∀ c d, M c * M d = v ^ (2 * (c ⬝ᵥ Λ' *ᵥ d)) • (M d * M c)) (c d : ι → ℤ) :
    M c * M d = v ^ (c ⬝ᵥ Λ' *ᵥ d) • M (c + d) := by
  obtain ⟨η, hη, hform⟩ := hM.exists_form_eq hv hω h
  rw [hη c d, hform]

/-- The matrix of the commutation rule of a toric frame is unique, when the unit of the ground
ring is not a root of unity. -/
theorem IsToricFrame.commutation_unique [DecidableEq ι] (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    (hM : IsToricFrame v ω M) {Λ₁ Λ₂ : Matrix ι ι ℤ}
    (h₁ : ∀ c d, M c * M d = v ^ (2 * (c ⬝ᵥ Λ₁ *ᵥ d)) • (M d * M c))
    (h₂ : ∀ c d, M c * M d = v ^ (2 * (c ⬝ᵥ Λ₂ *ᵥ d)) • (M d * M c)) : Λ₁ = Λ₂ := by
  obtain ⟨η, hη⟩ := hM.exists_mul
  ext i j
  have h3 := (h₁ (Pi.single i 1) (Pi.single j 1)).symm.trans
    (h₂ (Pi.single i 1) (Pi.single j 1))
  rw [hη, smul_smul, smul_smul, ← zpow_add, ← zpow_add] at h3
  have h4 := hM.zpow_eq_of_smul_eq hv h3
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at h4
  omega

namespace TorusModel

variable (v) (Λ : Matrix ι ι ℤ)

/-- The standard frame of an integer matrix is a toric frame of the lattice of integer vectors
with the form of the matrix. -/
theorem isToricFrame_monomial : IsToricFrame v (form Λ) (monomial v Λ) :=
  ⟨AlgEquiv.refl, AddEquiv.refl _, fun _ => rfl⟩

/-- The standard frame of a skew-symmetric integer matrix obeys the commutation rule of the
matrix. -/
theorem monomial_commutation (hΛ : ∀ i j, Λ i j = -Λ j i) (c d : ι → ℤ) :
    monomial v Λ c * monomial v Λ d =
      v ^ (2 * (c ⬝ᵥ Λ *ᵥ d)) • (monomial v Λ d * monomial v Λ c) :=
  commutation_of_mul hΛ (monomial_mul v Λ) c d

/-- The form of a skew-symmetric integer matrix is skew-symmetric. -/
theorem form_skew (hΛ : ∀ i j, Λ i j = -Λ j i) (c d : ι → ℤ) : form Λ c d = -form Λ d c :=
  dotProduct_mulVec_skew hΛ c d

end TorusModel

end Cluster

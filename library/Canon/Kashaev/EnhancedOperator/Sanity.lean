/-
Tests for Kashaev's enhanced Yang–Baxter operator.
-/
import Canon.Kashaev.EnhancedOperator
import Canon.Kashaev.Invariant.Sanity
import Canon.Lemmas.Kashaev.EnhancedTwo
import Canon.Lemmas.YangBaxter.MatrixOperator
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.Sanity
import Canon.Topology.Knot.ColoredJones.Kashaev
import Canon.YangBaxter.Enhanced.Sanity

/-!
# Tests for `YangBaxter.EnhancedYangBaxterOperator.IsKashaev`

* the quadruple `(R_K, μ_K, -s, 1)` is an enhanced Yang–Baxter operator: Kashaev's operator
  exists on every complex vector space with a basis `e₀, …, e_{N-1}`, `N ≥ 1`, from the
  identities of Murakami and Murakami, and on `ℂ²` with its standard basis by evaluation of
  integer matrices; it is unique;
* the operator on basis vectors: `R` on `e_a ⊗ e_b`, `μ` on `e_j`, and all values for `N = 2`;
* the axioms of an enhanced Yang–Baxter operator, for Kashaev's operator, are the identities of
  the source between the entries of `R_K` and `μ_K`: the two partial traces, the commutation
  with `μ_K ⊗ μ_K` and the braid relation on three tensor factors;
* the scalars: the two matrices allow the pairs `(-s, 1)` and `(s, -1)` only, the second pair
  gives an enhanced Yang–Baxter operator that is not Kashaev's operator;
* the operator of the Jones polynomial on `ℂ²` is not Kashaev's operator in the standard basis,
  and Kashaev's operator in a basis is not Kashaev's operator in a rescaled basis;
* the braid operators of Kashaev's operator have the matrices from which `Kashaev.invariant` is
  computed; Kashaev's invariant is the invariant `T_{S_K,1}` of the source, with one strand
  left open, whatever the space and the basis; with all strands closed the invariant of the
  operator vanishes for `N ≥ 2`;
* the matrix `ColoredJones.kashaevEnhancementMatrix` is the matrix `μ_K` of the notion.
-/

namespace YangBaxter

namespace EnhancedYangBaxterOperator

open Complex Kashaev TensorProduct

open scoped Kronecker

/-! ### Existence and uniqueness -/

/-- The matrix `μ_K` is invertible for every `N ≥ 1`: its inverse is `s⁻²` times its
transpose. -/
theorem mu_mul_transpose (N : ℕ) [NeZero N] : mu N * ((s N ^ 2)⁻¹ • (mu N).transpose) = 1 := by
  have hs : s N ≠ 0 := exp_ne_zero _
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, mu_apply, smul_eq_mul,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · rw [if_pos (sub_add_cancel i 1).symm]
    by_cases h : i = j
    · subst h
      rw [if_pos (sub_add_cancel i 1).symm, if_pos rfl]
      field_simp
    · rw [if_neg h, if_neg, mul_zero, mul_zero]
      intro h'
      exact h ((sub_add_cancel i 1).symm.trans h'.symm)
  · intro k _ hk
    rw [if_neg, zero_mul]
    intro h'
    exact hk (by rw [h']; simp)
  · intro h
    exact absurd (Finset.mem_univ _) h

section Basis

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (e : Module.Basis (Fin N) ℂ V)

/-- The enhanced Yang–Baxter operator on a space with basis `e₀, …, e_{N-1}`, for `N ≥ 1`, with
the matrices `R_K` and `μ_K` and with scalars `a`, `b` such that `a b = -s` and
`a⁻¹ b = (-s)⁻¹`, built from the matrix identities of Murakami and Murakami: `R_K` is
invertible and satisfies the Yang–Baxter equation (Proposition 4.4), it commutes with
`μ_K ⊗ μ_K`, and the partial traces of `R_K^{±1} (1 ⊗ μ_K)` are `(-s)^{±1}` (Lemma 4.7). -/
noncomputable def operatorOfScalars [NeZero N] (a b : ℂˣ) (hab : (a : ℂ) * (b : ℂ) = -s N)
    (hab' : (a : ℂ)⁻¹ * (b : ℂ) = (-s N)⁻¹) : EnhancedYangBaxterOperator V :=
  ofMatrix e (rMatrix N) (rMatrix N)⁻¹ (mu N) ((s N ^ 2)⁻¹ • (mu N).transpose) a b
    (Matrix.mul_nonsing_inv _ (isUnit_det_rMatrix (NeZero.ne N)))
    (Matrix.nonsing_inv_mul _ (isUnit_det_rMatrix (NeZero.ne N)))
    (mu_mul_transpose N) (mul_eq_one_comm.mp (mu_mul_transpose N))
    (matL_braid_of_wordMatrix (M' := (rMatrix N)⁻¹) (by
      simpa only [wordMatrix_cons, wordMatrix_nil, mul_one, ← mul_assoc] using
        rMatrix_yangBaxter (NeZero.ne N)))
    (kronecker_mu_mul_rMatrix N).symm
    (fun i k => by rw [sum_rMatrix_mul_mu, hab])
    (fun i k => by rw [sum_rMatrix_inv_mul_mu (NeZero.ne N), hab'])

/-- Kashaev's enhanced Yang–Baxter operator `(R_K, μ_K, -s, 1)` on a space with basis
`e₀, …, e_{N-1}`, for `N ≥ 1`. -/
noncomputable def kashaevOperator [NeZero N] : EnhancedYangBaxterOperator V :=
  operatorOfScalars e (Units.mk0 (-s N) (neg_ne_zero.mpr (exp_ne_zero _))) 1 (by simp)
    (by simp)

/-- The operator built from the matrix identities is Kashaev's operator. -/
theorem isKashaev_kashaevOperator [NeZero N] : (kashaevOperator e).IsKashaev e := by
  unfold kashaevOperator operatorOfScalars
  exact ⟨toMatrix_ofMatrix_R .., toMatrix_ofMatrix_μ .., rfl, rfl⟩

/-- **The quadruple `(R_K, μ_K, -s, 1)` is an enhanced Yang–Baxter operator**, for every
`N ≥ 1` (the source takes `N ≥ 2`): on a complex vector space with a basis `e₀, …, e_{N-1}`
there is an enhanced Yang–Baxter operator that is Kashaev's operator in this basis. -/
theorem exists_isKashaev (hN : N ≠ 0) : ∃ S : EnhancedYangBaxterOperator V, S.IsKashaev e :=
  haveI : NeZero N := ⟨hN⟩
  ⟨kashaevOperator e, isKashaev_kashaevOperator e⟩

/-- The case of `ℂ²` with its standard basis, checked by evaluation of the integer matrices: the
quadruple `(R_K, μ_K, -i, 1)` is an enhanced Yang–Baxter operator on `ℂ²`. -/
theorem exists_isKashaev_two :
    ∃ S : EnhancedYangBaxterOperator (Fin 2 → ℂ), S.IsKashaev (Pi.basisFun ℂ (Fin 2)) := by
  refine ⟨EnhancedTwo.operator (Pi.basisFun ℂ (Fin 2))
    (Units.mk0 (-I) (neg_ne_zero.mpr I_ne_zero)) 1 (by simp) (by simp),
    EnhancedTwo.toMatrix_operator_R .., EnhancedTwo.toMatrix_operator_μ .., ?_, rfl⟩
  rw [KinkTwo.s_eq]
  rfl

variable {e}

/-- **Kashaev's operator is unique**: two enhanced Yang–Baxter operators that are Kashaev's
operator in the same basis are equal. -/
theorem IsKashaev.eq {S S' : EnhancedYangBaxterOperator V} (h : S.IsKashaev e)
    (h' : S'.IsKashaev e) : S = S' := by
  refine EnhancedYangBaxterOperator.ext' ?_ ?_ ?_ ?_
  · apply LinearEquiv.toLinearMap_injective
    exact (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)).injective
      (h.1.trans h'.1.symm)
  · apply LinearEquiv.toLinearMap_injective
    exact (LinearMap.toMatrix e e).injective (h.2.1.trans h'.2.1.symm)
  · exact Units.ext (h.2.2.1.trans h'.2.2.1.symm)
  · exact Units.ext (h.2.2.2.trans h'.2.2.2.symm)

variable (e) in
/-- Kashaev's operator in a given basis exists and is unique, for every `N ≥ 1`. -/
theorem existsUnique_isKashaev (hN : N ≠ 0) :
    ∃! S : EnhancedYangBaxterOperator V, S.IsKashaev e := by
  obtain ⟨S, hS⟩ := exists_isKashaev e hN
  exact ⟨S, hS, fun S' hS' => hS'.eq hS⟩

/-! ### The operator on basis vectors -/

/-- The `R` of Kashaev's operator on the basis tensors: `e_a ⊗ e_b` goes to the sum of
`(R_K)^{cd}_{ab} e_c ⊗ e_d`. -/
theorem IsKashaev.R_tmul {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e) (a b : Fin N) :
    S.R (e a ⊗ₜ[ℂ] e b) = ∑ c, ∑ d, rMatrix N (c, d) (a, b) • (e c ⊗ₜ[ℂ] e d) := by
  have hR : S.R.toLinearMap = BMW.op₂ e (rMatrix N) := by
    rw [← h.1]
    exact (op₂_toMatrix e _).symm
  have h1 := BMW.op₂_tmul e (rMatrix N) a b
  rw [← hR] at h1
  exact h1

/-- The `μ` of Kashaev's operator on the basis vectors: `e_j` goes to `-s e_{j+1}`, the index
read modulo `N`. -/
theorem IsKashaev.μ_apply [NeZero N] {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e)
    (j : Fin N) : S.μ (e j) = (-s N) • e (j + 1) := by
  have hμ : S.μ.toLinearMap = Matrix.toLin e e (mu N) := by
    rw [← h.2.1, Matrix.toLin_toMatrix]
  have h1 : S.μ (e j) = Matrix.toLin e e (mu N) (e j) := by
    rw [← hμ]
    rfl
  rw [h1, Matrix.toLin_self, Finset.sum_eq_single (j + 1)]
  · rw [mu_apply, if_pos rfl]
  · intro i _ hi
    rw [mu_apply, if_neg hi, zero_smul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end Basis

/-- Kashaev's operator for `N = 2` on the basis tensors: `R` sends `e₀ ⊗ e₀`, `e₀ ⊗ e₁`,
`e₁ ⊗ e₀`, `e₁ ⊗ e₁` to `-e₀ ⊗ e₀`, `e₀ ⊗ e₀ - e₀ ⊗ e₁ - e₁ ⊗ e₁`,
`-e₀ ⊗ e₀ - e₁ ⊗ e₀ + e₁ ⊗ e₁` and `-e₁ ⊗ e₁`. -/
theorem IsKashaev.R_tmul_two {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {e : Module.Basis (Fin 2) ℂ V} {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e) :
    S.R (e 0 ⊗ₜ[ℂ] e 0) = -(e 0 ⊗ₜ[ℂ] e 0) ∧
      S.R (e 0 ⊗ₜ[ℂ] e 1) = e 0 ⊗ₜ[ℂ] e 0 - e 0 ⊗ₜ[ℂ] e 1 - e 1 ⊗ₜ[ℂ] e 1 ∧
      S.R (e 1 ⊗ₜ[ℂ] e 0) = -(e 0 ⊗ₜ[ℂ] e 0) - e 1 ⊗ₜ[ℂ] e 0 + e 1 ⊗ₜ[ℂ] e 1 ∧
      S.R (e 1 ⊗ₜ[ℂ] e 1) = -(e 1 ⊗ₜ[ℂ] e 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h.R_tmul] <;>
    simp [Fin.sum_univ_two, EnhancedTwo.rMatrix_eq_map, rTwo] <;> module

/-- Kashaev's operator for `N = 2`: `μ` exchanges `e₀` and `e₁` up to the factor `-i`, and the
scalars are `a = -i`, `b = 1`. -/
theorem IsKashaev.μ_two {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {e : Module.Basis (Fin 2) ℂ V} {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e) :
    S.μ (e 0) = (-I) • e 1 ∧ S.μ (e 1) = (-I) • e 0 ∧ (S.a : ℂ) = -I ∧ (S.b : ℂ) = 1 := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · rw [h.μ_apply, KinkTwo.s_eq]
    rfl
  · rw [h.μ_apply, KinkTwo.s_eq]
    rfl
  · rw [h.2.2.1, KinkTwo.s_eq]

section Axioms

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {e : Module.Basis (Fin N) ℂ V}

/-! ### The axioms in the entries of the matrices -/

/-- For Kashaev's operator the first partial trace axiom is the identity
`∑_j (R_K (1 ⊗ μ_K))^{ij}_{kj} = -s δ_{ik}` of the source (Lemma 4.7). -/
theorem IsKashaev.sum_rMatrix_mul_mu {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e)
    (i k : Fin N) :
    ∑ j, ∑ j', rMatrix N (i, j) (k, j') * mu N j' j = if i = k then -s N else 0 := by
  have h1 := S.sum_toMatrix_R_mul_toMatrix_μ e i k
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2, mul_one] at h1
  exact h1

/-- For Kashaev's operator the second partial trace axiom is the identity
`∑_j (R_K⁻¹ (1 ⊗ μ_K))^{ij}_{kj} = (-s)⁻¹ δ_{ik}` of the source (Lemma 4.7). -/
theorem IsKashaev.sum_rMatrix_inv_mul_mu {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e)
    (i k : Fin N) :
    ∑ j, ∑ j', (rMatrix N)⁻¹ (i, j) (k, j') * mu N j' j = if i = k then (-s N)⁻¹ else 0 := by
  have h1 := S.sum_toMatrix_R_symm_mul_toMatrix_μ e i k
  rw [S.toMatrix_R_symm e, h.1, h.2.1, h.2.2.1, h.2.2.2, mul_one] at h1
  exact h1

/-- For Kashaev's operator the commutation axiom is the identity
`R_K (μ_K ⊗ μ_K) = (μ_K ⊗ μ_K) R_K` of the source (Lemma 4.7). -/
theorem IsKashaev.rMatrix_mul_kronecker {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e) :
    rMatrix N * (mu N ⊗ₖ mu N) = (mu N ⊗ₖ mu N) * rMatrix N := by
  have h1 := S.toMatrix_R_mul_kronecker e
  rw [h.1, h.2.1] at h1
  exact h1

/-- For Kashaev's operator the Yang–Baxter equation is the braid relation
`(R_K ⊗ 1)(1 ⊗ R_K)(R_K ⊗ 1) = (1 ⊗ R_K)(R_K ⊗ 1)(1 ⊗ R_K)` between the matrices of `R_K` on
the first two and on the last two of three tensor factors (Proposition 4.4). -/
theorem IsKashaev.letterMatrix_braid {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e) :
    letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (0, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (1, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (0, true) =
      letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (1, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (0, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (1, true) := by
  have hb : Braid.BraidGroup.mk 3
        (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true)]) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk [((1 : Fin (3 - 1)), true), (0, true), (1, true)]) := by
    have e1 : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true)] :
        FreeGroup (Fin (3 - 1))) = FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 := rfl
    have e2 : (FreeGroup.mk [((1 : Fin (3 - 1)), true), (0, true), (1, true)] :
        FreeGroup (Fin (3 - 1))) = FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 := rfl
    rw [e1, e2, map_mul, map_mul, map_mul, map_mul, Braid.BraidGroup.mk_of,
      Braid.BraidGroup.mk_of]
    exact Braid.BraidGroup.σ_braid rfl
  have h1 := S.wordMatrix_toMatrix_R_congr e hb
  rw [h.1] at h1
  simpa only [wordMatrix_cons, wordMatrix_nil, mul_one, mul_assoc] using h1

/-! ### The scalars -/

/-- **The matrices `R_K` and `μ_K` determine the scalars up to a common sign**, for `N ≥ 1`:
an enhanced Yang–Baxter operator with the `R` and the `μ` of Kashaev's operator has the scalars
`(-s, 1)` or `(s, -1)`. -/
theorem IsKashaev.scalars_of_eq [NeZero N] {S S' : EnhancedYangBaxterOperator V}
    (h : S.IsKashaev e) (hR : S'.R = S.R) (hμ : S'.μ = S.μ) :
    ((S'.a : ℂ) = -s N ∧ (S'.b : ℂ) = 1) ∨ ((S'.a : ℂ) = s N ∧ (S'.b : ℂ) = -1) := by
  have : Nontrivial V := nontrivial_of_ne (e 0) 0 (e.ne_zero 0)
  rcases EnhancedSanity.scalars_eq_or_eq_neg S S' hR hμ with h1 | h1
  · left
    rw [h1.1, h1.2]
    exact ⟨h.2.2.1, h.2.2.2⟩
  · right
    rw [h1.1, h1.2, h.2.2.1, h.2.2.2, neg_neg]
    exact ⟨rfl, rfl⟩

variable (e) in
/-- **The other sign is not Kashaev's operator**: for `N ≥ 1` the quadruple `(R_K, μ_K, s, -1)`
is an enhanced Yang–Baxter operator with the `R` and the `μ` of Kashaev's operator, and it is
not Kashaev's operator. -/
theorem exists_neg_scalars (hN : N ≠ 0) :
    ∃ S S' : EnhancedYangBaxterOperator V, S.IsKashaev e ∧ S'.R = S.R ∧ S'.μ = S.μ ∧
      (S'.a : ℂ) = s N ∧ (S'.b : ℂ) = -1 ∧ ¬ S'.IsKashaev e := by
  have : NeZero N := ⟨hN⟩
  have hs : s N ≠ 0 := exp_ne_zero _
  have hb : ((-1 : ℂˣ) : ℂ) = -1 := by simp
  refine ⟨kashaevOperator e, operatorOfScalars e (Units.mk0 (s N) hs) (-1) (by simp)
    (by simp), isKashaev_kashaevOperator e, rfl, rfl, rfl, hb, fun h => ?_⟩
  have hb' : ((-1 : ℂˣ) : ℂ) = 1 := h.2.2.2
  rw [hb] at hb'
  norm_num at hb'

end Axioms

/-! ### Operators that are not Kashaev's operator -/

/-- **The operator of the Jones polynomial is not Kashaev's operator for `N = 2`** in the
standard basis of `ℂ²`, for any value of the variable: its `μ` is diagonal, while `μ_K`
exchanges the two basis vectors. -/
theorem not_isKashaev_jonesOperator (t : ℂˣ) :
    ¬ (jonesOperator t).IsKashaev (Pi.basisFun ℂ (Fin 2)) := by
  intro h
  have h1 := h.μ_two.1
  rw [Pi.basisFun_apply, Pi.basisFun_apply, (EnhancedSanity.jonesOperator_μ_basis t).1] at h1
  have h2 := congrFun h1 1
  simp at h2

/-- **The notion depends on the basis**: Kashaev's operator in a basis `e₀`, `e₁` is not
Kashaev's operator in the basis `2 e₀`, `e₁`. -/
theorem IsKashaev.not_isKashaev_unitsSMul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e : Module.Basis (Fin 2) ℂ V} {S : EnhancedYangBaxterOperator V}
    (h : S.IsKashaev e) :
    ¬ S.IsKashaev (e.unitsSMul ![Units.mk0 (2 : ℂ) two_ne_zero, 1]) := by
  intro h'
  have h1 := h'.μ_two.1
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply] at h1
  have h2 : S.μ ((2 : ℂ) • e 0) = (-I) • e 1 := by simpa [Units.smul_def] using h1
  rw [map_smul, h.μ_two.1, smul_smul] at h2
  have h3 : ((2 : ℂ) * -I - -I) • e 1 = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : (-I : ℂ) = 0 := by linear_combination h4
    exact I_ne_zero (neg_eq_zero.mp h5)
  · exact e.ne_zero 1 h4

/-! ### The braid operators and the invariants -/

/-- **The braid operators of Kashaev's operator are the operators from which Kashaev's
invariant is computed**: the operator of the braid of a word has the matrix of the word for
`R_K` and its inverse, in the basis of pure tensors of basis vectors. -/
theorem IsKashaev.braidRep_mk {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e : Module.Basis (Fin N) ℂ V} {S : EnhancedYangBaxterOperator V}
    (h : S.IsKashaev e) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    ((S.braidRep m (Braid.BraidGroup.mk m (FreeGroup.mk w)) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^m V)) : Module.End ℂ (⨂[ℂ]^m V)) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => e)
        (Basis.piTensorProduct fun _ : Fin m => e)
        (wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w) := by
  have h1 := S.braidRep_mk_toMatrix e m w
  rw [h.1] at h1
  exact h1

/-- **Kashaev's invariant is the invariant `T_{S_K,1}` of Kashaev's operator**, for every
`N ≥ 1`, every space and basis, and every braid word `ξ` on `m ≥ 1` strands with exponent sum
`w(ξ)`: the `N × N` matrix obtained from the matrices of `R`, `R⁻¹` and `μ` by closing all
strands of the word but the first through `μ`, multiplied by `a^{-w(ξ)} b^{-m}`, is Kashaev's
invariant of the closure of the braid times the identity. -/
theorem IsKashaev.oneTangle_smul {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e : Module.Basis (Fin N) ℂ V} (hN : N ≠ 0)
    {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    ((S.a : ℂ) ^ (-wordExponent w) * (S.b : ℂ) ^ (-(m : ℤ))) •
        oneTangle (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.symm.toLinearMap)
          (LinearMap.toMatrix e e S.μ.toLinearMap) m w =
      Kashaev.invariant N m w • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hs0 : -s N ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _)
  rw [S.toMatrix_R_symm e, h.1, h.2.1, h.2.2.1, h.2.2.2, one_zpow, mul_one,
    oneTangle_eq_invariant_smul hN hm w, smul_smul, ← mul_assoc, ← zpow_add₀ hs0,
    neg_add_cancel, zpow_zero, one_mul]

/-- **With all strands closed the invariant of Kashaev's operator vanishes**, for every
`N ≥ 2` and every braid on at least one strand: this is why the source leaves one strand
open. -/
theorem IsKashaev.invariant_eq_zero {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e : Module.Basis (Fin N) ℂ V} (hN : 2 ≤ N)
    {S : EnhancedYangBaxterOperator V} (h : S.IsKashaev e) {m : ℕ} (hm : 0 < m)
    (β : Braid.BraidGroup m) : S.invariant β = 0 := by
  obtain ⟨g, rfl⟩ := Braid.BraidGroup.mk_surjective m β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = g := ⟨g.toWord, FreeGroup.mk_toWord⟩
  rw [S.invariant_mk_toMatrix e, h.1, h.2.1, trace_wordMatrix_mul_mu hN hm w, mul_zero]

/-! ### The earlier form of the notion -/

/-- The number `s` of the earlier form is `exp (πi / N)`. -/
theorem halfRoot_eq (N : ℕ) : (ColoredJones.halfRoot N : ℂ) = s N := by
  change Complex.exp (1 * Real.pi * I / N) = Complex.exp (Real.pi * I / N)
  rw [one_mul]

/-- The matrix of the enhancement of the earlier form is `μ_K`. -/
theorem kashaevEnhancementMatrix_eq (N : ℕ) : ColoredJones.kashaevEnhancementMatrix N = mu N := by
  ext i j
  simp [ColoredJones.kashaevEnhancementMatrix, mu, halfRoot_eq]

end EnhancedYangBaxterOperator

end YangBaxter

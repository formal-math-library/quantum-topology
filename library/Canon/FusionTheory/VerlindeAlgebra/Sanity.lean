/-
Tests for the Verlinde algebra of a fusion theory with antiparticles.
-/
import Canon.FusionTheory.VerlindeAlgebra
import Canon.FusionRules.SmallRank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `FusionRuleData.verlindeAlgebra`

The Verlinde algebra is read through its basis `e_a` and the coordinates in this basis:

* `e_a e_b = ∑_c N^c_{ab} e_c`, `e_1 = 1` and `(e_a)† = e_ā`, with `†` conjugate-linear;
* the vacuum occurs in `e_a e_b` exactly when `b = ā`, and then once;
* the matrix `N̂(a)` of left multiplication by `e_a` has `(c, b)` entry `N^c_{ab}`, the matrices
  give a faithful representation, and `†` becomes the conjugate transpose, so `x† x = 0` only for
  `x = 0`;
* `e_a ↦ d_a` extends to a homomorphism of algebras to `ℂ`, and `d_1 = 1`;
* the Fibonacci theory, with `e_τ² = 1 + e_τ`, where `d_τ` is forced to be the golden ratio;
* the theory of a finite group `G`, with `e_g e_h = e_{gh}`, which is not commutative for the
  symmetric group on three letters;
* the rules of the monoid `{1, p}` with `p² = p` belong to no fusion theory with antiparticles.

The fusion theories themselves (`FusionRuleData`) are tested by these examples and by
consequences of the laws: the vacuum is its own antiparticle, `N^c_{ab̄} = N^a_{cb}`, and
`d_1 = 1`. Of the based `*`-algebras (`BasedStarAlgebra`) the complex numbers and the Verlinde
algebras are examples; it is proved that `dual` is an involution fixing the label of the unit, and
that matrix units, the monoid `{1, p}` with `p² = p`, and a rule `e² = 1 + 3/2 e` give none.
-/

noncomputable section

open Matrix

open scoped ComplexOrder

universe u

namespace FusionRuleData.VerlindeSanity

/-! ### `*`-algebras with a basis -/

/-- The involution of a `*`-algebra with a basis is conjugate-linear. -/
theorem star_smul_carrier {M : Type u} (A : BasedStarAlgebra M) (z : ℂ) (x : A.carrier) :
    star (z • x) = starRingEnd ℂ z • star x :=
  star_smul z x

/-- The involution of a `*`-algebra with a basis reverses products. -/
theorem star_mul_carrier {M : Type u} (A : BasedStarAlgebra M) (x y : A.carrier) :
    star (x * y) = star y * star x :=
  star_mul x y

/-- The dimension of a `*`-algebra with a basis is the number of its basis vectors. -/
theorem finrank_carrier {M : Type u} [Fintype M] (A : BasedStarAlgebra M) :
    Module.finrank ℂ A.carrier = Fintype.card M :=
  Module.finrank_eq_card_basis A.basis

/-- A `*`-algebra with two basis vectors is not isomorphic to `ℂ` as a vector space. -/
theorem isEmpty_linearEquiv_complex (A : BasedStarAlgebra (Fin 2)) :
    IsEmpty (A.carrier ≃ₗ[ℂ] ℂ) := by
  refine ⟨fun e => ?_⟩
  have h := e.finrank_eq
  rw [finrank_carrier, Module.finrank_self, Fintype.card_fin] at h
  exact absurd h (by decide)

/-- The complex numbers, with complex conjugation and the basis `{1}`. -/
def complexNumbers : BasedStarAlgebra Unit where
  carrier := ℂ
  basis := Module.Basis.singleton Unit ℂ
  one := ()
  dual := id
  basis_one := Module.Basis.singleton_apply Unit ℂ ()
  star_basis a := by
    rw [Module.Basis.singleton_apply, star_one]
  exists_natCast_repr_mul a b c := ⟨1, by
    rw [Module.Basis.singleton_apply, Module.Basis.singleton_repr, mul_one, Nat.cast_one]⟩
  repr_mul_one a b := by
    rw [Module.Basis.singleton_apply, Module.Basis.singleton_repr, mul_one, id_eq,
      Subsingleton.elim b a, Finsupp.single_eq_same]

/-- The basis vector of the complex numbers is `1`. -/
theorem complexNumbers_basis : complexNumbers.basis () = 1 :=
  Module.Basis.singleton_apply Unit ℂ ()

/-- The involution of the complex numbers is complex conjugation: `i† = -i`. -/
theorem complexNumbers_star_I :
    star (show complexNumbers.carrier from Complex.I) =
      (show complexNumbers.carrier from -Complex.I) :=
  Complex.conj_I

/-- The map `dual` of a based `*`-algebra fixes the label of the unit. -/
theorem dual_one_carrier {M : Type u} (A : BasedStarAlgebra M) : A.dual A.one = A.one :=
  A.basis.injective (by rw [← A.star_basis, A.basis_one, star_one])

/-- The map `dual` of a based `*`-algebra is an involution. -/
theorem dual_dual_carrier {M : Type u} (A : BasedStarAlgebra M) (a : M) :
    A.dual (A.dual a) = a :=
  A.basis.injective (by rw [← A.star_basis, ← A.star_basis, star_star])

/-- The rules of matrix units, `E_{ij} E_{jk} = E_{ik}` and `E_{ij} E_{kl} = 0` for `j ≠ k`, are
those of no based `*`-algebra for more than one row: the unit is not a matrix unit. -/
theorem not_exists_matrixUnits {n : Type u} [Nontrivial n] :
    ¬ ∃ A : BasedStarAlgebra (n × n),
      (∀ i j k, A.basis (i, j) * A.basis (j, k) = A.basis (i, k)) ∧
        ∀ i j k l, j ≠ k → A.basis (i, j) * A.basis (k, l) = 0 := by
  rintro ⟨A, -, h0⟩
  obtain ⟨j, hj⟩ := exists_ne A.one.1
  have h := h0 j j A.one.1 A.one.2 hj
  rw [Prod.mk.eta, A.basis_one, mul_one] at h
  exact A.basis.ne_zero _ h

/-- The rule `p² = p` of an idempotent `p ≠ 1` is that of no based `*`-algebra: the unit would
have to occur in `p p†`. -/
theorem not_exists_idempotent :
    ¬ ∃ A : BasedStarAlgebra (Fin 2), A.one = 0 ∧ A.basis 1 * A.basis 1 = A.basis 1 := by
  rintro ⟨A, h0, h⟩
  have h1 := A.repr_mul_one 1 1
  rw [h, Module.Basis.repr_self, h0] at h1
  have hd : A.dual 1 = 1 := by
    by_contra hne
    have : A.dual 1 = 0 := by revert hne; generalize A.dual 1 = x; revert x; decide
    have h2 := dual_dual_carrier A 1
    rw [this, ← h0, dual_one_carrier, h0] at h2
    exact absurd h2 (by decide)
  rw [hd, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at h1
  exact zero_ne_one h1

/-- The rule `e² = 1 + 3/2 e` is that of no based `*`-algebra: multiplicities are natural
numbers. -/
theorem not_exists_three_halves :
    ¬ ∃ A : BasedStarAlgebra (Fin 2), A.one = 0 ∧
      A.basis 1 * A.basis 1 = 1 + (3 / 2 : ℂ) • A.basis 1 := by
  rintro ⟨A, h0, h⟩
  obtain ⟨n, hn⟩ := A.exists_natCast_repr_mul 1 1 1
  rw [h, ← A.basis_one, h0, map_add, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_add] at hn
  have h2 : ((3 : ℕ) : ℂ) = ((2 * n : ℕ) : ℂ) := by push_cast; linear_combination 2 * hn
  have h3 : 3 = 2 * n := Nat.cast_injective h2
  omega

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionRuleData M)

/-! ### Coordinates -/

/-- The coordinate of `e_a` at `c` is `1` for `c = a` and `0` otherwise. -/
theorem repr_basis (a c : M) :
    T.verlindeAlgebra.basis.repr (T.verlindeAlgebra.basis a) c = if c = a then 1 else 0 := by
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

/-- The coordinates of a product: the product is the bilinear extension of
`e_a e_b = ∑_c N^c_{ab} e_c`. -/
theorem repr_mul (x y : T.verlindeAlgebra.carrier) (c : M) :
    T.verlindeAlgebra.basis.repr (x * y) c =
      ∑ a, ∑ b, T.verlindeAlgebra.basis.repr x a * T.verlindeAlgebra.basis.repr y b *
        (T.N a b c : ℂ) :=
  rfl

/-- The coordinates of `x†`: the conjugates of those of `x`, at the dual labels. -/
theorem repr_star (x : T.verlindeAlgebra.carrier) (a : M) :
    T.verlindeAlgebra.basis.repr (star x) a =
      starRingEnd ℂ (T.verlindeAlgebra.basis.repr x (T.dual a)) :=
  rfl

/-- The coordinates of the unit. -/
theorem repr_one (c : M) :
    T.verlindeAlgebra.basis.repr (1 : T.verlindeAlgebra.carrier) c =
      if c = T.one then 1 else 0 :=
  VerlindeSpace.one_apply c

/-! ### The product, the unit and the involution on the basis -/

/-- The coefficient of `e_c` in `e_a e_b` is the fusion multiplicity `N^c_{ab}`. -/
theorem repr_basis_mul_basis (a b c : M) :
    T.verlindeAlgebra.basis.repr (T.verlindeAlgebra.basis a * T.verlindeAlgebra.basis b) c =
      T.N a b c := by
  rw [repr_mul, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [repr_basis, repr_basis, if_pos rfl, if_pos rfl, one_mul, one_mul]
  · intro b' _ hb
    rw [repr_basis T b, if_neg hb, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ b) h
  · intro a' _ ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [repr_basis, if_neg ha, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The product on basis vectors: `e_a e_b = ∑_c N^c_{ab} e_c`. -/
theorem basis_mul_basis (a b : M) :
    T.verlindeAlgebra.basis a * T.verlindeAlgebra.basis b =
      ∑ c, (T.N a b c : ℂ) • T.verlindeAlgebra.basis c := by
  refine T.verlindeAlgebra.basis.ext_elem fun c => ?_
  rw [repr_basis_mul_basis, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single c]
  · rw [map_smul, Finsupp.smul_apply, repr_basis, if_pos rfl, smul_eq_mul, mul_one]
  · intro c' _ hc
    rw [map_smul, Finsupp.smul_apply, repr_basis, if_neg (Ne.symm hc), smul_eq_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The unit of the Verlinde algebra is the basis vector `e_1` of the vacuum. -/
theorem basis_one : T.verlindeAlgebra.basis T.one = 1 := by
  refine T.verlindeAlgebra.basis.ext_elem fun c => ?_
  rw [repr_basis, repr_one]

/-- The involution on basis vectors: `(e_a)† = e_ā`. -/
theorem star_basis (a : M) :
    star (T.verlindeAlgebra.basis a) = T.verlindeAlgebra.basis (T.dual a) := by
  refine T.verlindeAlgebra.basis.ext_elem fun c => ?_
  rw [repr_star, repr_basis, repr_basis]
  by_cases h : c = T.dual a
  · rw [if_pos h, if_pos (by rw [h, T.dual_dual]), map_one]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', T.dual_dual])), map_zero]

/-- The involution is conjugate-linear: `(z e_a)† = z̄ e_ā`. -/
theorem star_smul_basis (z : ℂ) (a : M) :
    star (z • T.verlindeAlgebra.basis a) =
      starRingEnd ℂ z • T.verlindeAlgebra.basis (T.dual a) := by
  rw [star_smul, star_basis]
  rfl

/-- The involution is not linear: `(i e_1)† = -i e_1`, which differs from `i (e_1)†`. -/
theorem star_I_smul_one_ne :
    star (Complex.I • (1 : T.verlindeAlgebra.carrier)) ≠
      Complex.I • star (1 : T.verlindeAlgebra.carrier) := by
  intro h
  rw [star_smul, star_one, Complex.star_def, Complex.conj_I] at h
  have h2 := congrArg (fun x => T.verlindeAlgebra.basis.repr x T.one) h
  simp only [map_smul, Finsupp.smul_apply, repr_one, if_pos, smul_eq_mul, mul_one] at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h2
  simp at h3

/-- The vacuum occurs in `e_a e_b` exactly when `b` is the dual of `a`, and then once. -/
theorem repr_basis_mul_basis_one (a b : M) :
    T.verlindeAlgebra.basis.repr (T.verlindeAlgebra.basis a * T.verlindeAlgebra.basis b) T.one =
      if b = T.dual a then 1 else 0 := by
  rw [repr_basis_mul_basis]
  have h := T.N_dual_left (T.dual a) b T.one
  rw [T.dual_dual, T.N_one_right] at h
  rw [h]
  by_cases hb : T.dual a = b
  · rw [if_pos hb, if_pos hb.symm, Nat.cast_one]
  · rw [if_neg hb, if_neg (Ne.symm hb), Nat.cast_zero]

/-- The vacuum is its own antiparticle. -/
theorem dual_one : T.dual T.one = T.one := by
  have h := T.N_dual_left T.one T.one T.one
  rw [T.N_one_right, T.N_one_left, if_pos rfl] at h
  by_contra hne
  rw [if_neg hne] at h
  exact absurd h (by decide)

/-- The duality law on the right: `N^c_{ab̄} = N^a_{cb}`. -/
theorem N_dual_right (a b c : M) : T.N a (T.dual b) c = T.N c b a := by
  rw [T.N_dual a (T.dual b) c, T.dual_dual, T.N_dual c b a, T.N_dual_left]

/-! ### The matrices of left multiplication -/

/-- The matrix `N̂(a)` of left multiplication by `e_a` in the basis `e_b` has `(c, b)` entry
`N^c_{ab}`. -/
theorem leftMulMatrix_basis (a b c : M) :
    Algebra.leftMulMatrix T.verlindeAlgebra.basis (T.verlindeAlgebra.basis a) c b = T.N a b c := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, repr_basis_mul_basis]

/-- The matrices `N̂(a)` give a faithful representation of the Verlinde algebra. -/
theorem leftMulMatrix_injective :
    Function.Injective (Algebra.leftMulMatrix T.verlindeAlgebra.basis) :=
  Algebra.leftMulMatrix_injective T.verlindeAlgebra.basis

/-- The representation by the matrices `N̂(a)` carries the involution to the conjugate
transpose; in particular `N̂(ā) = N̂(a)†`. -/
theorem leftMulMatrix_star (x : T.verlindeAlgebra.carrier) :
    Algebra.leftMulMatrix T.verlindeAlgebra.basis (star x) =
      (Algebra.leftMulMatrix T.verlindeAlgebra.basis x)ᴴ := by
  have hd : Function.Involutive T.dual := T.dual_dual
  have key : ∀ (y : T.verlindeAlgebra.carrier) (b c : M),
      Algebra.leftMulMatrix T.verlindeAlgebra.basis y c b =
        ∑ a, T.verlindeAlgebra.basis.repr y a * (T.N a b c : ℂ) := by
    intro y b c
    rw [Algebra.leftMulMatrix_eq_repr_mul, repr_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [repr_basis, if_pos rfl, mul_one]
    · intro b' _ hb
      rw [repr_basis, if_neg hb, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ b) h
  ext c b
  rw [Matrix.conjTranspose_apply, key, key, star_sum]
  refine Fintype.sum_equiv hd.toPerm _ _ fun a => ?_
  rw [Function.Involutive.coe_toPerm, repr_star, star_mul', T.N_dual_left]
  exact congrArg _ (map_natCast (starRingEnd ℂ) _).symm

/-- `x† x = 0` only for `x = 0`, as in a C*-algebra. -/
theorem star_mul_self_eq_zero_iff (x : T.verlindeAlgebra.carrier) : star x * x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  have h2 := congrArg (Algebra.leftMulMatrix T.verlindeAlgebra.basis) h
  rw [map_mul, leftMulMatrix_star, map_zero, Matrix.conjTranspose_mul_self_eq_zero] at h2
  exact leftMulMatrix_injective T (h2.trans (map_zero _).symm)

/-! ### Quantum dimensions -/

/-- The quantum dimension of the vacuum is `1`. -/
theorem d_one : T.d T.one = 1 := by
  have h := T.d_mul T.one T.one
  rw [Finset.sum_eq_single T.one] at h
  · rw [T.N_one_left, if_pos rfl, Nat.cast_one, one_mul] at h
    exact mul_left_cancel₀ (T.d_pos T.one).ne' (h.trans (mul_one _).symm)
  · intro c _ hc
    rw [T.N_one_left, if_neg (Ne.symm hc), Nat.cast_zero, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The linear map with `e_a ↦ d_a` is a homomorphism of algebras from the Verlinde algebra to
`ℂ`. -/
theorem exists_algHom_basis_eq_d :
    ∃ φ : T.verlindeAlgebra.carrier →ₐ[ℂ] ℂ, ∀ a, φ (T.verlindeAlgebra.basis a) = T.d a := by
  have hφ : ∀ x : T.verlindeAlgebra.carrier,
      T.verlindeAlgebra.basis.constr ℂ (fun a => (T.d a : ℂ)) x =
        ∑ a, T.verlindeAlgebra.basis.repr x a * (T.d a : ℂ) := by
    intro x
    rw [Module.Basis.constr_apply_fintype]
    rfl
  have hbasis : ∀ a, T.verlindeAlgebra.basis.constr ℂ (fun a => (T.d a : ℂ))
      (T.verlindeAlgebra.basis a) = T.d a := fun a =>
    Module.Basis.constr_basis _ _ _ a
  refine ⟨AlgHom.ofLinearMap (T.verlindeAlgebra.basis.constr ℂ (fun a => (T.d a : ℂ))) ?_ ?_,
    hbasis⟩
  · rw [← basis_one, hbasis, d_one, Complex.ofReal_one]
  · intro x y
    have hd : ∀ a b, ∑ c, (T.N a b c : ℂ) * (T.d c : ℂ) = (T.d a : ℂ) * (T.d b : ℂ) := by
      intro a b
      have h := T.d_mul a b
      exact_mod_cast h.symm
    rw [hφ, hφ, hφ, Finset.sum_mul_sum]
    calc ∑ c, T.verlindeAlgebra.basis.repr (x * y) c * (T.d c : ℂ)
        = ∑ c, ∑ a, ∑ b, T.verlindeAlgebra.basis.repr x a * T.verlindeAlgebra.basis.repr y b *
            ((T.N a b c : ℂ) * (T.d c : ℂ)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [repr_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
      _ = ∑ a, ∑ b, T.verlindeAlgebra.basis.repr x a * T.verlindeAlgebra.basis.repr y b *
            ∑ c, (T.N a b c : ℂ) * (T.d c : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a, ∑ b, T.verlindeAlgebra.basis.repr x a * (T.d a : ℂ) *
            (T.verlindeAlgebra.basis.repr y b * (T.d b : ℂ)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hd]
          ring

/-- If `e_a² = 1 + e_a` then the quantum dimension of `a` is the golden ratio. -/
theorem d_eq_goldenRatio (a : M)
    (h : T.verlindeAlgebra.basis a * T.verlindeAlgebra.basis a = 1 + T.verlindeAlgebra.basis a) :
    T.d a = Real.goldenRatio := by
  obtain ⟨φ, hφ⟩ := exists_algHom_basis_eq_d T
  have h2 := congrArg φ h
  rw [map_mul, map_add, map_one, hφ] at h2
  have h3 : T.d a * T.d a = 1 + T.d a := by exact_mod_cast h2
  have h4 := Real.goldenRatio_sq
  have h5 : (T.d a - Real.goldenRatio) * (T.d a + Real.goldenRatio - 1) = 0 := by
    linear_combination h3 - h4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact sub_eq_zero.mp h6
  · linarith [T.d_pos a, Real.one_lt_goldenRatio]

/-! ### The Fibonacci theory -/

/-- The Fibonacci theory: the labels `1` and `τ`, here `0` and `1`, with `τ × τ = 1 + τ`; each
label is its own antiparticle and the quantum dimension of `τ` is the golden ratio. -/
def fib : FusionRuleData (Fin 2) where
  one := 0
  dual := id
  N := FusionRules.fibonacci
  d := ![1, Real.goldenRatio]
  d_pos := by
    intro a
    fin_cases a
    · exact one_pos
    · exact Real.goldenRatio_pos
  N_one_left := by decide
  N_one_right := by decide
  N_assoc := by decide
  dual_dual := fun _ => rfl
  N_dual_left := by decide
  N_dual := by decide
  d_mul := by
    have h : Real.goldenRatio * Real.goldenRatio = 1 + Real.goldenRatio := by
      rw [← sq, Real.goldenRatio_sq, add_comm]
    intro a b
    fin_cases a <;> fin_cases b
    · simp [FusionRules.fibonacci, Fin.sum_univ_two]
    · simp [FusionRules.fibonacci, Fin.sum_univ_two]
    · simp [FusionRules.fibonacci, Fin.sum_univ_two]
    · simpa [FusionRules.fibonacci, Fin.sum_univ_two] using h

/-- In the Verlinde algebra of the Fibonacci theory `e_τ² = 1 + e_τ`. -/
theorem fib_basis_mul_basis :
    fib.verlindeAlgebra.basis 1 * fib.verlindeAlgebra.basis 1 =
      1 + fib.verlindeAlgebra.basis 1 := by
  rw [basis_mul_basis, Fin.sum_univ_two, ← basis_one]
  change ((1 : ℕ) : ℂ) • _ + ((1 : ℕ) : ℂ) • _ = _
  rw [Nat.cast_one, one_smul, one_smul]
  rfl

/-- In the Verlinde algebra of the Fibonacci theory `e_τ² ≠ 1`. -/
theorem fib_basis_mul_basis_ne_one :
    fib.verlindeAlgebra.basis 1 * fib.verlindeAlgebra.basis 1 ≠ 1 := by
  intro h
  have h2 := congrArg (fun x => fib.verlindeAlgebra.basis.repr x 1) h
  simp only [repr_basis_mul_basis, repr_one] at h2
  revert h2
  change ¬ (((1 : ℕ) : ℂ) = if (1 : Fin 2) = 0 then 1 else 0)
  simp

/-- A fusion theory with antiparticles exists whose Verlinde algebra has a basis vector with
`e_τ² = 1 + e_τ`. -/
theorem exists_basis_mul_basis_eq_one_add :
    ∃ T : FusionRuleData (Fin 2), T.verlindeAlgebra.basis 1 * T.verlindeAlgebra.basis 1 =
      1 + T.verlindeAlgebra.basis 1 :=
  ⟨fib, fib_basis_mul_basis⟩

/-! ### The theory of a finite group -/

/-- The fusion theory of a finite group `G`: the labels are the elements of `G`, with
`g × h = gh`; the antiparticle of `g` is `g⁻¹` and every quantum dimension is `1`. -/
def ofGroup (G : Type u) [Group G] [Fintype G] [DecidableEq G] : FusionRuleData G where
  one := 1
  dual := fun g => g⁻¹
  N := fun g h k => if g * h = k then 1 else 0
  d := fun _ => 1
  d_pos := fun _ => one_pos
  N_one_left := fun b c => by rw [one_mul]
  N_one_right := fun b c => by rw [mul_one]
  N_assoc := fun a b c u => by
    rw [Finset.sum_eq_single (a * b), Finset.sum_eq_single (b * c)]
    · rw [if_pos rfl, if_pos rfl, one_mul, one_mul, mul_assoc]
    · intro f _ hf
      rw [if_neg (Ne.symm hf), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro e _ he
      rw [if_neg (Ne.symm he), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  dual_dual := inv_inv
  N_dual_left := fun a b c => if_congr (by rw [inv_mul_eq_iff_eq_mul, eq_comm]) rfl rfl
  N_dual := fun a b c => if_congr (by rw [← mul_inv_rev, inv_inj]) rfl rfl
  d_mul := fun a b => by
    rw [Finset.sum_eq_single (a * b)]
    · rw [if_pos rfl, Nat.cast_one]
    · intro c _ hc
      rw [if_neg (Ne.symm hc), Nat.cast_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- In the Verlinde algebra of a finite group `e_g e_h = e_{gh}`: it is the group algebra. -/
theorem ofGroup_basis_mul_basis (G : Type u) [Group G] [Fintype G] [DecidableEq G] (g h : G) :
    (ofGroup G).verlindeAlgebra.basis g * (ofGroup G).verlindeAlgebra.basis h =
      (ofGroup G).verlindeAlgebra.basis (g * h) := by
  rw [basis_mul_basis, Finset.sum_eq_single (g * h)]
  · change ((if g * h = g * h then 1 else 0 : ℕ) : ℂ) • _ = _
    rw [if_pos rfl, Nat.cast_one, one_smul]
  · intro c _ hc
    change ((if g * h = c then 1 else 0 : ℕ) : ℂ) • _ = _
    rw [if_neg (Ne.symm hc), Nat.cast_zero, zero_smul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- In the Verlinde algebra of a finite group `(e_g)† = e_{g⁻¹}`. -/
theorem ofGroup_star_basis (G : Type u) [Group G] [Fintype G] [DecidableEq G] (g : G) :
    star ((ofGroup G).verlindeAlgebra.basis g) = (ofGroup G).verlindeAlgebra.basis g⁻¹ :=
  star_basis (ofGroup G) g

/-- No braiding is assumed: the Verlinde algebra of the symmetric group on three letters is not
commutative. -/
theorem ofGroup_perm_not_commute :
    (ofGroup (Equiv.Perm (Fin 3))).verlindeAlgebra.basis (Equiv.swap 0 1) *
        (ofGroup (Equiv.Perm (Fin 3))).verlindeAlgebra.basis (Equiv.swap 1 2) ≠
      (ofGroup (Equiv.Perm (Fin 3))).verlindeAlgebra.basis (Equiv.swap 1 2) *
        (ofGroup (Equiv.Perm (Fin 3))).verlindeAlgebra.basis (Equiv.swap 0 1) := by
  rw [ofGroup_basis_mul_basis, ofGroup_basis_mul_basis]
  intro h
  exact absurd ((ofGroup (Equiv.Perm (Fin 3))).verlindeAlgebra.basis.injective h) (by decide)

/-! ### Rules that belong to no fusion theory -/

/-- The rules of the monoid `{1, p}` with `p² = p`, on the labels `0` and `1`. -/
def idempotentRules : Fin 2 → Fin 2 → Fin 2 → ℕ :=
  ![![![1, 0], ![0, 1]],
    ![![0, 1], ![0, 1]]]

/-- The rules of the monoid `{1, p}` with `p² = p` are those of no fusion theory with
antiparticles: the vacuum would have to occur in the product of `p` with its antiparticle. -/
theorem not_exists_N_eq_idempotentRules :
    ¬ ∃ T : FusionRuleData (Fin 2), T.N = idempotentRules := by
  rintro ⟨T, hT⟩
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have h1 : T.one = 0 := by
    have h := T.N_one_left 0 0
    rcases key T.one with h0 | h0
    · exact h0
    · rw [hT, h0] at h
      exact absurd h (by decide)
  have h2 := repr_basis_mul_basis_one T 1 (T.dual 1)
  rw [repr_basis_mul_basis, if_pos rfl, hT, h1] at h2
  have h3 : ∀ i : Fin 2, idempotentRules 1 i 0 = 0 := by decide
  rw [h3, Nat.cast_zero] at h2
  exact zero_ne_one h2

end FusionRuleData.VerlindeSanity

end

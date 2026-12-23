/-
Tests for the parameter polynomials `Q_ij` of a Cartan datum.
-/
import Canon.KLR.GraphCartanDatum
import Canon.KLR.ParameterPolynomials
import Canon.KacMoody.StandardDatum
import Canon.Lemmas.KLR.ParameterPolynomials
import Canon.Lemmas.KLR.TensorProductGrading
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Tests for `KLR.IsParameterPolynomials`

The index set of a Cartan datum may be infinite; for a finite index set, as in the examples
below, the notion is that of the source.

* Examples: the choice of Khovanov and Lauda for every Cartan datum (`KacMoody.standardDatum`)
  and for a graph (`KLRAlgebra.graphDatum`); for `𝔰𝔩₃` the choices `u + v` and, with signs,
  `u - v`, `v - u`; for `𝔰𝔩₄` the constant `1` for the two vertices that are not joined; for
  type `B₂` the pair `u ^ 2 + v`, `u + v ^ 2`; for the affine datum `A₁⁽¹⁾` a choice with a
  mixed term `u v`; over `ℚ` a choice with leading coefficient `2`.
* Families that are not choices: a nonzero diagonal entry; an entry that is not homogeneous; a
  pair `Q_01 = Q_10 = u` that does not swap the variables; a leading coefficient `2` over `ℤ`;
  the pair `v`, `u` and the zero family, without the power `u ^ (-c_ij)`; for `B₂` the pair with
  the exponents the wrong way around; for `𝔰𝔩₄` an entry `u + v` for two vertices that are not
  joined.
* Properties: the degrees of the monomials; `u ^ (-c_ij)` is the highest power of `u` and
  comes without `v`; the coefficient of `v ^ (-c_ji)` in `Q_ij` is the leading coefficient of
  `Q_ji`; `Q_ij` is a constant unit if `c_ij = 0` and `t_ij u + t_ji v` if `c_ij = c_ji = -1`;
  the leading coefficient is the value `Q_ij(1, 0)`; the values satisfy
  `Q_ji(a, b) = Q_ij(b, a)`; the degree is also `-2 d_j c_ji`; the family is homogeneous in the
  sense of the gradings of the Khovanov–Lauda–Rouquier algebras.
-/

namespace KLR.ParameterPolynomialsSanity

open MvPolynomial QuantumGroup

/-! ### Examples -/

section Examples

variable {I : Type*} (C : CartanDatum I) (k : Type*) [CommRing k]

/-- In a Cartan datum, `c_ij = 0` if and only if `c_ji = 0`. -/
theorem cartan_eq_zero_iff {C : CartanDatum I} (i j : I) :
    C.cartan i j = 0 ↔ C.cartan j i = 0 := by
  have h := C.symm i j
  have hi : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have hj : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hj
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi

/-- The choice of Khovanov and Lauda, `Q_ij = u ^ (-c_ij) + v ^ (-c_ji)` if `c_ij ≠ 0` and
`Q_ij = 1` if `c_ij = 0`, is a choice of parameter polynomials, for every Cartan datum and
every commutative ring. -/
theorem isParameterPolynomials_standardDatum :
    IsParameterPolynomials C (KacMoody.standardDatum k C) := by
  classical
  refine ⟨fun i => by simp [KacMoody.standardDatum], fun i j hij => ?_, fun i j hij => ?_,
    fun i j => ?_⟩
  · unfold KacMoody.standardDatum
    rw [if_neg hij]
    have hc := C.cartan_nonpos i j hij
    have hc' := C.cartan_nonpos j i hij.symm
    split_ifs with h0
    · rw [h0, mul_zero, neg_zero]
      exact isWeightedHomogeneous_one k _
    · refine IsWeightedHomogeneous.add ?_ ?_
      · have h := (isWeightedHomogeneous_X k ![2 * (C.d i : ℤ), 2 * (C.d j : ℤ)] 0).pow
          (-C.cartan i j).toNat
        have e : (-C.cartan i j).toNat • ![2 * (C.d i : ℤ), 2 * (C.d j : ℤ)] 0 =
            -(2 * (C.d i : ℤ) * C.cartan i j) := by
          rw [nsmul_eq_mul, Matrix.cons_val_zero, Int.toNat_of_nonneg (by omega)]
          ring
        rwa [e] at h
      · have h := (isWeightedHomogeneous_X k ![2 * (C.d i : ℤ), 2 * (C.d j : ℤ)] 1).pow
          (-C.cartan j i).toNat
        have e : (-C.cartan j i).toNat • ![2 * (C.d i : ℤ), 2 * (C.d j : ℤ)] 1 =
            -(2 * (C.d i : ℤ) * C.cartan i j) := by
          rw [nsmul_eq_mul, Matrix.cons_val_one, Int.toNat_of_nonneg (by omega)]
          have hs := C.symm i j
          simp only [Matrix.cons_val_zero]
          linarith
        rwa [e] at h
  · unfold KacMoody.standardDatum
    rw [if_neg hij]
    have hc := C.cartan_nonpos i j hij
    split_ifs with h0
    · rw [h0]
      simp
    · have ha : (-C.cartan i j).toNat ≠ 0 := by omega
      rw [coeff_add, X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial,
        if_pos rfl, if_neg, add_zero]
      · exact isUnit_one
      · intro h
        have h1 := DFunLike.congr_fun h 0
        simp only [Finsupp.single_apply] at h1
        simp at h1
        exact ha h1.symm
  · unfold KacMoody.standardDatum
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : ¬ j = i := fun h => hij h.symm
      rw [if_neg hij, if_neg hji]
      by_cases h0 : C.cartan i j = 0
      · rw [if_pos h0, if_pos ((cartan_eq_zero_iff i j).1 h0)]
        simp
      · rw [if_neg h0, if_neg (fun h => h0 ((cartan_eq_zero_iff i j).2 h))]
        simp [add_comm]

/-- The matrix of Khovanov and Lauda for a simple graph, `Q_ij = u + v` for two vertices joined
by an edge and `Q_ij = 1` for two distinct vertices that are not joined, is a choice of
parameter polynomials for the Cartan datum of the graph. -/
theorem isParameterPolynomials_graphDatum (G : SimpleGraph I) :
    IsParameterPolynomials (KLRAlgebra.graphCartanDatum G) (KLRAlgebra.graphDatum (k := k) G) := by
  classical
  have h : KLRAlgebra.graphDatum (k := k) G =
      KacMoody.standardDatum k (KLRAlgebra.graphCartanDatum G) := by
    funext i j
    by_cases hij : i = j
    · simp [KacMoody.standardDatum, KLRAlgebra.graphDatum, hij]
    · have hji : ¬ j = i := fun h => hij h.symm
      by_cases hadj : G.Adj i j
      · simp [KacMoody.standardDatum, KLRAlgebra.graphDatum, KLRAlgebra.graphCartanDatum,
          KLRAlgebra.graphForm, hij, hji, hadj, hadj.symm]
      · simp [KacMoody.standardDatum, KLRAlgebra.graphDatum, KLRAlgebra.graphCartanDatum,
          KLRAlgebra.graphForm, hij, hadj]
  rw [h]
  exact isParameterPolynomials_standardDatum _ k

end Examples

/-- For `𝔰𝔩₃`, with Cartan matrix of rows `(2, -1)` and `(-1, 2)`, the family
`Q_01 = Q_10 = u + v` is a choice of parameter polynomials over `ℤ`. -/
theorem isParameterPolynomials_typeA_two :
    IsParameterPolynomials (CartanDatum.typeA 2)
      (![![0, X 0 + X 1], ![X 0 + X 1, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
    · exact (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change IsUnit (coeff (Finsupp.single 0 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ))
      simp [coeff_X, Finsupp.single_eq_single_iff]
    · change IsUnit (coeff (Finsupp.single 0 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ))
      simp [coeff_X, Finsupp.single_eq_single_iff]
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- For `𝔰𝔩₃` the family `Q_01 = u - v`, `Q_10 = v - u` is a choice of parameter polynomials over
`ℤ`: the leading coefficients are `1` and `-1`. -/
theorem isParameterPolynomials_typeA_two_signed :
    IsParameterPolynomials (CartanDatum.typeA 2)
      (![![0, X 0 - X 1], ![X 1 - X 0, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (isWeightedHomogeneous_X ℤ _ 0).sub (isWeightedHomogeneous_X ℤ _ 1)
    · exact (isWeightedHomogeneous_X ℤ _ 1).sub (isWeightedHomogeneous_X ℤ _ 0)
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change IsUnit (coeff (Finsupp.single 0 1) (X 0 - X 1 : MvPolynomial (Fin 2) ℤ))
      rw [coeff_sub, coeff_X, coeff_X]
      simp [Finsupp.single_eq_single_iff]
    · change IsUnit (coeff (Finsupp.single 0 1) (X 1 - X 0 : MvPolynomial (Fin 2) ℤ))
      rw [coeff_sub, coeff_X, coeff_X]
      simp [Finsupp.single_eq_single_iff]
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;> simp

/-- For `𝔰𝔩₄`, with the vertices `0` and `2` not joined, the family with `Q_ij = u + v` for the
joined pairs and `Q_02 = Q_20 = 1` is a choice of parameter polynomials over `ℤ`. -/
theorem isParameterPolynomials_typeA_three :
    IsParameterPolynomials (CartanDatum.typeA 3)
      (![![0, X 0 + X 1, 1], ![X 0 + X 1, 0, X 0 + X 1], ![1, X 0 + X 1, 0]] :
        Fin 3 → Fin 3 → MvPolynomial (Fin 2) ℤ) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
      | exact isWeightedHomogeneous_one ℤ _
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (change IsUnit (coeff (Finsupp.single 0 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ))
         simp [coeff_X, Finsupp.single_eq_single_iff])
      | (change IsUnit (coeff (Finsupp.single 0 0) (1 : MvPolynomial (Fin 2) ℤ))
         simp)
  · fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- For type `B₂`, with Cartan matrix of rows `(2, -2)` and `(-1, 2)` and symmetrizers `(1, 2)`,
the family `Q_01 = u ^ 2 + v`, `Q_10 = u + v ^ 2` is a choice of parameter polynomials over `ℤ`:
both are homogeneous of degree `4`, the dot on the short root having degree `2` and the dot on
the long root degree `4`. -/
theorem isParameterPolynomials_typeB2 :
    IsParameterPolynomials CartanDatum.typeB2
      (![![0, X 0 ^ 2 + X 1], ![X 0 + X 1 ^ 2, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ((isWeightedHomogeneous_X ℤ _ 0).pow 2).add (isWeightedHomogeneous_X ℤ _ 1)
    · exact (isWeightedHomogeneous_X ℤ _ 0).add ((isWeightedHomogeneous_X ℤ _ 1).pow 2)
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change IsUnit (coeff (Finsupp.single 0 2) (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℤ))
      simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
    · change IsUnit (coeff (Finsupp.single 0 1) (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ))
      simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- For the affine datum `A₁⁽¹⁾`, with Cartan matrix of rows `(2, -2)` and `(-2, 2)`, the family
`Q_01 = Q_10 = u ^ 2 + 3 u v + v ^ 2` is a choice of parameter polynomials over `ℤ`: monomials
other than `u ^ (-c_ij)` and `v ^ (-c_ji)` may occur. -/
theorem isParameterPolynomials_affineA1_mixed :
    IsParameterPolynomials CartanDatum.affineA1
      (![![0, X 0 ^ 2 + C 3 * (X 0 * X 1) + X 1 ^ 2],
          ![X 0 ^ 2 + C 3 * (X 0 * X 1) + X 1 ^ 2, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  have hh : IsWeightedHomogeneous ![(2 : ℤ), 2]
      (X 0 ^ 2 + C 3 * (X 0 * X 1) + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) 4 :=
    (((isWeightedHomogeneous_X ℤ _ 0).pow 2).add ((isWeightedHomogeneous_C _ 3).mul
      ((isWeightedHomogeneous_X ℤ _ 0).mul (isWeightedHomogeneous_X ℤ _ 1)))).add
      ((isWeightedHomogeneous_X ℤ _ 1).pow 2)
  have hc : coeff (Finsupp.single 0 2)
      (X 0 ^ 2 + C 3 * (X 0 * X 1) + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) = 1 := by
    have e : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [X, X, monomial_mul, one_mul]
    have hne : ¬ Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = Finsupp.single 0 2 := by
      intro h
      have h1 := DFunLike.congr_fun h 1
      simp at h1
    rw [coeff_add, coeff_add, coeff_C_mul, e, coeff_monomial, if_neg hne, coeff_X_pow,
      coeff_X_pow]
    simp [Finsupp.single_eq_single_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hh
    · exact hh
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hc ▸ isUnit_one
    · exact hc ▸ isUnit_one
    · exact absurd rfl hij
  · have hs : (X 0 ^ 2 + C 3 * (X 0 * X 1) + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) =
        rename (Equiv.swap 0 1) (X 0 ^ 2 + C 3 * (X 0 * X 1) + X 1 ^ 2) := by
      simp only [map_add, map_mul, map_pow, rename_C, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring
    fin_cases i <;> fin_cases j
    · simp
    · exact hs
    · exact hs
    · simp

/-- For `𝔰𝔩₃` over `ℚ` the family `Q_01 = 2 u + v`, `Q_10 = u + 2 v` is a choice of parameter
polynomials: over a field every nonzero leading coefficient is allowed. -/
theorem isParameterPolynomials_typeA_two_rat :
    IsParameterPolynomials (CartanDatum.typeA 2)
      (![![0, C 2 * X 0 + X 1], ![X 0 + C 2 * X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ((isWeightedHomogeneous_C _ 2).mul (isWeightedHomogeneous_X ℚ _ 0)).add
        (isWeightedHomogeneous_X ℚ _ 1)
    · exact (isWeightedHomogeneous_X ℚ _ 0).add
        ((isWeightedHomogeneous_C _ 2).mul (isWeightedHomogeneous_X ℚ _ 1))
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change IsUnit (coeff (Finsupp.single 0 1) (C 2 * X 0 + X 1 : MvPolynomial (Fin 2) ℚ))
      rw [coeff_add, coeff_C_mul, coeff_X, coeff_X]
      simp [Finsupp.single_eq_single_iff]
    · change IsUnit (coeff (Finsupp.single 0 1) (X 0 + C 2 * X 1 : MvPolynomial (Fin 2) ℚ))
      rw [coeff_add, coeff_C_mul, coeff_X, coeff_X]
      simp [Finsupp.single_eq_single_iff]
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;> simp [add_comm]

/-! ### Families that are not choices of parameter polynomials -/

/-- A family with a nonzero diagonal entry is not a choice of parameter polynomials. -/
theorem not_isParameterPolynomials_diag :
    ¬ IsParameterPolynomials (CartanDatum.typeA 2)
      (![![1, X 0 + X 1], ![X 0 + X 1, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.diag 0
  simp at h0

/-- For `𝔰𝔩₃` the family `Q_01 = Q_10 = u + v + 1` is not a choice of parameter polynomials: it
is not homogeneous. -/
theorem not_isParameterPolynomials_inhomogeneous :
    ¬ IsParameterPolynomials (CartanDatum.typeA 2)
      (![![0, X 0 + X 1 + 1], ![X 0 + X 1 + 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isWeightedHomogeneous 0 1 (by decide) (d := 0)
    (by simp [coeff_X, coeff_one])
  simp at h0
  revert h0
  decide

/-- For `𝔰𝔩₃` the family `Q_01 = Q_10 = u` is not a choice of parameter polynomials: `Q_10(u, v)`
is not `Q_01(v, u) = v`. -/
theorem not_isParameterPolynomials_same_variable :
    ¬ IsParameterPolynomials (CartanDatum.typeA 2)
      (![![0, X 0], ![X 0, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.symm 0 1
  simp at h0

/-- For `𝔰𝔩₃` over `ℤ` the family `Q_01 = 2 u + v`, `Q_10 = u + 2 v` is not a choice of parameter
polynomials: the leading coefficient `2` is not a unit of `ℤ`. -/
theorem not_isParameterPolynomials_typeA_two_int :
    ¬ IsParameterPolynomials (CartanDatum.typeA 2)
      (![![0, C 2 * X 0 + X 1], ![X 0 + C 2 * X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isUnit_coeff 0 1 (by decide)
  have e : coeff (Finsupp.single 0 (-(CartanDatum.typeA 2).cartan 0 1).toNat)
      ((![![0, C 2 * X 0 + X 1], ![X 0 + C 2 * X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) 0 1) = 2 := by
    change coeff (Finsupp.single 0 1) (C 2 * X 0 + X 1 : MvPolynomial (Fin 2) ℤ) = 2
    rw [coeff_add, coeff_C_mul, coeff_X, coeff_X]
    simp [Finsupp.single_eq_single_iff]
  rw [e, Int.isUnit_iff] at h0
  omega

/-- For `𝔰𝔩₃` the family `Q_01 = v`, `Q_10 = u` is not a choice of parameter polynomials: `Q_01`
has no term `u`. -/
theorem not_isParameterPolynomials_no_leading :
    ¬ IsParameterPolynomials (CartanDatum.typeA 2)
      (![![0, X 1], ![X 0, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isUnit_coeff 0 1 (by decide)
  have e : coeff (Finsupp.single 0 (-(CartanDatum.typeA 2).cartan 0 1).toNat)
      ((![![0, X 1], ![X 0, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) 0 1) = 0 := by
    change coeff (Finsupp.single 0 1) (X 1 : MvPolynomial (Fin 2) ℤ) = 0
    simp [coeff_X, Finsupp.single_eq_single_iff]
  rw [e] at h0
  simp at h0

/-- The zero family is not a choice of parameter polynomials for `𝔰𝔩₃`. -/
theorem not_isParameterPolynomials_zero :
    ¬ IsParameterPolynomials (CartanDatum.typeA 2)
      (0 : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isUnit_coeff 0 1 (by decide)
  simp at h0

/-- For type `B₂` the family `Q_01 = u + v ^ 2`, `Q_10 = u ^ 2 + v`, with the exponents the
wrong way around, is not a choice of parameter polynomials. -/
theorem not_isParameterPolynomials_typeB2_swapped :
    ¬ IsParameterPolynomials CartanDatum.typeB2
      (![![0, X 0 + X 1 ^ 2], ![X 0 ^ 2 + X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isUnit_coeff 0 1 (by decide)
  have e : coeff (Finsupp.single 0 (-CartanDatum.typeB2.cartan 0 1).toNat)
      ((![![0, X 0 + X 1 ^ 2], ![X 0 ^ 2 + X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) 0 1) = 0 := by
    change coeff (Finsupp.single 0 2) (X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) = 0
    simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
  rw [e] at h0
  simp at h0

/-- For `𝔰𝔩₄` the family with all entries `u + v` off the diagonal is not a choice of parameter
polynomials: for the vertices `0` and `2`, which are not joined, `Q_02` has to be constant. -/
theorem not_isParameterPolynomials_typeA_three :
    ¬ IsParameterPolynomials (CartanDatum.typeA 3)
      (![![0, X 0 + X 1, X 0 + X 1], ![X 0 + X 1, 0, X 0 + X 1], ![X 0 + X 1, X 0 + X 1, 0]] :
        Fin 3 → Fin 3 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isWeightedHomogeneous 0 2 (by decide) (d := Finsupp.single 0 1)
    (by
      change coeff (Finsupp.single 0 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0
      simp [coeff_X, Finsupp.single_eq_single_iff])
  have hc : (CartanDatum.typeA 3).cartan 0 2 = 0 := by decide
  have hd : ((CartanDatum.typeA 3).d 0 : ℤ) = 1 := rfl
  rw [weight_fin_two, hc, hd] at h0
  simp at h0

/-! ### Properties -/

section Properties

variable {I : Type*} {C : CartanDatum I} {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- Every monomial `u ^ p v ^ q` of `Q_ij` has `p d_i + q d_j = -d_i c_ij`. -/
theorem monomial_degree (hQ : IsParameterPolynomials C Q) {i j : I} {m : Fin 2 →₀ ℕ}
    (hm : coeff m (Q i j) ≠ 0) :
    (m 0 : ℤ) * C.d i + (m 1 : ℤ) * C.d j = -((C.d i : ℤ) * C.cartan i j) :=
  hQ.weight_eq hm

/-- The highest power of `u` in `Q_ij` is `u ^ (-c_ij)`, and it comes without any power of `v`:
a monomial `u ^ p v ^ q` of `Q_ij` has `p ≤ -c_ij`, and `q = 0` if `p = -c_ij`. -/
theorem monomial_le (hQ : IsParameterPolynomials C Q) {i j : I} {m : Fin 2 →₀ ℕ}
    (hm : coeff m (Q i j) ≠ 0) :
    (m 0 : ℤ) ≤ -C.cartan i j ∧ ((m 0 : ℤ) = -C.cartan i j → m 1 = 0) :=
  ⟨hQ.le_of_coeff_ne_zero hm, hQ.eq_zero_of_coeff_ne_zero hm⟩

/-- The coefficient of `v ^ (-c_ji)` in `Q_ij` is the leading coefficient of `Q_ji`, the
coefficient of `u ^ (-c_ji)`, and a unit. -/
theorem coeff_second_variable (hQ : IsParameterPolynomials C Q) {i j : I} (hij : i ≠ j) :
    coeff (Finsupp.single 1 (-C.cartan j i).toNat) (Q i j) =
        coeff (Finsupp.single 0 (-C.cartan j i).toNat) (Q j i) ∧
      IsUnit (coeff (Finsupp.single 1 (-C.cartan j i).toNat) (Q i j)) :=
  ⟨hQ.coeff_single_one i j _, hQ.isUnit_coeff_single_one hij⟩

/-- If `c_ij = 0` for `i ≠ j` then `Q_ij` is a constant, and a unit. -/
theorem eq_C_unit_of_cartan_eq_zero (hQ : IsParameterPolynomials C Q) {i j : I} (hij : i ≠ j)
    (h : C.cartan i j = 0) : ∃ t : kˣ, Q i j = MvPolynomial.C (t : k) := by
  have hu := hQ.isUnit_coeff i j hij
  rw [h, neg_zero, Int.toNat_zero, Finsupp.single_zero] at hu
  exact ⟨hu.unit, hQ.eq_C_of_cartan_eq_zero h⟩

/-- If `c_ij = c_ji = -1` then `Q_ij = t_ij u + t_ji v`, with the leading coefficients `t_ij` of
`Q_ij` and `t_ji` of `Q_ji`. -/
theorem eq_of_cartan_eq_neg_one (hQ : IsParameterPolynomials C Q) {i j : I}
    (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    Q i j = MvPolynomial.C (coeff (Finsupp.single 0 1) (Q i j)) * X 0 +
      MvPolynomial.C (coeff (Finsupp.single 0 1) (Q j i)) * X 1 := by
  have hd : (C.d i : ℤ) = C.d j := by
    have hs := C.symm i j
    rw [h, h'] at hs
    linarith
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have h01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
    simp [Finsupp.single_eq_single_iff]
  ext m
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
  by_cases h0 : Finsupp.single 0 1 = m
  · subst h0
    simp [h01]
  · by_cases h1 : Finsupp.single 1 1 = m
    · subst h1
      rw [if_neg h01.symm, if_pos rfl, mul_zero, zero_add, mul_one]
      exact hQ.coeff_single_one i j 1
    · rw [if_neg h0, if_neg h1, mul_zero, mul_zero, add_zero]
      by_contra hne
      have hw := hQ.weight_eq hne
      rw [h, ← hd] at hw
      have hsum : (m 0 : ℤ) + (m 1 : ℤ) = 1 := by
        have : ((m 0 : ℤ) + (m 1 : ℤ)) * C.d i = 1 * C.d i := by linarith
        exact mul_right_cancel₀ hdi.ne' this
      have hcases : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      rcases hcases with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · refine h0 ?_
        ext a
        fin_cases a
        · simpa using e0.symm
        · simpa using e1.symm
      · refine h1 ?_
        ext a
        fin_cases a
        · simpa using e0.symm
        · simpa using e1.symm

/-- For `i ≠ j` the scalar `t_ij = Q_ij(1, 0)` is the coefficient of `u ^ (-c_ij)` in `Q_ij`,
and a unit. -/
theorem eval_one_zero_eq (hQ : IsParameterPolynomials C Q) {i j : I} (hij : i ≠ j) :
    eval ![1, 0] (Q i j) = coeff (Finsupp.single 0 (-C.cartan i j).toNat) (Q i j) ∧
      IsUnit (eval ![1, 0] (Q i j)) :=
  ⟨hQ.eval_one_zero i j, (hQ.eval_one_zero i j).symm ▸ hQ.isUnit_coeff i j hij⟩

/-- The values of the polynomials satisfy `Q_ji(a, b) = Q_ij(b, a)`. -/
theorem eval_swap (hQ : IsParameterPolynomials C Q) (i j : I) (a b : k) :
    eval ![a, b] (Q j i) = eval ![b, a] (Q i j) := by
  have h : (![a, b] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → k) = ![b, a] := by
    funext x
    fin_cases x <;> simp
  rw [hQ.symm i j, eval_rename, h]

/-- `Q_ij` is also homogeneous of degree `-2 d_j c_ji`, which is the same degree. -/
theorem isWeightedHomogeneous_symm_degree (hQ : IsParameterPolynomials C Q) {i j : I}
    (hij : i ≠ j) :
    IsWeightedHomogeneous ![2 * (C.d i : ℤ), 2 * (C.d j : ℤ)] (Q i j)
      (-(2 * (C.d j : ℤ) * C.cartan j i)) := by
  have h := hQ.isWeightedHomogeneous i j hij
  rwa [mul_assoc, C.symm i j, ← mul_assoc] at h

/-- A choice of parameter polynomials is homogeneous for the pairing `i · j = d_i c_ij` of the
Cartan datum in the sense of the gradings of the Khovanov–Lauda–Rouquier algebras: every
monomial `u ^ p v ^ q` of `Q_ij`, `i ≠ j`, has `p (i · i) + q (j · j) = -(i · j + j · i)`. -/
theorem isHomogeneous_pairing (hQ : IsParameterPolynomials C Q) :
    KLRAlgebra.IsHomogeneous C.pairing Q :=
  CartanPairing.isHomogeneous_pairing C fun i j _ => hQ.isWeightedHomogeneous_pairing i j

end Properties

end KLR.ParameterPolynomialsSanity

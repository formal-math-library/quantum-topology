import Canon.Lemmas.ComplementaryLemmas.PrincipalTriple.AdjointExp
import Canon.Lemmas.RingTheory.Nilpotent.Log

/-!
# Conjugation by an upper triangular matrix is a product of exponentials

An invertible upper triangular complex matrix is a diagonal matrix times a unipotent one, and both
have upper triangular logarithms. So on the traceless matrices the conjugation by it is a product of
two exponentials of inner derivations of upper triangular matrices.

## Main results

* `ComplementaryLemmas.PrincipalTriple.exists_expAdjoint_mul_eq`
-/

open LieAlgebra LieAlgebra.SpecialLinear Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace ComplementaryLemmas.PrincipalTriple

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The exponential of a nilpotent matrix is a finite sum. -/
theorem exp_eq_of_isNilpotent {a : Matrix ι ι ℂ} (ha : IsNilpotent a) :
    exp a = IsNilpotent.exp a := by
  obtain ⟨k, hk⟩ := ha
  rw [exp_eq_tsum ℚ, IsNilpotent.exp_eq_sum hk]
  exact tsum_eq_sum fun i hi => by
    rw [pow_eq_zero_of_le (not_lt.1 fun h => hi (Finset.mem_range.2 h)) hk, smul_zero]

/-- The exponential of the inner derivation, without inverses. -/
theorem coe_expAdjoint_mul_exp (X Z : sl ι ℂ) :
    (expAdjoint X 1 Z).1 * exp X.1 = exp X.1 * Z.1 := by
  rw [coe_expAdjoint, one_smul, mul_assoc, ← Matrix.exp_add_of_commute _ _
    (Commute.refl X.1).neg_left, neg_add_cancel, exp_zero, mul_one]

variable (n) in
/-- The upper triangular matrices. -/
def upper : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j, j < i → A i j = 0}
  mul_mem' {A B} hA hB i j hij := by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with h | h
    · rw [hA i k h, zero_mul]
    · rw [hB k j (hij.trans_le h), mul_zero]
  add_mem' hA hB i j hij := by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  algebraMap_mem' r i j hij := by rw [algebraMap_matrix_apply, if_neg hij.ne']

open scoped IsMulCommutative in
/-- A unipotent upper triangular matrix is the exponential of a nilpotent upper triangular one. -/
theorem exists_upper_exp_eq {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ upper n)
    (hU' : ∀ i, U i i = 1) : ∃ a ∈ upper n, IsNilpotent a ∧ exp a = U := by
  have h1 : (U - 1) ^ n = 0 := by
    have h2 := Matrix.aeval_self_charpoly (U - 1)
    rw [charpoly_of_isUpperTriangular _ fun i j hij =>
        (upper n).sub_mem hU (upper n).one_mem i j hij,
      Finset.prod_congr rfl fun i _ => by
        rw [Matrix.sub_apply, hU', one_apply_eq, sub_self, map_zero, sub_zero]] at h2
    simpa using h2
  obtain ⟨a, ha, h⟩ := IsNilpotent.exists_exp_eq
    (u := (⟨U, Algebra.self_mem_adjoin_singleton ℚ U⟩ : Algebra.adjoin ℚ {U})) ⟨n, Subtype.ext h1⟩
  have ha' : IsNilpotent a.1 := ha.map (Algebra.adjoin ℚ {U}).val
  refine ⟨a.1, Algebra.adjoin_le (Set.singleton_subset_iff.2 hU) a.2, ha', ?_⟩
  rw [exp_eq_of_isNilpotent ha']
  exact (IsNilpotent.map_exp ha (Algebra.adjoin ℚ {U}).val).symm.trans (congrArg Subtype.val h)

/-- **The conjugation by an invertible upper triangular matrix** is a product of two exponentials of
inner derivations of upper triangular matrices. -/
theorem exists_expAdjoint_mul_eq {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ upper n)
    (hg' : ∀ i, g i i ≠ 0) : ∃ X Y : sl (Fin n) ℂ, X.1 ∈ upper n ∧ Y.1 ∈ upper n ∧
      ∀ Z, (expAdjoint X 1 (expAdjoint Y 1 Z)).1 * g = g * Z.1 := by
  obtain ⟨a, ha, ha', hexp⟩ := exists_upper_exp_eq (U := of fun i j => (g i i)⁻¹ * g i j)
    (fun i j hij => by rw [of_apply, hg i j hij, mul_zero]) fun i => inv_mul_cancel₀ (hg' i)
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => g i i
  have hgD : g = D * exp a := by
    ext i j
    rw [hexp, diagonal_mul, of_apply, mul_inv_cancel_left₀ (hg' i)]
  let m : ℂ := (∑ i, Complex.log (g i i)) / n
  let X : sl (Fin n) ℂ := ⟨diagonal fun i => Complex.log (g i i) - m, by
    change (diagonal fun i : Fin n => Complex.log (g i i) - m).trace = 0
    rw [trace_diagonal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_eq_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')).symm⟩
  let Y : sl (Fin n) ℂ := ⟨a, (isNilpotent_trace_of_isNilpotent ha').eq_zero⟩
  have hX : exp X.1 = Complex.exp (-m) • D := by
    rw [exp_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, sub_eq_neg_add, Complex.exp_add,
      Complex.exp_log (hg' i)]
    rfl
  have hXD (W : sl (Fin n) ℂ) : (expAdjoint X 1 W).1 * D = D * W.1 := by
    have := coe_expAdjoint_mul_exp X W
    rw [hX, mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (Complex.exp_ne_zero (-m)) this
  refine ⟨X, Y, fun i j hij => diagonal_apply_ne _ hij.ne', ha, fun Z => ?_⟩
  rw [hgD, ← mul_assoc, hXD, mul_assoc, mul_assoc]
  exact congrArg (D * ·) (coe_expAdjoint_mul_exp Y Z)

end ComplementaryLemmas.PrincipalTriple

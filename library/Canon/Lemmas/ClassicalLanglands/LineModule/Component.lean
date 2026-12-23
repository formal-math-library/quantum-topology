import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SymbolBracket
import Canon.Lemmas.ClassicalLanglands.LineModule.Chart

/-!
# Components of characteristic varieties that vanish along a line

If all covectors of a component of a characteristic variety on the product with a line vanish along
the line, then with each covector the component contains all translates along the line, since it is
coisotropic.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.IsLineChart

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}
  {M : Type*} [AddCommGroup M] [Module D M] [Module E M] {t d : Module.End D M}
  (h : IsLineChart Φ Ψ t d)

include h

theorem commute_op_nf_lineSymbol (s : MvPolynomial (Fin n) R) :
    Commute (Ψ.op (Fin.last n)) (Ψ.nf (lineSymbol R n s)) := by
  induction s using MvPolynomial.induction_on with
  | C r =>
    rw [show lineSymbol R n (C r) = C (Polynomial.C r) by simp [lineSymbol], nf_C, Commute,
      SemiconjBy, Ψ.op_coeff, h.der_last_C, map_zero, add_zero]
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_right hq
  | mul_X p i hp =>
    rw [map_mul, show lineSymbol R n (X i) = X i.castSucc by simp [lineSymbol], nf_mul_X]
    exact hp.mul_right (Ψ.op_commute _ _)

theorem op_mul_nf_lineExtend (p : Polynomial (MvPolynomial (Fin n) R)) :
    Ψ.op (Fin.last n) * Ψ.nf (lineExtend R n p) = Ψ.nf (lineExtend R n p) * Ψ.op (Fin.last n) +
      Ψ.nf (lineExtend R n (Polynomial.derivative p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, hp, hq, map_add, map_add, map_add, add_mul]
    abel
  | monomial i s =>
    have h1 : ∀ i s, lineExtend R n (Polynomial.monomial i s) =
        C (Polynomial.X ^ i) * lineSymbol R n s := fun i s => by simp [lineExtend, mul_comm]
    rw [Polynomial.derivative_monomial, h1, h1, nf_C_mul, nf_C_mul, ← mul_assoc, Ψ.op_coeff,
      add_mul, mul_assoc, (h.commute_op_nf_lineSymbol s).eq, ← mul_assoc, Derivation.leibniz_pow,
      h.der_last_X, map_mul, map_natCast, mul_comm (lineSymbol R n s), ← C_eq_coe_nat, nf_C_mul]
    simp only [map_mul, map_pow, map_natCast, smul_eq_mul, mul_one, nsmul_eq_mul, add_right_inj,
      ← mul_assoc, (Nat.cast_commute i _).eq]
    rw [mul_assoc, (Nat.cast_commute i _).eq, ← mul_assoc]

theorem lineExtend_derivative_mem [IsNoetherianRing R] [Algebra ℚ R] {G : Ψ.Filtration M}
    (hG : G.IsGood) {q : Ideal (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : q ∈ (Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) G.Gr).minimalPrimes)
    (hX : X (Fin.last n) ∈ q) {p : Polynomial (MvPolynomial (Fin n) R)}
    (hp : lineExtend R n p ∈ q) : lineExtend R n (Polynomial.derivative p) ∈ q := by
  have h1 : p = ∑ a ∈ Finset.range ((lineExtend R n p).totalDegree + 1),
      lineRestrict R n (homogeneousComponent a (lineExtend R n p)) := by
    rw [← map_sum, sum_homogeneousComponent]
    exact (DFunLike.congr_fun lineRestrict_comp_lineExtend p).symm
  rw [h1, map_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h2 := G.homogeneousComponent_mem hq hp a
  have h3 := lineRestrict_coeff_isHomogeneous
    (homogeneousComponent_isHomogeneous a (lineExtend R n p))
  obtain ⟨u, hu⟩ := exists_eq_lineExtend (homogeneousComponent a (lineExtend R n p))
  set p' := lineRestrict R n (homogeneousComponent a (lineExtend R n p))
  have h4 : lineExtend R n p' ∈ q := by
    rw [hu] at h2
    exact (Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ u hX)).1 h2
  have h5 : ∀ i, ((Polynomial.derivative p').coeff i).IsHomogeneous a := fun i => by
    rw [Polynomial.coeff_derivative]
    simpa using (h3 (i + 1)).mul (isHomogeneous_C (Fin n) ((i : R) + 1))
  have key := hG.symbol_commutator_mem hq (a := 1) (b := a) (P := Ψ.op (Fin.last n))
    (Q := Ψ.nf (lineExtend R n p')) (Ψ.op_mem_orderLT _)
    (Ψ.nf_mem_orderLT (isHomogeneous_mem_polyLT (lineExtend_isHomogeneous h3)))
    (by rwa [← Ψ.nf_X, Ψ.symbol_nf (isHomogeneous_X _ _)])
    (by rwa [Ψ.symbol_nf (lineExtend_isHomogeneous h3)])
  rwa [h.op_mul_nf_lineExtend, add_sub_cancel_left, Nat.add_sub_cancel_left,
    Ψ.symbol_nf (lineExtend_isHomogeneous h5)] at key

/-- **A component where the covectors vanish along the line** is a union of lines. -/
theorem mem_map_C [IsNoetherianRing R] [Algebra ℚ R] {G : Ψ.Filtration M}
    (hG : G.IsGood) {q : Ideal (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : q ∈ (Module.annihilator (MvPolynomial (Fin (n + 1)) (Polynomial R)) G.Gr).minimalPrimes)
    (hX : X (Fin.last n) ∈ q) {p : Polynomial (MvPolynomial (Fin n) R)}
    (hp : lineExtend R n p ∈ q) : p ∈ (q.comap (lineSymbol R n)).map Polynomial.C := by
  rw [Ideal.mem_map_C_iff]
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree ≤ d := ⟨_, le_rfl⟩
  induction d generalizing p with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_le_zero hd] at hp ⊢
    rintro (_ | i)
    · simpa [lineExtend] using hp
    · simp
  | succ d ih =>
    have h1 := ih (h.lineExtend_derivative_mem hG hq hX hp)
      ((Polynomial.natDegree_derivative_le p).trans (by omega))
    have h2 : ∀ i, p.coeff (i + 1) ∈ q.comap (lineSymbol R n) := fun i => by
      have h3 := Ideal.mul_mem_right (C (algebraMap ℚ R (i + 1 : ℚ)⁻¹)) _ (h1 i)
      rw [Polynomial.coeff_derivative, mul_assoc] at h3
      have h4 : ((i : MvPolynomial (Fin n) R) + 1) * C (algebraMap ℚ R (i + 1 : ℚ)⁻¹) = 1 := by
        rw [show ((i : MvPolynomial (Fin n) R) + 1) = C (algebraMap ℚ R (i + 1 : ℚ)) by simp,
          ← map_mul, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, map_one]
      rwa [h4, mul_one] at h3
    rintro (_ | i)
    · rw [← p.divX_mul_X_add, map_add, map_mul] at hp
      have h4 := (Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ (lineExtend_mem fun i => by
        rw [Polynomial.coeff_divX]
        exact h2 i))).1 hp
      simpa [lineExtend] using h4
    · exact h2 i

end DifferentialFrame.IsLineChart

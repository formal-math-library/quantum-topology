/-
The symbols of commutators of differential operators are Poisson brackets.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Coisotropic
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection
import Canon.Lemmas.RingTheory.Derivation.PoissonBracket

/-!
# Symbols and Poisson brackets

The symbol of the commutator of two differential operators is the Poisson bracket of their symbols.
So the ideals of the components of characteristic varieties are closed under Poisson brackets.

## Main results

* `DifferentialFrame.symbol_commutator`: the symbol of a commutator.
* `DifferentialFrame.Filtration.IsGood.poissonBracket_mem`: components of characteristic varieties
  are coisotropic.
-/

noncomputable section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}

variable (Φ) in
/-- An operator of the frame moves to the right. -/
theorem op_mul_nf (i : Fin n) (s : MvPolynomial (Fin n) R) :
    Φ.op i * Φ.nf s = Φ.nf s * Φ.op i + Φ.nf (coeffDerivation (Φ.der i) s) := by
  induction s using MvPolynomial.induction_on with
  | C r => rw [nf_C, Φ.op_coeff, coeffDerivation_C, nf_C]
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | mul_X p j hp =>
    rw [nf_mul_X, ← mul_assoc, hp, Derivation.leibniz, coeffDerivation_X, smul_zero, zero_add,
      smul_eq_mul, mul_comm (X j), nf_mul_X, add_mul, mul_assoc, (Φ.op_commute i j).eq, ← mul_assoc]

variable (Φ) in
/-- The commutator of two operators is the Poisson bracket up to lower order. -/
theorem commutator_nf_sub_mem {a b : ℕ} {s t : MvPolynomial (Fin n) R}
    (hs : s ∈ polyLT R n (a + 1)) (ht : t ∈ polyLT R n (b + 1)) :
    Φ.nf s * Φ.nf t - Φ.nf t * Φ.nf s - Φ.nf (poissonBracket Φ.der s t) ∈
      Φ.orderLT (a + b - 1) := by
  induction b using Nat.strong_induction_on generalizing t with
  | _ b ih =>
  refine polyLT_induction (P := fun t => Φ.nf s * Φ.nf t - Φ.nf t * Φ.nf s -
    Φ.nf (poissonBracket Φ.der s t) ∈ Φ.orderLT (a + b - 1)) (by simp) (fun p q hp hq => ?_)
      (fun β c hβ => ?_) ht
  · convert add_mem hp hq using 1
    simp only [map_add, add_mul, mul_add]
    abel
  by_cases h0 : β = 0
  · have h1 : Φ.hamiltonian c s = poissonBracket Φ.der s (C c) := by
      simp only [hamiltonian_apply, poissonBracket_C, mul_comm]
    have h2 := Φ.commutator_coeff_sub_mem a c hs
    rw [h1, ← nf_C] at h2
    exact h0 ▸ Φ.orderLT_mono (by omega) h2
  obtain ⟨γ, i, rfl⟩ := exists_eq_add_single h0
  rw [map_add, Finsupp.degree_single] at hβ
  obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
  have hm : monomial γ c ∈ polyLT R n (e + 1) := monomial_mem_polyLT _ (by omega)
  have h1 := ih e (by omega) hm
  have h2 : Φ.nf (monomial γ c) * Φ.nf (coeffDerivation (Φ.der i) s) -
      Φ.nf (monomial γ c * coeffDerivation (Φ.der i) s) ∈ Φ.orderLT (e + a) :=
    Φ.nf_mul_sub_mem hm (mem_polyLT.2 fun α hα => mem_polyLT.1 hs α fun h3 => hα (by
      rw [coeff_coeffDerivation, h3, map_zero]))
  have h3 : Φ.nf s * Φ.nf (monomial (γ + Finsupp.single i 1) c) -
      Φ.nf (monomial (γ + Finsupp.single i 1) c) * Φ.nf s -
        Φ.nf (poissonBracket Φ.der s (monomial (γ + Finsupp.single i 1) c)) =
      (Φ.nf s * Φ.nf (monomial γ c) - Φ.nf (monomial γ c) * Φ.nf s -
        Φ.nf (poissonBracket Φ.der s (monomial γ c))) * Φ.op i -
      (Φ.nf (monomial γ c) * Φ.nf (coeffDerivation (Φ.der i) s) -
        Φ.nf (monomial γ c * coeffDerivation (Φ.der i) s)) := by
    have h4 : monomial (γ + Finsupp.single i 1) c = monomial γ c * X i := by
      rw [X, monomial_mul, mul_one]
    rw [h4, Derivation.leibniz, poissonBracket_X, smul_neg, smul_eq_mul, smul_eq_mul, map_add,
      map_neg, mul_comm (X i), nf_mul_X, nf_mul_X, mul_assoc _ (Φ.op i), Φ.op_mul_nf]
    noncomm_ring
  rw [h3]
  refine sub_mem ?_ (Φ.orderLT_mono (by omega) h2)
  rcases Nat.eq_zero_or_pos (a + e) with h4 | h4
  · rw [h4, Nat.zero_sub, orderLT_zero, AddSubgroup.mem_bot] at h1
    rw [h1, zero_mul]
    exact zero_mem _
  · exact Φ.orderLT_mono (by omega) (Φ.mul_op_mem_orderLT h1 i)

variable (Φ) in
/-- **The symbol of a commutator** is the Poisson bracket of the symbols. -/
theorem symbol_commutator {a b : ℕ} {s t : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a)
    (ht : t.IsHomogeneous b) :
    Φ.symbol (a + b - 1) (Φ.nf s * Φ.nf t - Φ.nf t * Φ.nf s) = poissonBracket Φ.der s t := by
  have h0 {a b : ℕ} {s t : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a)
      (ht : t.IsHomogeneous b) (i : Fin n) :
      (pderiv i s * coeffDerivation (Φ.der i) t).IsHomogeneous (a + b - 1) := by
    rcases a with _ | a
    · rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hs),
        pderiv_C, zero_mul]
      exact isHomogeneous_zero _ _ _
    · rw [show a + 1 + b - 1 = a + b by omega]
      exact (isHomogeneous_pderiv hs i).mul fun α hα => ht fun h => hα (by
        rw [coeff_coeffDerivation, h, map_zero])
  have h1 : (poissonBracket Φ.der s t).IsHomogeneous (a + b - 1) := by
    rw [poissonBracket_apply]
    refine .sum _ _ _ fun i _ => (h0 hs ht i).sub ?_
    rw [mul_comm, add_comm]
    exact h0 ht hs i
  have h2 := Φ.symbol_eq_zero (Φ.commutator_nf_sub_mem (isHomogeneous_mem_polyLT hs)
    (isHomogeneous_mem_polyLT ht))
  rwa [map_sub, Φ.symbol_nf h1, sub_eq_zero] at h2

/-- The components of a characteristic variety are cones. -/
theorem Filtration.homogeneousComponent_mem {M : Type*} [AddCommGroup M] [Module D M]
    {G : Φ.Filtration M} {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes)
    {s : MvPolynomial (Fin n) R} (hs : s ∈ p) (a : ℕ) : homogeneousComponent a s ∈ p := by
  have h1 := hp.1.1.homogeneousCore (𝒜 := homogeneousSubmodule (Fin n) R)
  have hle := p.toIdeal_homogeneousCore_le (homogeneousSubmodule (Fin n) R)
  have h2 := hp.2 ⟨h1, G.isHomogeneous_annihilator.toIdeal_homogeneousCore_eq_self.symm.trans_le
    (Ideal.homogeneousCore_mono _ hp.1.2)⟩ hle
  have h3 := (p.homogeneousCore (homogeneousSubmodule (Fin n) R)).isHomogeneous a (h2 hs)
  rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin n) R) s a :
    homogeneousSubmodule (Fin n) R a) : MvPolynomial _ _) = homogeneousComponent a s from
      decomposition.decompose'_apply s a] at h3
  exact hle h3

/-- **Components of characteristic varieties are coisotropic.** -/
theorem Filtration.IsGood.poissonBracket_mem [IsNoetherianRing R] [Algebra ℚ R] {M : Type*}
    [AddCommGroup M] [Module D M] {G : Φ.Filtration M} (hG : G.IsGood)
    {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes)
    {s t : MvPolynomial (Fin n) R} (hs : s ∈ p) (ht : t ∈ p) : poissonBracket Φ.der s t ∈ p := by
  rw [← sum_homogeneousComponent t, map_sum]
  refine sum_mem fun b _ => ?_
  rw [poissonBracket_swap, ← sum_homogeneousComponent s, map_sum]
  refine neg_mem (sum_mem fun a _ => ?_)
  have hs' := homogeneousComponent_isHomogeneous a s
  have ht' := homogeneousComponent_isHomogeneous b t
  rw [← Φ.symbol_commutator ht' hs']
  exact hG.symbol_commutator_mem hp (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT ht'))
    (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs'))
    (by rw [Φ.symbol_nf ht']; exact G.homogeneousComponent_mem hp ht b)
    (by rw [Φ.symbol_nf hs']; exact G.homogeneousComponent_mem hp hs a)

end DifferentialFrame

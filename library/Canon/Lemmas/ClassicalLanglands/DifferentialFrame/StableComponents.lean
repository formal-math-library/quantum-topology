import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Coisotropic
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection

/-!
# Stable components of characteristic varieties

If the symbol of an operator of a frame vanishes on a component of the characteristic variety of a
module, then the component is stable under the derivation of the coefficients along this operator.
This is Gabber's theorem for this operator and those whose symbols vanish on the component.

## Main definition

* `DifferentialFrame.coeffDer`: the derivation of the coefficients.

## Main result

* `DifferentialFrame.Filtration.IsGood.coeffDer_mem`
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D M : Type*} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  [AddCommGroup M] [Module D M]

/-- The derivation of the coefficients of the symbols along an operator of the frame. -/
def coeffDer (i : Fin n) : MvPolynomial (Fin n) R →+ MvPolynomial (Fin n) R :=
  Φ.nf.symm.toAddMonoidHom.comp
    (((AddMonoidHom.mulLeft (Φ.op i)) - AddMonoidHom.mulRight (Φ.op i)).comp Φ.nf.toAddMonoidHom)

theorem nf_coeffDer (i : Fin n) (s : MvPolynomial (Fin n) R) :
    Φ.nf (Φ.coeffDer i s) = Φ.op i * Φ.nf s - Φ.nf s * Φ.op i := Φ.nf.apply_symm_apply _

theorem coeffDer_C_mul (i : Fin n) (f : R) (s : MvPolynomial (Fin n) R) :
    Φ.coeffDer i (C f * s) = C (Φ.der i f) * s + C f * Φ.coeffDer i s := by
  refine Φ.nf.injective ?_
  rw [map_add, nf_C_mul, nf_C_mul, nf_coeffDer, nf_coeffDer, nf_C_mul, ← mul_assoc, Φ.op_coeff]
  noncomm_ring

theorem coeffDer_monomial (i : Fin n) (α : Fin n →₀ ℕ) (f : R) :
    Φ.coeffDer i (monomial α f) = monomial α (Φ.der i f) := by
  have h : Φ.coeffDer i (monomial α 1) = 0 := by
    refine Φ.nf.injective ?_
    rw [nf_coeffDer, nf_monomial, map_one, one_mul, map_zero, ← opMonomial_single, ← opMonomial_add,
      ← opMonomial_add, add_comm, sub_self]
  have h' := Φ.coeffDer_C_mul i f (monomial α 1)
  rwa [h, mul_zero, add_zero, C_mul_monomial, C_mul_monomial, mul_one, mul_one] at h'

theorem isHomogeneous_coeffDer (i : Fin n) {s : MvPolynomial (Fin n) R} {b : ℕ}
    (hs : s.IsHomogeneous b) : (Φ.coeffDer i s).IsHomogeneous b := by
  rw [s.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  rw [coeffDer_monomial]
  exact isHomogeneous_monomial _ (of_not_not fun h => mem_support_iff.1 hα (hs.coeff_eq_zero h))

attribute [local instance] MvPolynomial.gradedAlgebra

variable {Φ} in
/-- **The components of the characteristic variety** on which the symbol of an operator of the frame
vanishes are stable under this operator. -/
theorem Filtration.IsGood.coeffDer_mem [IsNoetherianRing R] [Algebra ℚ R]
    {G : Φ.Filtration M} (hG : G.IsGood) {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes) {i : Fin n}
    (hi : X i ∈ p) {s : MvPolynomial (Fin n) R} (hs : s ∈ p) : Φ.coeffDer i s ∈ p := by
  have h1 : (p.homogeneousCore (homogeneousSubmodule (Fin n) R)).toIdeal = p :=
    (p.toIdeal_homogeneousCore_le _).antisymm (hp.2 ⟨hp.1.1.homogeneousCore,
      G.isHomogeneous_annihilator.toIdeal_homogeneousCore_eq_self.symm.trans_le
        (Ideal.homogeneousCore_mono _ hp.1.2)⟩ (p.toIdeal_homogeneousCore_le _))
  have h2 (b : ℕ) : homogeneousComponent b s ∈ p := by
    have h3 := (p.homogeneousCore (homogeneousSubmodule (Fin n) R)).isHomogeneous b (h1.ge hs)
    exact h1.le (decomposition.decompose'_apply s b ▸ h3)
  rw [← sum_homogeneousComponent s, map_sum]
  refine sum_mem fun b _ => ?_
  have h3 := homogeneousComponent_isHomogeneous b s
  have h4 := hG.symbol_commutator_mem hp (Φ.op_mem_orderLT i)
    (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT h3)) (by
      rw [← Φ.nf_X, Φ.symbol_nf (isHomogeneous_X R i)]
      exact hi) (by
      rw [Φ.symbol_nf h3]
      exact h2 b)
  rwa [← nf_coeffDer, Nat.add_sub_cancel_left, Φ.symbol_nf (Φ.isHomogeneous_coeffDer i h3)] at h4

end DifferentialFrame

end

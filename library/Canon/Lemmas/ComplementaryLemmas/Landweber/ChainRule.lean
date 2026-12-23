/-
The chain rule for power series in several variables.
-/
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# The chain rule for formal power series in several variables

The partial derivative of `f(a)` is the sum of the products `(∂ⱼ f)(a) · ∂ₖ aⱼ`.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.Landweber

variable {R σ τ : Type*} [CommRing R]

open scoped MvPowerSeries.WithPiTopology in
/-- The partial derivatives of power series are continuous. -/
theorem continuous_pderiv [TopologicalSpace R] [IsTopologicalRing R] (k : σ) :
    Continuous (pderiv R k : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  exact ((WithPiTopology.continuous_coeff R _).mul continuous_const).congr
    fun f ↦ (coeff_pderiv f d).symm

/-- The chain rule for a polynomial. -/
theorem pderiv_subst_coe [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (P : MvPolynomial σ R) (k : τ) :
    pderiv R k ((P : MvPowerSeries σ R).subst a) =
      ∑ j, (pderiv R j (P : MvPowerSeries σ R)).subst a * pderiv R k (a j) := by
  classical
  obtain ⟨s, hs, ha'⟩ : ∃ s : MvPowerSeries σ R →ₐ[R] MvPowerSeries τ R,
      (∀ f : MvPowerSeries σ R, f.subst a = s f) ∧ ∀ i, s (X i) = a i :=
    ⟨substAlgHom ha, fun f ↦ (substAlgHom_apply ha f).symm, substAlgHom_X ha⟩
  simp_rw [hs]
  induction P using MvPolynomial.induction_on with
  | C r =>
    have hr : s (C r) = C r := s.commutes r
    simp [hr]
  | add P Q hP hQ => simp [hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P i hP =>
    have hX (j : σ) : s (pderiv R j (X i : MvPowerSeries σ R)) = if j = i then 1 else 0 := by
      rw [pderiv_X, Pi.single_apply]
      split_ifs <;> simp_all
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, Derivation.leibniz, smul_eq_mul,
      map_add, ha', hP, hX, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_assoc]

open scoped MvPowerSeries.WithPiTopology in
/-- The chain rule for power series in several variables. -/
theorem pderiv_subst [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) (k : τ) :
    pderiv R k (f.subst a) = ∑ j, (pderiv R j f).subst a * pderiv R k (a j) := by
  let _ : UniformSpace R := ⊥
  have _ : DiscreteUniformity R := ⟨rfl⟩
  have hc (f : MvPowerSeries σ R → MvPowerSeries σ R) (hf : Continuous f) :
      Continuous fun p ↦ (f p).subst a := (continuous_subst ha).comp hf
  exact congrFun (DenseRange.equalizer WithPiTopology.denseRange_toMvPowerSeries
    ((continuous_pderiv k).comp (continuous_subst ha))
    (continuous_finsetSum _ fun j _ ↦ (hc _ (continuous_pderiv j)).mul continuous_const)
    (funext fun P ↦ pderiv_subst_coe ha P k)) f

end ComplementaryLemmas.Landweber

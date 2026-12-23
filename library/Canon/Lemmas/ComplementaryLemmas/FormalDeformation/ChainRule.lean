import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The chain rule for power series in several variables

The partial derivatives of `f(a)`, for a power series `f` in finitely many variables and power
series `a i` to be substituted for them.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- Substitution of series without constant term keeps the constant term. -/
theorem constantCoeff_subst_of_forall {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (h : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (f.subst a) = constantCoeff f := by
  have h1 := constantCoeff_subst_eq_zero ha h (f := f - C (constantCoeff f)) (by simp)
  rwa [← coe_substAlgHom ha, map_sub, map_sub, sub_eq_zero, coe_substAlgHom ha, subst_C,
    constantCoeff_C] at h1

open scoped WithPiTopology in
/-- Partial derivatives are continuous for the topology of coefficientwise convergence. -/
theorem continuous_pderiv [TopologicalSpace R] [ContinuousMul R] (i : σ) :
    Continuous (pderiv R i : MvPowerSeries σ R → MvPowerSeries σ R) :=
  continuous_pi fun d ↦ by
    change Continuous fun f : MvPowerSeries σ R ↦ coeff d (pderiv R i f)
    simp only [coeff_pderiv]
    exact (WithPiTopology.continuous_coeff R _).mul continuous_const

open scoped WithPiTopology in
/-- The chain rule. -/
theorem pderiv_subst [Fintype σ] {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) (k : τ) :
    pderiv R k (f.subst a) = ∑ j, (pderiv R j f).subst a * pderiv R k (a j) := by
  let _ : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  have hs := continuous_subst (R := R) ha
  refine congrFun (WithPiTopology.denseRange_toMvPowerSeries.equalizer
    ((continuous_pderiv k).comp hs) (continuous_finsetSum _ fun j _ ↦
      ((hs.comp (continuous_pderiv j)).mul continuous_const)) (funext fun P ↦ ?_)) f
  change pderiv R k ((P : MvPowerSeries σ R).subst a) =
    ∑ j, (pderiv R j (P : MvPowerSeries σ R)).subst a * pderiv R k (a j)
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C, subst_C, pderiv_C]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [pderiv_C, ← coe_substAlgHom ha, map_zero, zero_mul]
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, subst_add ha, map_add, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, subst_add ha, add_mul]
  | mul_X P i hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha, Derivation.leibniz, hP]
    have h1 (j : σ) : (pderiv R j ((P : MvPowerSeries σ R) * X i)).subst a * pderiv R k (a j) =
        (P : MvPowerSeries σ R).subst a * ((pderiv R j (X i)).subst a * pderiv R k (a j)) +
          a i * ((pderiv R j (P : MvPowerSeries σ R)).subst a * pderiv R k (a j)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, subst_add ha, subst_mul ha, subst_mul ha,
        subst_X ha]
      ring
    have h2 : ∑ j, (pderiv R j (X i)).subst a * pderiv R k (a j) = pderiv R k (a i) := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [pderiv_X_of_ne hj.symm, ← coe_substAlgHom ha, map_zero, zero_mul])
        fun h ↦ absurd (Finset.mem_univ i) h, pderiv_X_self, ← coe_substAlgHom ha, map_one, one_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h2, smul_eq_mul, smul_eq_mul]

/-- The chain rule for a power series in one variable. -/
theorem pderiv_powerSeries_subst {a : MvPowerSeries τ R} (ha : PowerSeries.HasSubst a)
    (g : PowerSeries R) (k : τ) :
    pderiv R k (g.subst a) = (PowerSeries.derivative R g).subst a * pderiv R k a :=
  (pderiv_subst ha.const g k).trans (Fintype.sum_unique _)

end ComplementaryLemmas.FormalGroup

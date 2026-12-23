/-
Macdonald polynomials are orthogonal to the lower monomials for the constant term.
-/
import Canon.Lemmas.DAHA.TypeA.ConstantTerm.Adjoint
import Canon.Lemmas.DAHA.TypeA.MacdonaldFamily

/-!
# Macdonald polynomials and the constant term

Let `δ` be a series for which the Macdonald operator is self-adjoint, and which is invariant under
`X ↦ X⁻¹` and the permutations of the variables.  Macdonald polynomials have different eigenvalues,
so they are orthogonal for the constant term of `f(X) g(X⁻¹) δ`.  By triangularity each of them is
orthogonal to the monomials below it.

## Main results

* `DAHA.TypeA.constantTerm_mul_invertVars_eq_zero`: eigenfunctions are orthogonal.
* `DAHA.TypeA.constantTerm_mul_mon_eq_zero`: the constant term of `P_μ X^(-ν) δ` for `ν < μ`.
-/

noncomputable section

open SymmetricFunction SkeinStructure.Macdonald

namespace DAHA.TypeA

variable {n : ℕ} {K : Type*} [Field K] {q v : Kˣ} {κ : MvPowerSeries (Fin 2) ℚ →+* K}
  {δ : MvPowerSeries (Fin 2) (Laurent ℚ n)}

/-- A symmetry of the density is one of the constant term. -/
theorem constantTerm_domCongr {φ : Exponent n ≃+ Exponent n} (h : (δ, δ) ∈ substitutionGraph φ 0)
    (f : Laurent K n) :
    constantTerm κ δ (AddMonoidAlgebra.domCongr K K φ f) = constantTerm κ δ f := by
  refine LinearMap.congr_fun
    (f := constantTerm κ δ ∘ₗ (AddMonoidAlgebra.domCongr K K φ).toLinearMap)
    (linearMap_ext_mon fun a => ?_) f
  have ha : AddMonoidAlgebra.domCongr K K φ (mon a : Laurent K n) = mon (φ a) := by simp [mon]
  have hb : seriesCoeff (-a) δ = seriesCoeff (φ (-a)) δ := by simpa using h (-a)
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ha, constantTerm_mon, constantTerm_mon, hb,
    map_neg]

/-- Symmetric eigenfunctions with different eigenvalues are orthogonal. -/
theorem constantTerm_mul_invertVars_eq_zero (hinv : (δ, δ) ∈ substitutionGraph (AddEquiv.neg _) 0)
    (hadj : ∀ f g : Laurent K n, (∀ i, simpleSwap i f = f) → (∀ i, simpleSwap i g = g) →
      constantTerm κ δ (macdonaldOperator n q v f * invertVars g) =
        constantTerm κ δ (macdonaldOperator n q v g * invertVars f))
    {f g : Laurent K n} (hf : ∀ i, simpleSwap i f = f) (hg : ∀ i, simpleSwap i g = g) {e e' : K}
    (hef : macdonaldOperator n q v f = e • f) (heg : macdonaldOperator n q v g = e' • g)
    (hne : e ≠ e') : constantTerm κ δ (f * invertVars g) = 0 := by
  have h := hadj f g hf hg
  have hs : constantTerm κ δ (g * invertVars f) = constantTerm κ δ (f * invertVars g) := by
    rw [← constantTerm_domCongr hinv, map_mul, mul_comm]
    exact congrArg (fun x => constantTerm κ δ (x * invertVars g)) (invertVars_invertVars f)
  rw [hef, heg, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hs, ← sub_eq_zero, ← sub_smul,
    smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)

/-- Exponents in one orbit pair equally with a symmetric polynomial. -/
theorem constantTerm_mul_mon_comp (hperm : ∀ σ : Equiv.Perm (Fin (n + 1)), (δ, δ) ∈
      substitutionGraph (AddEquiv.arrowCongr σ.symm (.refl ℤ)) 0)
    {P : Laurent K n} (hP : ∀ i, simpleSwap i P = P) (a : Exponent n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    constantTerm κ δ (P * mon (-(a ∘ σ))) = constantTerm κ δ (P * mon (-a)) := by
  rw [← constantTerm_domCongr (hperm σ) (P * mon (-a)), map_mul (AddMonoidAlgebra.domCongr K K _)]
  congr 2
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
    rw [AddMonoidAlgebra.coeff_domCongr]
    exact (coeff_comp_perm hP b σ.symm).symm
  · simp [mon]
    rfl

/-- **A Macdonald polynomial is orthogonal to the lower monomials.** -/
theorem constantTerm_mul_mon_eq_zero [CharZero K]
    (hinv : (δ, δ) ∈ substitutionGraph (AddEquiv.neg _) 0)
    (hperm : ∀ σ : Equiv.Perm (Fin (n + 1)), (δ, δ) ∈
      substitutionGraph (AddEquiv.arrowCongr σ.symm (.refl ℤ)) 0)
    (hadj : ∀ f g : Laurent K n, (∀ i, simpleSwap i f = f) → (∀ i, simpleSwap i g = g) →
      constantTerm κ δ (macdonaldOperator n q v f * invertVars g) =
        constantTerm κ δ (macdonaldOperator n q v g * invertVars f))
    (hex : ∀ ν : YoungDiagram, ν.colLen 0 ≤ n + 1 →
      ∃ Q : Laurent K n, IsMacdonaldPolynomial q v ν Q)
    {μ : YoungDiagram} {P : Laurent K n} (hP : IsMacdonaldPolynomial q v μ P) {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ n + 1) (hle : DominanceLE ν μ) (hne : ν ≠ μ) :
    constantTerm κ δ (P * mon (-partitionExponent n ν)) = 0 := by
  classical
  induction hr : rowPotential ν using Nat.strong_induction_on generalizing ν with
  | _ r ih =>
    obtain ⟨Q, hQ⟩ := hex ν hν
    have hev : macdonaldEigenvalue n q v μ ≠ macdonaldEigenvalue n q v ν := fun he =>
      hne (partitionExponent_injective hν hP.length_le (hP.generic ν hν
        (isDominated_of_dominanceLE (τ := 1) (fun _ => rfl) hν hP.length_le hle) he.symm))
    have h := constantTerm_mul_invertVars_eq_zero hinv hadj hP.symmetric hQ.symmetric hP.eigen
      hQ.eigen hev
    have hsum : invertVars Q = ∑ a ∈ Q.coeff.support, Q.coeff a • mon (-a) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single Q, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun a _ => by simp [invertVars, mon]
    have hterm : ∀ a ∈ Q.coeff.support, constantTerm κ δ (P * Q.coeff a • mon (-a)) =
        if ∃ σ : Equiv.Perm (Fin (n + 1)), a ∘ σ = partitionExponent n ν then
          constantTerm κ δ (P * mon (-partitionExponent n ν)) else 0 := fun a ha => by
      rw [mul_smul_comm, map_smul]
      split_ifs with hσ
      · obtain ⟨σ, hσ⟩ := hσ
        rw [← coeff_comp_perm hQ.symmetric a σ, ← constantTerm_mul_mon_comp hperm hP.symmetric a σ,
          hσ, hQ.monic, one_smul]
      · have ha' := Finsupp.mem_support_iff.1 ha
        obtain ⟨τ, σ, hl, hτ, -⟩ := exists_partitionExponent_eq_comp (hQ.triangular a ha').1
        have hτν : DominanceLE τ ν := dominanceLE_of_isDominated hl hν
          (hQ.triangular _ (by rwa [hτ, coeff_comp_perm hQ.symmetric])).2
        have hlt : rowPotential τ < rowPotential ν := lt_of_not_ge fun h =>
          hσ ⟨σ, by rw [← hτ, (rowPotential_le hτν).2 h]⟩
        rw [← constantTerm_mul_mon_comp hperm hP.symmetric a σ, ← hτ,
          ih _ (hr ▸ hlt) hl (dominanceLE_trans hτν hle)
            (fun e => absurd (rowPotential_le hle).1 (not_le.2 (e ▸ hlt))) rfl, smul_zero]
    rw [hsum, Finset.mul_sum, map_sum, Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_zero] at h
    refine h.resolve_left (Finset.card_ne_zero_of_mem (a := partitionExponent n ν) ?_)
    exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by simp [hQ.monic]), 1, rfl⟩

end DAHA.TypeA

end

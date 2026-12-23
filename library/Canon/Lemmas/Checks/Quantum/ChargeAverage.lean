/-
The terms of a Hamiltonian may be averaged over the rotations by the charge.
-/
import Canon.Lemmas.LatticeDynamics.EvolutionComparison
import Canon.Lemmas.LatticeDynamics.Generator
import Canon.Lemmas.LatticeDynamics.LimitDynamics
import Canon.Lemmas.Quantum.HallConductance.TorusModel

/-!
# Averaging the terms of a Hamiltonian over the rotations by the charge

A Hamiltonian of lattice fermions that conserves the total charge `Q` is a sum of terms that
conserve it one by one: replace a term `Φ` by its average `(1/2π) ∫ e^{iθQ} Φ e^{-iθQ} dθ`, which
has the same sites and no larger norm, and equals `Φ` if `Φ` conserves the charge already.

* `Checks.Quantum.isChargeConservingTerm_iff_commute_charge`: the terms as those that commute with
  the total charge.
* `Checks.Quantum.isChargeConservingTerm_chargeAverage`: the average of a term.
* `Checks.Quantum.exists_isChargeConservingTerm`: the Hamiltonian as a sum of such terms.

Hastings and Michalakis, pp. 2, 3.
-/

open Finset MeasureTheory LatticeDynamics Quantum.Fermion Quantum.HallTorus

namespace Checks.Quantum

section Average

variable {A : Type*} [CStarAlgebra A] {Q : A}

/-- The average `(1/2π) ∫ e^{iθQ} a e^{-iθQ} dθ` of an element over a period of the rotations by a
charge `Q`. -/
noncomputable def chargeAverage (Q a : A) : A :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, NormedSpace.exp ((Complex.I * (θ : ℂ)) • Q) * a *
    NormedSpace.exp (-((Complex.I * (θ : ℂ)) • Q))

/-- The average is the evolution with an integrable weight. -/
theorem exists_weight_chargeAverage :
    ∃ W : ℝ → ℝ, Integrable W ∧ ∀ Q a : A, chargeAverage Q a = smearedEvolution W Q a := by
  refine ⟨Set.indicator (Set.Ioc 0 (2 * Real.pi)) fun _ => (2 * Real.pi)⁻¹,
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne),
    fun Q a => ?_⟩
  rw [chargeAverage, smearedEvolution, intervalIntegral.integral_of_le (by positivity),
    ← integral_smul, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  by_cases h : θ ∈ Set.Ioc 0 (2 * Real.pi) <;> simp [h, heisenberg]

/-- The average commutes with the charge if the charge has integer values. -/
theorem commute_chargeAverage (hQ : IsSelfAdjoint Q)
    (hone : NormedSpace.exp ((2 * Real.pi * Complex.I) • Q) = 1) (a : A) :
    Commute Q (chargeAverage Q a) := by
  have hcont : Continuous fun θ => heisenberg Q θ a :=
    continuous_heisenberg continuous_const continuous_id continuous_const
  let D : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A Q - (ContinuousLinearMap.mul ℂ A).flip Q
  have hper : heisenberg Q (2 * Real.pi) a = a := by
    have h : star (expPropagator Q (2 * Real.pi)) = 1 := by
      rw [star_expPropagator hQ, ← hone]
      push_cast
      rw [mul_comm]
    rw [heisenberg_eq_conj hQ, h, ← star_star (expPropagator Q (2 * Real.pi)), h]
    simp
  have hd : ∀ θ, HasDerivAt (fun θ => heisenberg Q θ a) (Complex.I • D (heisenberg Q θ a)) θ := by
    intro θ
    refine (hasDerivAt_heisenberg_const hQ a θ).congr_deriv ?_
    have : heisenberg Q θ (Complex.I • (Q * a - a * Q)) =
        Complex.I • heisenberg Q θ (Q * a - a * Q) := by simp [heisenberg]
    rw [this, heisenberg_commutator]
    rfl
  have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.I • D (heisenberg Q θ a) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (((D.continuous.comp hcont).const_smul Complex.I).intervalIntegrable _ _), hper,
      heisenberg_zero_time, sub_self]
  rw [intervalIntegral.integral_smul, D.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _),
    smul_eq_zero_iff_right Complex.I_ne_zero] at hint
  have h : D (chargeAverage Q a) = 0 := by
    rw [chargeAverage, D.map_smul_of_tower]
    exact smul_eq_zero_of_right _ hint
  exact sub_eq_zero.1 h

/-- The average does not increase the norm. -/
theorem norm_chargeAverage_le (hQ : IsSelfAdjoint Q) (a : A) : ‖chargeAverage Q a‖ ≤ ‖a‖ := by
  rw [chargeAverage, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀
    (by positivity)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    fun θ _ => norm_heisenberg_le hQ θ a).trans_eq ?_
  rw [sub_zero, abs_of_nonneg (by positivity), mul_comm]

/-- An element that commutes with the charge is its own average. -/
theorem chargeAverage_eq_self {a : A} (h : Commute Q a) : chargeAverage Q a = a := by
  have hc : ∀ θ : ℝ, heisenberg Q θ a = a := fun θ => by
    rw [← zero_add Q, heisenberg_add_of_commute (Commute.zero_left _) h]
    simp [heisenberg]
  have h2 : (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, heisenberg Q θ a = a := by
    simp only [hc, intervalIntegral.integral_const, sub_zero]
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  exact h2

/-- A part of the charge that commutes with the rest and with the element does not matter. -/
theorem chargeAverage_add {R a : A} (h : Commute Q R) (ha : Commute R a) :
    chargeAverage (Q + R) a = chargeAverage Q a := by
  have h2 : ∀ θ : ℝ, heisenberg (Q + R) θ a = heisenberg Q θ a := heisenberg_add_of_commute h ha
  simp only [heisenberg] at h2
  simp only [chargeAverage, h2]

end Average

variable {L m : ℕ}

/-- A term that conserves the charge is a self-adjoint element of the algebra of its sites that
commutes with the charge of the whole torus. -/
theorem isChargeConservingTerm_iff_commute_charge {X : Finset (Fin 2 → ZMod L)}
    {a : Observable L m} : IsChargeConservingTerm X a ↔
      IsSelfAdjoint a ∧ a ∈ operatorsOn (siteModes X) ∧ Commute (charge univ) a :=
  and_congr_right fun _ => and_congr_right commute_charge_iff

/-- **Conserving the charge term by term.** The average over the rotations by the total charge turns
a self-adjoint element of the algebra of the sites `X` into a term that conserves the charge. -/
theorem isChargeConservingTerm_chargeAverage {X : Finset (Fin 2 → ZMod L)} {a : Observable L m}
    (ha : IsSelfAdjoint a) (hX : a ∈ operatorsOn (siteModes X)) :
    IsChargeConservingTerm X (chargeAverage (charge univ) a) := by
  obtain ⟨W, hW, h⟩ := exists_weight_chargeAverage (A := Observable L m)
  set Y : Finset (Mode L m) := siteModes X
  have hsum : charge Y + charge (univ \ Y) = charge univ := by
    rw [add_comm]
    exact sum_sdiff (subset_univ Y)
  have hmem : chargeAverage (charge univ) a ∈ operatorsOn Y := by
    rw [← hsum, chargeAverage_add (commute_charge_of_disjoint sdiff_disjoint
      (charge_mem_operatorsOn Y)).symm (commute_charge_of_disjoint sdiff_disjoint hX), h]
    exact smearedEvolution_mem
      (Subalgebra.toSubmodule (operatorsOn Y).toSubalgebra).closed_of_finiteDimensional hW
      (isSelfAdjoint_charge _) (charge_mem_operatorsOn _) hX
  refine ⟨?_, hmem, (commute_charge_iff hmem).2
    (commute_chargeAverage (isSelfAdjoint_charge _) (exp_two_pi_I_smul_charge _) a)⟩
  rw [h]
  exact isSelfAdjoint_smearedEvolution W (isSelfAdjoint_charge _) ha

/-- **The terms may be taken to conserve the charge.** A Hamiltonian that commutes with the total
charge and is a sum of self-adjoint elements of the algebras of the sets of sites is a sum of terms
that conserve the charge, at the same sets of sites and with no larger norms. -/
theorem exists_isChargeConservingTerm [NeZero L] (Φ : Finset (Fin 2 → ZMod L) → Observable L m)
    (hsa : ∀ Z, IsSelfAdjoint (Φ Z)) (hmem : ∀ Z, Φ Z ∈ operatorsOn (siteModes Z))
    (hQ : Commute (charge univ) (∑ Z, Φ Z)) :
    ∃ Φ' : Finset (Fin 2 → ZMod L) → Observable L m, (∀ Z, IsChargeConservingTerm Z (Φ' Z)) ∧
      (∀ Z, ‖Φ' Z‖ ≤ ‖Φ Z‖) ∧ ∑ Z, Φ' Z = ∑ Z, Φ Z := by
  refine ⟨fun Z => chargeAverage (charge univ) (Φ Z),
    fun Z => isChargeConservingTerm_chargeAverage (hsa Z) (hmem Z),
    fun Z => norm_chargeAverage_le (isSelfAdjoint_charge _) _, ?_⟩
  obtain ⟨W, hW, h⟩ := exists_weight_chargeAverage (A := Observable L m)
  simp only [h]
  rw [← smearedEvolution_sum _ hW (isSelfAdjoint_charge _), ← h, chargeAverage_eq_self hQ]

end Checks.Quantum

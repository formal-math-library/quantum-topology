/-
The roots of `q` and `t` as variables of a field of rational functions.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Generic parameters are independent

For `r`, `v` the two variables of the field of rational functions over `ℚ`, the Laurent monomials
in `r` and `v`, and those in `q = r²` and `v`, are independent, and inverting both variables is an
automorphism of the field.

## Main results

* `DAHA.TypeA.independentParameters_variables`: the variables are independent parameters.
* `DAHA.TypeA.independentParameters_sq_variables`: so are `r²` and `v`.
* `DAHA.TypeA.exists_ringEquiv_inv_variables`: the automorphism inverting the variables.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

variable {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
include hr hv

/-- A rational combination of Laurent monomials in the variables vanishes only if all its
coefficients do. -/
theorem eq_zero_of_sum_variables_eq_zero {ι : Type*} {s : Finset ι} {E : ι → ℤ × ℤ}
    (hE : Set.InjOn E s) {c : ι → ℚ}
    (h : ∑ i ∈ s, (c i : FractionRing (MvPolynomial (Fin 2) ℚ)) *
      ((r ^ (E i).1 * v ^ (E i).2 : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
        FractionRing (MvPolynomial (Fin 2) ℚ)) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i ∈ s, 0 ≤ (E i).1 + M ∧ 0 ≤ (E i).2 + M :=
    ⟨s.sup fun i => (E i).1.natAbs + (E i).2.natAbs, fun i hi => by
      have := Finset.le_sup (f := fun i => (E i).1.natAbs + (E i).2.natAbs) hi
      omega⟩
  set d : ι → Fin 2 →₀ ℕ := fun i =>
    Finsupp.single 0 ((E i).1 + M).toNat + Finsupp.single 1 ((E i).2 + M).toNat
  have hd : ∀ i ∈ s, ∀ j ∈ s, d i = d j → i = j := fun i hi j hj hij => by
    have h0 := congrArg (fun f => f 0) hij
    have h1 := congrArg (fun f => f 1) hij
    simp [d] at h0 h1
    have := hM i hi
    have := hM j hj
    exact hE hi hj (Prod.ext (by omega) (by omega))
  have hP : ∑ i ∈ s, monomial (d i) (c i) = 0 := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 2) ℚ)) ?_
    rw [map_zero, map_sum, ← mul_zero ((r ^ (M : ℤ) * v ^ (M : ℤ) :
      (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)), ← h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ha := Int.toNat_of_nonneg (hM i hi).1
    have hb := Int.toNat_of_nonneg (hM i hi).2
    have hC : algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (C (c i)) = (c i : FractionRing (MvPolynomial (Fin 2) ℚ)) :=
      eq_ratCast ((algebraMap (MvPolynomial (Fin 2) ℚ) _).comp C) (c i)
    rw [mul_left_comm, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      add_comm (M : ℤ), add_comm (M : ℤ), ← ha, ← hb, zpow_natCast, zpow_natCast, monomial_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, map_mul, map_mul, hC]
    simp [d, hr, hv]
  intro i hi
  have h' := congrArg (coeff (d i)) hP
  rwa [coeff_sum, Finset.sum_eq_single i (fun j hj hne => by
    rw [coeff_monomial, if_neg fun he => hne (hd j hj i hi he)]) (fun hne => absurd hi hne),
    coeff_monomial, if_pos rfl, coeff_zero] at h'

/-- The variables are independent parameters. -/
theorem independentParameters_variables : IndependentParameters r v := by
  refine linearIndependent_iff'.2 fun s g h i hi => ?_
  have h' := eq_zero_of_sum_variables_eq_zero hr hv (E := id) (Set.injOn_id _)
    (c := fun p => (g p : ℚ)) (s := s) (by simpa [zsmul_eq_mul] using h) i hi
  exact_mod_cast h'

/-- The square of the first variable and the second variable are independent parameters. -/
theorem independentParameters_sq_variables : IndependentParameters (r ^ 2) v := by
  have h := (independentParameters_variables hr hv).comp (fun p : ℤ × ℤ => (2 * p.1, p.2))
    fun p p' hp => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
      exact Prod.ext (by simpa using h1) h2
  show LinearIndependent ℤ _
  convert h using 1
  funext p
  simp [zpow_mul, pow_two]

/-- An automorphism of the field inverts both variables. -/
theorem exists_ringEquiv_inv_variables :
    ∃ σ : FractionRing (MvPolynomial (Fin 2) ℚ) ≃+* FractionRing (MvPolynomial (Fin 2) ℚ),
      σ r = (r : FractionRing (MvPolynomial (Fin 2) ℚ))⁻¹ ∧
        σ v = (v : FractionRing (MvPolynomial (Fin 2) ℚ))⁻¹ := by
  classical
  set φ : MvPolynomial (Fin 2) ℚ →+* FractionRing (MvPolynomial (Fin 2) ℚ) :=
    eval₂Hom ((algebraMap (MvPolynomial (Fin 2) ℚ) _).comp C)
      ![(r : FractionRing (MvPolynomial (Fin 2) ℚ))⁻¹,
      (v : FractionRing (MvPolynomial (Fin 2) ℚ))⁻¹]
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun p hp => by
    ext d
    rw [coeff_zero]
    by_contra hd
    refine hd (eq_zero_of_sum_variables_eq_zero hr hv
      (E := fun d : Fin 2 →₀ ℕ => (-(d 0 : ℤ), -(d 1 : ℤ))) (s := p.support)
      (c := fun d => coeff d p) (fun a _ b _ hab => ?_) ?_ d (mem_support_iff.2 hd))
    · obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hab
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · rw [← hp]
      simp only [φ, coe_eval₂Hom, eval₂_eq']
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Fin.prod_univ_two, inv_pow,
        eq_ratCast ((algebraMap (MvPolynomial (Fin 2) ℚ)
          (FractionRing (MvPolynomial (Fin 2) ℚ))).comp C) (coeff a p)]
  set g := IsFractionRing.lift (K := FractionRing (MvPolynomial (Fin 2) ℚ)) hφ with hg
  have hgr : g r = (r : FractionRing (MvPolynomial (Fin 2) ℚ))⁻¹ := by
    rw [hg]
    nth_rw 1 [hr]
    rw [IsFractionRing.lift_algebraMap]
    simp [φ]
  have hgv : g v = (v : FractionRing (MvPolynomial (Fin 2) ℚ))⁻¹ := by
    rw [hg]
    nth_rw 1 [hv]
    rw [IsFractionRing.lift_algebraMap]
    simp [φ]
  have hgg : g.comp g = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        (((g.comp g).comp (algebraMap _ _)).comp C)
        (((RingHom.id _).comp (algebraMap _ _)).comp C)) c
    · fin_cases i <;> simp [← hr, ← hv, hgr, hgv]
  exact ⟨RingEquiv.ofRingHom g g hgg hgg, hgr, hgv⟩

end DAHA.TypeA

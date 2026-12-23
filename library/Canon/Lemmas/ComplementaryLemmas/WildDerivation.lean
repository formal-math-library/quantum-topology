/-
A derivation of the Laurent series that is not continuous.
-/
import Canon.Lemmas.MainEquivalence.Connected.FieldDerivation
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Derivations of the Laurent series that are not multiples of `d/dt`

The power series `∑ t ^ (n !)` satisfies no polynomial equation over the polynomials in `t`
(`eval₂_lacunary_ne_zero`).  So in characteristic zero the Laurent series have a derivation that
kills `t` and is not zero (`exists_derivation`).  In particular the derivations of the Laurent
series are not the multiples of one derivation (`not_exists_coordinate`): this holds for the
continuous derivations only.
-/

noncomputable section

open Polynomial
open scoped Nat

namespace ComplementaryLemmas.WildDerivation

variable (k : Type*) [Field k]

/-- The power series `∑ t ^ (n !)`. -/
def lacunary : PowerSeries k :=
  open Classical in PowerSeries.mk fun m => if ∃ n, m = n ! then 1 else 0

/-- The partial sum up to degree `n !`. -/
def partialSum (n : ℕ) : k[X] := PowerSeries.trunc (n ! + 1) (lacunary k)

/-- The degree of the partial sum. -/
theorem natDegree_partialSum (n : ℕ) : (partialSum k n).natDegree = n ! := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ _)
  · rw [partialSum, PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_self _), lacunary,
      PowerSeries.coeff_mk, if_pos ⟨n, rfl⟩]
    exact one_ne_zero

/-- The partial sum agrees with the series up to the degree of the next term. -/
theorem X_pow_dvd_sub (n : ℕ) :
    (PowerSeries.X : PowerSeries k) ^ (n + 1)! ∣ (partialSum k n : PowerSeries k) - lacunary k := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, Polynomial.coeff_coe, partialSum, PowerSeries.coeff_trunc]
  split_ifs with h
  · exact sub_self _
  · rw [lacunary, PowerSeries.coeff_mk, if_neg, sub_zero]
    rintro ⟨l, rfl⟩
    have h1 : n ! < l ! := by lia
    have h2 : n < l := by
      by_contra! h3
      exact h1.not_ge (Nat.factorial_le h3)
    exact hm.not_ge (Nat.factorial_le h2)

/-- The degree of a polynomial in the partial sum. -/
theorem natDegree_eval_partialSum_le (P : k[X][X]) (n : ℕ) :
    (P.eval (partialSum k n)).natDegree ≤
      ∑ i ∈ P.support, (P.coeff i).natDegree + P.natDegree * n ! := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact Finset.single_le_sum (f := fun i => (P.coeff i).natDegree) (fun _ _ => Nat.zero_le _) hi
  · refine Polynomial.natDegree_pow_le.trans ?_
    rw [natDegree_partialSum]
    exact Nat.mul_le_mul_right _ (Polynomial.le_natDegree_of_mem_supp i hi)

/-- **The lacunary series is transcendental over the polynomials in `t`.** -/
theorem eval₂_lacunary_ne_zero {P : k[X][X]} (hP : P ≠ 0) :
    P.eval₂ Polynomial.coeToPowerSeries.ringHom (lacunary k) ≠ 0 := by
  intro h
  set A := ∑ i ∈ P.support, (P.coeff i).natDegree
  have h1 (n : ℕ) (hn : A + P.natDegree ≤ n) : P.eval (partialSum k n) = 0 := by
    have h2 : (PowerSeries.X : PowerSeries k) ^ (n + 1)! ∣
        ((P.eval (partialSum k n) : k[X]) : PowerSeries k) := by
      have h3 := Polynomial.sub_dvd_eval_sub (partialSum k n : PowerSeries k) (lacunary k)
        (P.map Polynomial.coeToPowerSeries.ringHom)
      rw [Polynomial.eval_map, Polynomial.eval_map, h, sub_zero] at h3
      exact ((X_pow_dvd_sub k n).trans h3).trans (dvd_of_eq
        (Polynomial.eval₂_at_apply (Polynomial.coeToPowerSeries.ringHom (R := k)) (partialSum k n)))
    rw [PowerSeries.X_pow_dvd_iff] at h2
    ext m
    rcases lt_or_ge m (n + 1)! with hm | hm
    · simpa using h2 m hm
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_eval_partialSum_le k P n).trans_lt (lt_of_lt_of_le ?_ hm))
      rw [Nat.factorial_succ]
      have h4 := Nat.factorial_pos n
      have h5 : A ≤ A * n ! := Nat.le_mul_of_pos_right _ h4
      have h6 : (A + P.natDegree) * n ! < (n + 1) * n ! :=
        Nat.mul_lt_mul_of_pos_right (by lia) h4
      rw [add_mul] at h6
      exact (add_le_add_left h5 _).trans_lt h6
  let f (n : ℕ) : k[X] := partialSum k (n + (A + P.natDegree + 1))
  have hf : Function.Injective f := fun m n hmn => by
    have h8 : (m + (A + P.natDegree + 1))! = (n + (A + P.natDegree + 1))! := by
      rw [← natDegree_partialSum k, ← natDegree_partialSum k]
      exact congr_arg Polynomial.natDegree hmn
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact absurd h8 ((Nat.factorial_lt (by lia)).2 (by lia)).ne
    · rfl
    · exact absurd h8 ((Nat.factorial_lt (by lia)).2 (by lia)).ne'
  exact Set.infinite_of_injective_forall_mem hf (s := {x | P.IsRoot x})
    (fun n => h1 (n + (A + P.natDegree + 1)) (by lia)) (Polynomial.finite_setOfPred_isRoot hP)

open scoped LaurentSeries

/-- The polynomials in `t` and the lacunary series, as Laurent series. -/
def evalLacunary : k[X][X] →ₐ[k] k⸨X⸩ where
  __ := (HahnSeries.ofPowerSeries ℤ k).comp
    (Polynomial.eval₂RingHom Polynomial.coeToPowerSeries.ringHom (lacunary k))
  commutes' a := by
    change HahnSeries.ofPowerSeries ℤ k (Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
      (lacunary k) (Polynomial.C (Polynomial.C a))) = algebraMap k k⸨X⸩ a
    rw [Polynomial.eval₂_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
    exact congr_arg _ (Polynomial.coe_C a)

/-- The polynomials in `t` as Laurent series. -/
theorem evalLacunary_C (p : k[X]) :
    evalLacunary k (Polynomial.C p) = HahnSeries.ofPowerSeries ℤ k p :=
  congr_arg (HahnSeries.ofPowerSeries ℤ k) (Polynomial.eval₂_C _ _)

/-- The variable goes to the lacunary series. -/
theorem evalLacunary_X :
    evalLacunary k Polynomial.X = HahnSeries.ofPowerSeries ℤ k (lacunary k) :=
  congr_arg (HahnSeries.ofPowerSeries ℤ k) (Polynomial.eval₂_X _ _)

/-- The variable `t` and the lacunary series are algebraically independent. -/
theorem evalLacunary_injective : Function.Injective (evalLacunary k) := by
  refine (injective_iff_map_eq_zero _).2 fun P h => ?_
  by_contra hP
  exact eval₂_lacunary_ne_zero k hP (HahnSeries.ofPowerSeries_injective
    (h.trans (map_zero (HahnSeries.ofPowerSeries ℤ k)).symm))

/-- **The Laurent series have a derivation that kills `t` and is not zero.** -/
theorem exists_derivation [CharZero k] :
    ∃ D : @Derivation k k⸨X⸩ k⸨X⸩ _ _ _ _ _ Algebra.toModule,
      D (HahnSeries.single 1 1) = 0 ∧ D (HahnSeries.ofPowerSeries ℤ k (lacunary k)) = 1 := by
  let _ : Module k k⸨X⸩ := Algebra.toModule
  let δ : k[X][X] →ₗ[k] k⸨X⸩ :=
    { toFun P := evalLacunary k (Polynomial.derivative P)
      map_add' P Q := by rw [map_add, map_add]
      map_smul' c P := by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, ← (evalLacunary k).commutes,
          ← map_mul, Polynomial.derivative_mul,
          show algebraMap k k[X][X] c = Polynomial.C (Polynomial.C c) from rfl,
          Polynomial.derivative_C, zero_mul, zero_add] }
  obtain ⟨D, hD⟩ := exists_derivation_of_ker (f := evalLacunary k) (δ := δ) (fun P Q => by
    change evalLacunary k (Polynomial.derivative (P * Q)) =
      evalLacunary k P * evalLacunary k (Polynomial.derivative Q) +
        evalLacunary k Q * evalLacunary k (Polynomial.derivative P)
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul]
    ring) (fun a ha => by
      rw [(evalLacunary_injective k) (ha.trans (map_zero _).symm), map_zero])
  refine ⟨D, ?_, ?_⟩
  · have h := hD (Polynomial.C Polynomial.X)
    rw [evalLacunary_C, Polynomial.coe_X, HahnSeries.ofPowerSeries_X] at h
    refine h.trans ?_
    change evalLacunary k (Polynomial.derivative (Polynomial.C Polynomial.X)) = 0
    rw [Polynomial.derivative_C, map_zero]
  · have h := hD Polynomial.X
    rw [evalLacunary_X] at h
    refine h.trans ?_
    change evalLacunary k (Polynomial.derivative Polynomial.X) = 1
    rw [Polynomial.derivative_X, map_one]

/-- The derivations of the Laurent series are not the multiples of one derivation. -/
theorem not_exists_coordinate [CharZero k] :
    ¬ ∃ (s : k⸨X⸩) (D : @Derivation k k⸨X⸩ k⸨X⸩ _ _ _ _ _ Algebra.toModule),
      ∀ E : @Derivation k k⸨X⸩ k⸨X⸩ _ _ _ _ _ Algebra.toModule, ∀ f, E f = E s * D f := by
  rintro ⟨s, D, h⟩
  obtain ⟨E, h0, h1⟩ := exists_derivation k
  have h2 : LaurentSeries.derivationT k k (HahnSeries.single 1 1) = 1 := by
    simp
  have h3 : D (HahnSeries.single 1 1) ≠ 0 := fun h3 => by
    rw [h, h3, mul_zero] at h2
    exact zero_ne_one h2
  rw [h, mul_eq_zero, or_iff_left h3] at h0
  rw [h, h0, zero_mul] at h1
  exact zero_ne_one h1

end ComplementaryLemmas.WildDerivation

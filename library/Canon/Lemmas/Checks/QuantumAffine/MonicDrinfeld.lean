/-
Drinfeld polynomials of the quantum loop algebra as monic polynomials in the inverse variable.
-/
import Canon.Lemmas.Checks.QuantumAffine.LWeight

/-!
# Monic Drinfeld polynomials

Gautam and Toledano Laredo take the Drinfeld polynomials of a module over the quantum loop algebra
monic, in the variable `z = 1 / u`: the series `∑ φ^+_{i,n} z ^ (-n)` and `∑ φ^-_{i,-n} z ^ n` act
on the highest vector as the expansions of `q_i ^ (-deg Q) Q (q_i² z) / Q z` at `z = ∞` and at
`z = 0`.  The roots `a` of `Q` are those of the polynomial `∏ (1 - a q_i⁻¹ u)` of Frenkel and
Reshetikhin.

## Main definitions

* `Checks.QuantumAffine.monicFunction`: the rational function of `z`.

## Main results

* `Checks.QuantumAffine.isHighestLWeightVector_roots_iff`: the two normalisations agree.
-/

open Polynomial QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
  Checks.RationalFunction

open scoped LaurentSeries

namespace Checks.QuantumAffine

/-- A product of linear factors, reversed. -/
theorem reverse_prod_linear {s : Multiset ℂ} {f g : ℂ → ℂ} (hf : ∀ a ∈ s, f a ≠ 0) :
    ((s.map fun a => Polynomial.C (f a) * X + Polynomial.C (g a)).prod).reverse =
      (s.map fun a => Polynomial.C (g a) * X + Polynomial.C (f a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : ℂ)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain,
      ih fun b hb => hf b (Multiset.mem_cons_of_mem hb), Multiset.map_cons, Multiset.prod_cons,
      reverse_add_C, reverse_mul_X, reverse_C,
      natDegree_C_mul_X _ (hf a (Multiset.mem_cons_self a s)), pow_one, add_comm]

section Vector

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q) in
/-- The rational function `q_i ^ (-deg Q) * Q (q_i² z) / Q z` of Gautam and Toledano Laredo. -/
noncomputable def monicFunction (i : I) (Q : ℂ[X]) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) ^ Q.natDegree : ℂ) *
      Q.comp (Polynomial.C ((qPow C q i : ℂ) ^ 2) * X)) /
    algebraMap ℂ[X] (RatFunc ℂ) Q

/-- **The monic Drinfeld polynomials.**  The polynomials `∏ (1 - a q_i⁻¹ u)` belong to a highest
ℓ-weight vector exactly when the series of its eigenvalues are the expansions of
`q_i ^ (-deg Q_i) Q_i (q_i² z) / Q_i z` at `z = ∞` and at `z = 0`, where `z = 1 / u` and `Q_i` is
the monic polynomial with the roots `a`. -/
theorem isHighestLWeightVector_roots_iff {s : I → Multiset ℂ} (hs : ∀ i, 0 ∉ s i) {v : V} :
    IsHighestLWeightVector C q V
        (fun i => ((s i).map fun a => 1 - Polynomial.C (a / (q : ℂ) ^ C.d i) * X).prod) v ↔
      ∃ Φ : ℤˣ → I → ℤ → ℂ, IsHighestLWeightVectorOf C q V Φ v ∧ ∀ i,
        ((PowerSeries.mk fun n => Φ 1 i n : PowerSeries ℂ) : ℂ⸨X⸩) =
          atInfinity ℂ (monicFunction C q i ((s i).map fun a => X - Polynomial.C a).prod) ∧
        ((PowerSeries.mk fun n => Φ (-1) i (-n) : PowerSeries ℂ) : ℂ⸨X⸩) =
          (monicFunction C q i ((s i).map fun a => X - Polynomial.C a).prod : ℂ⸨X⸩) := by
  have h0 (i : I) : (((s i).map fun a => 1 - Polynomial.C (a / (q : ℂ) ^ C.d i) * X).prod).coeff 0 =
      1 := by
    rw [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
    simp
  rw [isHighestLWeightVector_iff, and_iff_right h0]
  refine exists_congr fun Φ => and_congr_right fun _ => forall_congr' fun i => ?_
  set r : ℂˣ := qPow C q i
  have hr : (q : ℂ) ^ C.d i = r := (Units.val_pow_eq_pow_val q _).symm
  have hs0 : ∀ a ∈ s i, a ≠ 0 := fun a ha h => hs i (h ▸ ha)
  have hmul (b : ℂ) (f : ℂ → ℂ[X]) : Polynomial.C (b ^ (s i).card) * ((s i).map f).prod =
      ((s i).map fun a => Polynomial.C b * f a).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, C_pow]
  set P : ℂ[X] := ((s i).map fun a => 1 - Polynomial.C (a / (q : ℂ) ^ C.d i) * X).prod with hP
  set Q : ℂ[X] := ((s i).map fun a => X - Polynomial.C a).prod with hQ
  have hP1 : P.comp (Polynomial.C (r : ℂ) * X) =
      ((s i).map fun a => Polynomial.C (-a) * X + Polynomial.C 1).prod := by
    rw [hP, multiset_prod_comp, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp, hr]
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ r.ne_zero, C_neg, C_1]
    ring
  have hQ1 : Q = ((s i).map fun a => Polynomial.C 1 * X + Polynomial.C (-a)).prod := by
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    rw [C_1, one_mul, C_neg, sub_eq_add_neg]
  have hQ0 : Q ≠ 0 := (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  have hQd : Q.natDegree = (s i).card := natDegree_multiset_prod_X_sub_C_eq_card _
  have hPQ : P.comp (Polynomial.C (r : ℂ) * X) = Q.reverse := by
    rw [hP1, hQ1, reverse_prod_linear fun _ _ => one_ne_zero]
  have hQP : (P.comp (Polynomial.C (r : ℂ) * X)).reverse = Q := by
    rw [hP1, hQ1, reverse_prod_linear fun a ha => neg_ne_zero.2 (hs0 a ha)]
  have hPd : P.natDegree = (s i).card := by
    rw [← hQd, ← natDegree_comp_C_mul_X r P]
    refine le_antisymm (hPQ ▸ reverse_natDegree_le Q) ?_
    conv_lhs => rw [← hQP]
    exact reverse_natDegree_le _
  have hP2 : Polynomial.C ((r : ℂ) ^ P.natDegree) * P.comp (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * X) =
      ((s i).map fun a => Polynomial.C (-(a / (r : ℂ))) * X + Polynomial.C (r : ℂ)).prod := by
    rw [hPd, hP, multiset_prod_comp, Multiset.map_map, hmul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp, hr]
    rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, Units.val_inv_eq_inv_val,
      mul_assoc, mul_comm (a / (r : ℂ)), ← mul_assoc, mul_inv_cancel₀ r.ne_zero, one_mul, C_neg]
    ring
  have hN : Polynomial.C (((r⁻¹ : ℂˣ) : ℂ) ^ Q.natDegree) *
      Q.comp (Polynomial.C ((r : ℂ) ^ 2) * X) =
        ((s i).map fun a => Polynomial.C (r : ℂ) * X + Polynomial.C (-(a / (r : ℂ)))).prod := by
    rw [hQd, hQ, multiset_prod_comp, Multiset.map_map, hmul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp_apply, sub_comp, C_comp, X_comp]
    rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, Units.val_inv_eq_inv_val, pow_two, ← mul_assoc,
      inv_mul_cancel₀ r.ne_zero, one_mul, inv_mul_eq_div, C_neg, sub_eq_add_neg]
  have hNd : (Polynomial.C (((r⁻¹ : ℂˣ) : ℂ) ^ Q.natDegree) *
      Q.comp (Polynomial.C ((r : ℂ) ^ 2) * X)).natDegree = Q.natDegree := by
    rw [natDegree_C_mul (pow_ne_zero _ (Units.ne_zero _)), ← Units.val_pow_eq_pow_val,
      natDegree_comp_C_mul_X]
  have hP3 : Polynomial.C ((r : ℂ) ^ P.natDegree) *
      (P.comp (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * X)).reverse =
        ((s i).map fun a => Polynomial.C (r : ℂ) * X + Polynomial.C (-(a / (r : ℂ)))).prod := by
    rw [← reverse_C, ← reverse_mul_of_domain, hP2, reverse_prod_linear fun a ha =>
      neg_ne_zero.2 (div_ne_zero (hs0 a ha) r.ne_zero)]
  rw [coe_eq_lWeightFunction_iff _ (h0 i), coe_eq_atInfinity_lWeightFunction_iff _ (h0 i),
    monicFunction, coe_eq_atInfinity_div_iff hQ0 hNd, coe_eq_div_iff hQ0, hN, ← hP, hP2, hP3, hQP,
    hPQ, reverse_prod_linear fun _ _ => r.ne_zero]

end Vector

end Checks.QuantumAffine

/-
Linear independence of the Hecke words in the rank-one algebra of q-difference operators.
-/
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.Embedding
import Canon.Lemmas.DAHA.RankOne.PreservesPolynomials

/-!
# The basis of words in the two Demazure–Lusztig operators

The elements `Y^l s^ε` of the infinite dihedral group are numbered by the integers `k = 2 l + ε`,
so that left multiplication by `s` is `k ↦ 1 - k`, left multiplication by `s Y` is `k ↦ -1 - k`,
and `|k|` is the length. The alternating word in `T₁`, `T₀` with number `k` is the group element
with a nonzero coefficient, plus shorter ones. So the monomials `X^m` times these words are linearly
independent in `D_q`, for all parameters. In any algebra with quadratic relations for `T₀`, `T₁`
and relations moving `X` past them these elements span the generated subalgebra.

## Main results

* `DAHA.RankOne.linearIndependent_monomial_mul_heckeWord`
* `DAHA.RankOne.adjoin_toSubmodule_eq_span_heckeWord`
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

/-- The alternating word with number `k`: `1`, `T₁`, `T₁ T₀`, … for `k = 0, 1, 2, …`, and `T₀`,
`T₀ T₁`, … for `k = -1, -2, …`. -/
def heckeWord {A : Type*} [Monoid A] (T₁ T₀ : A) (k : ℤ) : A :=
  ((List.range k.natAbs).map fun i => if 0 < k ↔ Even i then T₁ else T₀).prod

section Word

variable {A : Type*} [Monoid A] (T₁ T₀ : A)

@[simp]
theorem heckeWord_zero : heckeWord T₁ T₀ 0 = 1 := rfl

/-- On a word that does not begin with `T₁`, multiplication by `T₁` is `k ↦ 1 - k`. -/
theorem mul_heckeWord_of_nonpos {k : ℤ} (h : k ≤ 0) :
    T₁ * heckeWord T₁ T₀ k = heckeWord T₁ T₀ (1 - k) := by
  have hn : (1 - k).natAbs = k.natAbs + 1 := by omega
  rw [heckeWord, heckeWord, hn, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    List.map_map]
  congr 1
  · rw [if_pos (iff_of_true (by omega) Even.zero)]
  · congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.even_add_one,
      iff_false_intro (show ¬ 0 < k by omega), iff_true_intro (show 0 < 1 - k by omega),
      false_iff, true_iff]

/-- On a word that does not begin with `T₀`, multiplication by `T₀` is `k ↦ -1 - k`. -/
theorem mul_heckeWord_of_nonneg {k : ℤ} (h : 0 ≤ k) :
    T₀ * heckeWord T₁ T₀ k = heckeWord T₁ T₀ (-1 - k) := by
  have hn : (-1 - k).natAbs = k.natAbs + 1 := by omega
  rw [heckeWord, heckeWord, hn, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    List.map_map]
  congr 1
  · rw [if_neg fun e => absurd (e.2 Even.zero) (by omega)]
  · rcases h.eq_or_lt with rfl | h'
    · simp
    · congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.even_add_one, iff_true_intro h',
        iff_false_intro (show ¬ 0 < -1 - k by omega), false_iff, true_iff, not_not]

end Word

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The element `Y^l s^ε` of the crossed product, for `k = 2 l + ε`. -/
def groupElement (k : ℤ) : CrossedProduct R q :=
  ofTorus q (QuantumTorus.e q detForm (0, k / 2)) *
    SkewMonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod 2)) 1

/-- Left multiplication by `s` is `k ↦ 1 - k`. -/
theorem s_mul_groupElement (k : ℤ) : s q * groupElement q k = groupElement q (1 - k) := by
  rw [groupElement, groupElement, ← mul_assoc, s_mul_ofTorus, QuantumTorus.sigma_e, mul_assoc, s,
    SkewMonoidAlgebra.single_mul_single, smul_one, mul_one, ← ofAdd_add]
  congr 1
  · rw [show -((0 : ℤ), k / 2) = ((0 : ℤ), (1 - k) / 2) from Prod.ext (by simp) (by
      show -(k / 2) = (1 - k) / 2
      omega)]
  · congr 2
    push_cast
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- Left multiplication by `s Y` is `k ↦ -1 - k`. -/
theorem s_mul_Y_mul_groupElement (k : ℤ) :
    s q * Y q * groupElement q k = groupElement q (-1 - k) := by
  rw [Y, groupElement, groupElement, mul_assoc, ← mul_assoc (ofTorus q _) (ofTorus q _), ← map_mul,
    QuantumTorus.e_mul_e,
    show detForm ((0 : ℤ), (1 : ℤ)) ((0 : ℤ), k / 2) = 0 from show (0 : ℤ) * (k / 2) - 1 * 0 = 0 by
      ring,
    zpow_zero, Units.val_one, one_smul, ← mul_assoc, s_mul_ofTorus, QuantumTorus.sigma_e, mul_assoc,
    s, SkewMonoidAlgebra.single_mul_single, smul_one, mul_one, ← ofAdd_add]
  congr 1
  · rw [show -(((0 : ℤ), (1 : ℤ)) + ((0 : ℤ), k / 2)) = ((0 : ℤ), (-1 - k) / 2) from
      Prod.ext (by simp) (by
        show -(1 + k / 2) = (-1 - k) / 2
        omega)]
  · congr 2
    push_cast
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, ZMod.neg_eq_self_mod_two]

/-- The coefficients with respect to the group elements, of a monomial of the quantum torus. -/
def torusCoeff (ε : ℤ) : QuantumTorus R q detForm →ₗ[R] ℤ →₀ R[T;T⁻¹] :=
  (QuantumTorus.basis q detForm).constr R fun a =>
    Finsupp.single (2 * a.2 + ε) (((q ^ (-(a.1 * a.2)) : Rˣ) : R) • T a.1)

/-- The coefficients with respect to the group elements. -/
def groupCoeff (c : CrossedProduct R q) : ℤ →₀ R[T;T⁻¹] :=
  torusCoeff q 0 (c.coeff 1) + torusCoeff q 1 (c.coeff (Multiplicative.ofAdd (1 : ZMod 2)))

theorem groupCoeff_add (a b : CrossedProduct R q) :
    groupCoeff q (a + b) = groupCoeff q a + groupCoeff q b := by
  simp only [groupCoeff, SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  abel

/-- The group elements are free over the polynomials in `X`. -/
theorem groupCoeff_evalX_mul (f : R[T;T⁻¹]) (k : ℤ) :
    groupCoeff q (evalX q f * groupElement q k) = Finsupp.single k f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_mul, groupCoeff_add, hf, hg, Finsupp.single_add]
  | C_mul_T m a =>
    have hc : ((m, 0) : ℤ × ℤ) + (0, k / 2) = (m, k / 2) := by simp
    have hω : detForm ((m, 0) : ℤ × ℤ) (0, k / 2) = m * (k / 2) :=
      show m * (k / 2) - 0 * 0 = m * (k / 2) by ring
    rw [← smul_eq_C_mul, map_smul, smul_mul_assoc, evalX_T, groupElement, ← mul_assoc, ← map_mul,
      QuantumTorus.e_mul_e, hc, hω, map_smul, smul_mul_assoc, smul_smul, ofTorus_apply,
      SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · rw [show (k : ZMod 2) = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).2 (by omega)]
      simp only [groupCoeff, ofAdd_zero, SkewMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        SkewMonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_smul]
      rw [Finsupp.single_eq_of_ne (by decide)]
      simp only [torusCoeff, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, smul_zero,
        map_zero, add_zero, Finsupp.smul_single, smul_smul]
      rw [show 2 * (k / 2) = k by omega, mul_assoc, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    · rw [show (k : ZMod 2) = 1 by
        rw [show k = 2 * (k / 2) + 1 by omega]
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]]
      simp only [groupCoeff, SkewMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        SkewMonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_smul]
      rw [Finsupp.single_eq_of_ne (by decide)]
      simp only [torusCoeff, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, smul_zero,
        map_zero, zero_add, Finsupp.smul_single, smul_smul]
      rw [show 2 * (k / 2) + 1 = k by omega, mul_assoc, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, mul_one]

/-- The sum `∑ cₖ(X) Y^l s^ε`. -/
def ofGroupCoeff : (ℤ →₀ R[T;T⁻¹]) →ₗ[R] CrossedProduct R q :=
  Finsupp.lsum R fun k => (LinearMap.mulRight R (groupElement q k)).comp (evalX q).toLinearMap

theorem ofGroupCoeff_single (k : ℤ) (f : R[T;T⁻¹]) :
    ofGroupCoeff q (Finsupp.single k f) = evalX q f * groupElement q k :=
  Finsupp.lsum_single R _ k f

/-- The coefficients determine the sum. -/
theorem groupCoeff_ofGroupCoeff (c : ℤ →₀ R[T;T⁻¹]) : groupCoeff q (ofGroupCoeff q c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [groupCoeff]
  | add a b ha hb => rw [map_add, groupCoeff_add, ha, hb]
  | single k f => rw [ofGroupCoeff_single, groupCoeff_evalX_mul]

/-- Multiplying by a polynomial multiplies the coefficients. -/
theorem evalX_mul_ofGroupCoeff (f : R[T;T⁻¹]) (c : ℤ →₀ R[T;T⁻¹]) :
    evalX q f * ofGroupCoeff q c = ofGroupCoeff q (f • c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, mul_add, ha, hb, smul_add, map_add]
  | single k g =>
    rw [Finsupp.smul_single, ofGroupCoeff_single, ofGroupCoeff_single, smul_eq_mul, map_mul,
      mul_assoc]

/-- A group element of order two reflects the coefficients. -/
theorem mul_ofGroupCoeff {g : CrossedProduct R q} {σ : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹]} {r : ℤ → ℤ}
    (hσ : ∀ f, g * evalX q f = evalX q (σ f) * g)
    (hr : ∀ k, g * groupElement q k = groupElement q (r k)) (c : ℤ →₀ R[T;T⁻¹]) :
    g * ofGroupCoeff q c =
      ofGroupCoeff q (Finsupp.mapDomain r (Finsupp.mapRange σ (map_zero σ) c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, mul_add, ha, hb, Finsupp.mapRange_add (map_add σ), Finsupp.mapDomain_add, map_add]
  | single k f =>
    rw [ofGroupCoeff_single, ← mul_assoc, hσ, mul_assoc, hr, Finsupp.mapRange_single,
      Finsupp.mapDomain_single, ofGroupCoeff_single]

variable [IsDomain R]

/-- The element is, up to a denominator, a combination of the group element numbered `k`, with a
nonzero coefficient, and shorter ones. -/
def IsLeading (k : ℤ) (z : DifferenceAlgebra R q) : Prop :=
  ∃ d : R[T;T⁻¹], d ≠ 0 ∧ ∃ c : ℤ →₀ R[T;T⁻¹], c k ≠ 0 ∧
    (∀ j, c j ≠ 0 → j = k ∨ j.natAbs < k.natAbs) ∧
      toDifferenceAlgebra q (evalX q d) * z = toDifferenceAlgebra q (ofGroupCoeff q c)

/-- An operator `(a(X) + b(X) g) / δ(X)` moves the leading element by the reflection of `g`. -/
theorem IsLeading.mul {k : ℤ} {z : DifferenceAlgebra R q} (hz : IsLeading q k z)
    {g : CrossedProduct R q} {σ : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹]} {r : ℤ → ℤ}
    (hσ : ∀ f, g * evalX q f = evalX q (σ f) * g) (hσi : Function.Injective σ)
    (hr : ∀ k, g * groupElement q k = groupElement q (r k)) (hri : Function.Injective r)
    {D : DifferenceAlgebra R q} {δ a b : R[T;T⁻¹]} (hδ : δ ≠ 0) (hb : b ≠ 0)
    (hD : toDifferenceAlgebra q (evalX q δ) * D = toDifferenceAlgebra q (evalX q a) +
      toDifferenceAlgebra q (evalX q b) * toDifferenceAlgebra q g)
    (hlong : k.natAbs < (r k).natAbs)
    (hshort : ∀ j : ℤ, j.natAbs < k.natAbs → (r j).natAbs < (r k).natAbs) :
    IsLeading q (r k) (D * z) := by
  obtain ⟨d, hd, c, hck, hc, e⟩ := hz
  have hσd : σ d ≠ 0 := (map_ne_zero_iff σ hσi).2 hd
  refine ⟨σ d * d * δ, mul_ne_zero (mul_ne_zero hσd hd) hδ,
    (a * σ d) • c + (b * d) • Finsupp.mapDomain r (Finsupp.mapRange σ (map_zero σ) c), ?_, ?_, ?_⟩
  · have h0 : c (r k) = 0 := by
      by_contra h
      rcases hc _ h with h' | h'
      · rw [h'] at hlong; exact lt_irrefl _ hlong
      · omega
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h0, smul_zero, zero_add,
      Finsupp.mapDomain_apply hri, Finsupp.mapRange_apply, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hb hd) ((map_ne_zero_iff σ hσi).2 hck)
  · intro j hj
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply] at hj
    by_cases hj' : c j = 0
    · rw [hj', smul_zero, zero_add] at hj
      obtain ⟨i, rfl⟩ : j ∈ Set.range r := by
        by_contra h
        exact hj (by rw [Finsupp.mapDomain_of_notMem_range _ _ h, smul_zero])
      rw [Finsupp.mapDomain_apply hri, Finsupp.mapRange_apply] at hj
      rcases hc i (fun h => hj (by rw [h, map_zero, smul_zero])) with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (hshort i h)
    · exact Or.inr (by rcases hc j hj' with rfl | h <;> omega)
  · rw [map_add (ofGroupCoeff q), map_add, ← evalX_mul_ofGroupCoeff q (a * σ d),
      ← evalX_mul_ofGroupCoeff q (b * d), ← mul_ofGroupCoeff q hσ hr,
      map_mul (toDifferenceAlgebra q) (evalX q (a * σ d)),
      map_mul (toDifferenceAlgebra q) (evalX q (b * d)), map_mul (toDifferenceAlgebra q) g, ← e]
    have hg : toDifferenceAlgebra q g * toDifferenceAlgebra q (evalX q d) =
        toDifferenceAlgebra q (evalX q (σ d)) * toDifferenceAlgebra q g := by
      rw [← map_mul, ← map_mul, hσ]
    have hcomm : ∀ f f' : R[T;T⁻¹],
        toDifferenceAlgebra q (evalX q f) * toDifferenceAlgebra q (evalX q f') =
          toDifferenceAlgebra q (evalX q (f * f')) := fun f f' => by rw [map_mul, map_mul]
    calc _ = toDifferenceAlgebra q (evalX q (σ d * d)) *
          ((toDifferenceAlgebra q (evalX q δ) * D) * z) := by
            rw [← hcomm]; simp only [mul_assoc]
      _ = toDifferenceAlgebra q (evalX q (σ d * d * a)) * z +
          toDifferenceAlgebra q (evalX q (σ d * d * b)) * (toDifferenceAlgebra q g * z) := by
            rw [hD, add_mul, mul_add, ← hcomm _ a, ← hcomm _ b]; simp only [mul_assoc]
      _ = _ := by
            rw [show σ d * d * a = a * σ d * d by ring,
              show σ d * d * b = b * d * σ d by ring, ← hcomm _ d, ← hcomm _ (σ d)]
            simp only [← mul_assoc]
            rw [mul_assoc _ (toDifferenceAlgebra q g) (toDifferenceAlgebra q (evalX q d)), hg,
              mul_assoc]
            simp only [← mul_assoc]
            rw [← hcomm (b * d) (σ d)]

variable (t₁ t₂ t₃ t₄ : Rˣ)

/-- The word with number `k` leads with the group element numbered `k`. -/
theorem isLeading_heckeWord (k : ℤ) :
    IsLeading q k
      (heckeWord (demazureLusztigOperator q t₃ t₄) (affineHeckeOperator q t₁ t₂) k) := by
  let E := (toDifferenceAlgebra (R := R) q).comp (evalX q)
  have hT₁ : E (T 0 - T 2) * demazureLusztigOperator q t₃ t₄ =
      E (((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1) +
      E ((t₃ : R) • (T 0 - T 2) - (((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1)) *
        toDifferenceAlgebra q (s q) := by
    obtain ⟨-, hdu⟩ :=
      toDifferenceAlgebra_evalX_mul_overPolynomial q (T 0 - T 2) T_zero_sub_T_two_ne_zero
    set n : R[T;T⁻¹] := ((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1
    have hdu : E (T 0 - T 2) * overPolynomial q (T 0 - T 2 : R[T;T⁻¹]) T_zero_sub_T_two_ne_zero =
        1 := hdu
    have hdn : E (T 0 - T 2) * (E n * overPolynomial q (T 0 - T 2 : R[T;T⁻¹])
        T_zero_sub_T_two_ne_zero) = E n := by
      rw [← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc, hdu, mul_one]
    rw [demazureLusztigOperator, mul_add, mul_smul_comm, ← mul_assoc (E _) _ (1 - _)]
    show _ + E (T 0 - T 2) * (E n * _) * (1 - _) = _
    rw [hdn, map_sub E ((t₃ : R) • _), map_smul, sub_mul, smul_mul_assoc, mul_sub, mul_one]
    abel
  have hT₀ : E (operatorDenominator q) * affineHeckeOperator q t₁ t₂ =
      E (-operatorNumerator q ((t₁ : R) - ↑t₁⁻¹) ((t₂ : R) - ↑t₂⁻¹)) +
      E ((t₁ : R) • operatorDenominator q +
          operatorNumerator q ((t₁ : R) - ↑t₁⁻¹) ((t₂ : R) - ↑t₂⁻¹)) *
        toDifferenceAlgebra q (s q * Y q) := by
    obtain ⟨-, hdu⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q (operatorDenominator q)
      (operatorDenominator_ne_zero q)
    set n := operatorNumerator q ((t₁ : R) - ↑t₁⁻¹) ((t₂ : R) - ↑t₂⁻¹)
    set u := overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q)
    have hdn : E (operatorDenominator q) * (E n * u) = E n := by
      rw [← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc,
        show E (operatorDenominator q) * u = 1 from hdu, mul_one]
    have hT : affineHeckeOperator q t₁ t₂ = (t₁ : R) • toDifferenceAlgebra q (s q * Y q) -
        E n * u * (1 - toDifferenceAlgebra q (s q * Y q)) := rfl
    rw [hT, mul_sub, mul_smul_comm, ← mul_assoc (E _) _ (1 - _), hdn, map_add E, map_smul, map_neg,
      add_mul, smul_mul_assoc, mul_sub, mul_one]
    abel
  have hb₁ : (t₃ : R) • (T 0 - T 2) - (((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1) ≠
      (0 : R[T;T⁻¹]) := fun h => by
    have h2 := congrArg (fun f : R[T;T⁻¹] => f.coeff 2) h
    simp [-T_zero] at h2
  have hb₀ : (t₁ : R) • operatorDenominator q +
      operatorNumerator q ((t₁ : R) - ↑t₁⁻¹) ((t₂ : R) - ↑t₂⁻¹) ≠ 0 := fun h => by
    have h2 := congrArg (fun f : R[T;T⁻¹] => f.coeff (-1)) h
    simp [operatorDenominator, operatorNumerator, -T_zero] at h2
  have hi : Function.Injective (invert (R := R)) := invert.injective
  have hrefl : Function.Injective (polynomialReflection q) := fun f g h => by
    have h1 := congrArg (scaleVar (q ^ (-2 : ℤ))⁻¹) (invert.injective h)
    exact (scaleVar_scaleVar_inv _ f).symm.trans (h1.trans (scaleVar_scaleVar_inv _ g))
  induction hn : k.natAbs using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have e := mul_heckeWord_of_nonneg (demazureLusztigOperator q t₃ t₄)
        (affineHeckeOperator q t₁ t₂) (show 0 ≤ -1 - k by omega)
      rw [show -1 - (-1 - k) = k by ring] at e
      have h := (ih _ (by omega) (-1 - k) rfl).mul q (reflection_mul_evalX q) hrefl
        (s_mul_Y_mul_groupElement q) (fun a b h => by simpa using h)
        (operatorDenominator_ne_zero q) hb₀ hT₀ (by omega) (fun j hj => by omega)
      rw [show -1 - (-1 - k) = k by ring] at h
      rwa [← e]
    · refine ⟨1, one_ne_zero, Finsupp.single 0 1, by simp, fun j hj => Or.inl ?_, ?_⟩
      · by_contra h
        exact hj (Finsupp.single_eq_of_ne h)
      · rw [ofGroupCoeff_single, groupElement]
        simp [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, QuantumTorus.e_zero]
    · have e := mul_heckeWord_of_nonpos (demazureLusztigOperator q t₃ t₄)
        (affineHeckeOperator q t₁ t₂) (show 1 - k ≤ 0 by omega)
      rw [show 1 - (1 - k) = k by ring] at e
      have h := (ih _ (by omega) (1 - k) rfl).mul q (g := s q) (σ := (invert (R := R)).toAlgHom)
        (fun f => (evalX_invert_mul q (Multiplicative.ofAdd 1) rfl f).symm) hi
        (s_mul_groupElement q) (fun a b h => by simpa using h)
        T_zero_sub_T_two_ne_zero hb₁ hT₁ (by omega) (fun j hj => by omega)
      rw [show 1 - (1 - k) = k by ring] at h
      rwa [← e]

/-- The monomials in `X` times the alternating words in `T₁` and `T₀` are linearly independent in
`D_q`, for all parameters. -/
theorem linearIndependent_monomial_mul_heckeWord :
    LinearIndependent R fun p : ℤ × ℤ => toDifferenceAlgebra q (evalX q (T p.1)) *
      heckeWord (demazureLusztigOperator q t₃ t₄) (affineHeckeOperator q t₁ t₂) p.2 := by
  classical
  set W := heckeWord (demazureLusztigOperator q t₃ t₄) (affineHeckeOperator q t₁ t₂)
  let E := (toDifferenceAlgebra (R := R) q).comp (evalX q)
  let Φ : (ℤ × ℤ →₀ R) →ₗ[R] ℤ →₀ R[T;T⁻¹] :=
    Finsupp.linearCombination R fun p => Finsupp.single p.2 (T p.1)
  let Ψ : (ℤ →₀ R[T;T⁻¹]) →ₗ[R] DifferenceAlgebra R q :=
    Finsupp.lsum R fun k => (LinearMap.mulRight R (W k)).comp E.toLinearMap
  have hΦ : ∀ l p, (Φ l p.2).coeff p.1 = l p := fun l p => by
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single i r =>
      simp only [Φ, Finsupp.linearCombination_single, Finsupp.smul_single, Finsupp.single_apply,
        Prod.ext_iff]
      split_ifs <;> simp_all
  have hΨ : ∀ f, Ψ f = 0 → f = 0 := fun f hf => by
    by_contra hne
    obtain ⟨k, hk, hmax⟩ :=
      f.support.exists_max_image Int.natAbs (Finsupp.support_nonempty_iff.2 hne)
    choose d hd c hck hc e using isLeading_heckeWord q t₁ t₂ t₃ t₄
    have h : toDifferenceAlgebra q (ofGroupCoeff q
        (∑ j ∈ f.support, (f j * ∏ i ∈ f.support.erase j, d i) • c j)) = 0 := by
      have h0 : ∑ j ∈ f.support, E (f j) * W j = 0 := hf
      rw [map_sum (ofGroupCoeff q), map_sum]
      calc _ = E (∏ i ∈ f.support, d i) * ∑ j ∈ f.support, E (f j) * W j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← evalX_mul_ofGroupCoeff, map_mul, ← e, ← mul_assoc, ← mul_assoc,
              ← Finset.mul_prod_erase _ _ hj]
            show E _ * E (d j) * W j = E _ * E (f j) * W j
            rw [← map_mul, ← map_mul]
            congr 2
            ring
        _ = 0 := by rw [h0, mul_zero]
    have h1 : (∑ j ∈ f.support, (f j * ∏ i ∈ f.support.erase j, d i) • c j) k = 0 := by
      have h2 := congrArg (groupCoeff q)
        (injective_toDifferenceAlgebra q (h.trans (map_zero _).symm))
      rw [groupCoeff_ofGroupCoeff] at h2
      simp [h2, groupCoeff]
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k] at h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · exact Finsupp.mem_support_iff.1 hk h3
        · exact Finset.prod_ne_zero_iff.2 (fun i _ => hd i) h3
      · exact hck k h2
    · intro j hj hjk
      rw [Finsupp.smul_apply]
      by_cases h2 : c j k = 0
      · rw [h2, smul_zero]
      · rcases hc j k h2 with h3 | h3
        · exact absurd h3.symm hjk
        · exact absurd (hmax j hj) (by omega)
    · exact fun h2 => absurd hk h2
  refine linearIndependent_iff.2 fun l hl => ?_
  have key : Ψ (Φ l) = 0 := by
    refine Eq.trans ?_ hl
    refine LinearMap.congr_fun (Finsupp.lhom_ext (φ := Ψ.comp Φ)
      (ψ := Finsupp.linearCombination R _) fun p r => ?_) l
    simp only [LinearMap.comp_apply, Φ, Ψ, Finsupp.linearCombination_single, Finsupp.smul_single,
      Finsupp.lsum_single]
    show E (r • T p.1) * W p.2 = r • (E (T p.1) * W p.2)
    rw [map_smul, smul_mul_assoc]
  refine Finsupp.ext fun p => ?_
  rw [← hΦ l p, hΨ _ key]
  simp

omit [IsDomain R] in
/-- In an algebra with quadratic relations for `T₁`, `T₀` and relations moving `x` past them, the
powers of `x` times the alternating words span the generated subalgebra. -/
theorem adjoin_toSubmodule_eq_span_heckeWord {A : Type*} [Ring A] [Algebra R A] (x : Aˣ) (T₁ T₀ : A)
    {τ₁ τ₀ : R} (h₁ : T₁ * T₁ = τ₁ • T₁ + 1) (h₀ : T₀ * T₀ = τ₀ • T₀ + 1)
    (hx : ∀ D ∈ ({T₁, T₀} : Set A), ∀ y ∈ ({(x : A), ↑x⁻¹} : Set A),
      ∃ p ∈ Submodule.span R (Set.range fun m : ℤ => ((x ^ m : Aˣ) : A)),
      ∃ p' ∈ Submodule.span R (Set.range fun m : ℤ => ((x ^ m : Aˣ) : A)), D * y = p * D + p') :
    Subalgebra.toSubmodule (Algebra.adjoin R {(x : A), ↑x⁻¹, T₁, T₀}) =
      Submodule.span R (Set.range fun p : ℤ × ℤ => ((x ^ p.1 : Aˣ) : A) * heckeWord T₁ T₀ p.2) := by
  set P := Submodule.span R (Set.range fun m : ℤ => ((x ^ m : Aˣ) : A))
  set M := Submodule.span R
    (Set.range fun p : ℤ × ℤ => ((x ^ p.1 : Aˣ) : A) * heckeWord T₁ T₀ p.2)
  have hPP : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P := fun a ha b hb => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨m, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨n, rfl⟩ := hb
        exact Submodule.subset_span ⟨m + n, by simp only [zpow_add, Units.val_mul]⟩
      | zero => simp
      | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
      | smul r b _ hb => rw [mul_smul_comm]; exact P.smul_mem r hb
    | zero => simp
    | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
    | smul r a _ ha => rw [smul_mul_assoc]; exact P.smul_mem r ha
  have hPW : ∀ a ∈ P, ∀ k, a * heckeWord T₁ T₀ k ∈ M := fun a ha k => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨m, rfl⟩ := ha; exact Submodule.subset_span ⟨(m, k), rfl⟩
    | zero => simp
    | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
    | smul r a _ ha => rw [smul_mul_assoc]; exact M.smul_mem r ha
  have hone : (1 : A) ∈ P := Submodule.subset_span ⟨0, by simp⟩
  have move : ∀ D ∈ ({T₁, T₀} : Set A), ∀ m : ℤ,
      ∃ p ∈ P, ∃ p' ∈ P, D * ↑(x ^ m) = p * D + p' := fun D hD m => by
    have hstep : ∀ y ∈ ({(x : A), ↑x⁻¹} : Set A), ∀ z : A, y ∈ P → z ∈ P →
        (∃ p ∈ P, ∃ p' ∈ P, D * z = p * D + p') →
          ∃ p ∈ P, ∃ p' ∈ P, D * (z * y) = p * D + p' := by
      rintro y hy z hyP - ⟨p, hp, p', hp', e⟩
      obtain ⟨u, hu, u', hu', e'⟩ := hx D hD y hy
      exact ⟨p * u, hPP p hp u hu, p * u' + p' * y,
        add_mem (hPP p hp u' hu') (hPP p' hp' y hyP), by
          rw [← mul_assoc, e, add_mul, mul_assoc, e', mul_add, mul_assoc]; abel⟩
    induction m using Int.induction_on with
    | zero => exact ⟨1, hone, 0, zero_mem P, by simp⟩
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul]
      exact hstep _ (by simp) _ (Submodule.subset_span ⟨1, by simp⟩)
        (Submodule.subset_span ⟨_, rfl⟩) ih
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul]
      exact hstep _ (by simp) _ (Submodule.subset_span ⟨-1, by simp⟩)
        (Submodule.subset_span ⟨_, rfl⟩) ih
  have hword : ∀ D ∈ ({T₁, T₀} : Set A), ∀ k, D * heckeWord T₁ T₀ k ∈ M := by
    have hW : ∀ k, heckeWord T₁ T₀ k ∈ M := fun k =>
      Submodule.subset_span ⟨(0, k), by simp⟩
    rintro D (rfl | rfl) k
    · rcases le_or_gt k 0 with hk | hk
      · rw [mul_heckeWord_of_nonpos _ _ hk]; exact hW _
      · have e := mul_heckeWord_of_nonpos D T₀ (show 1 - k ≤ 0 by omega)
        rw [show 1 - (1 - k) = k by ring] at e
        rw [← e, ← mul_assoc, h₁, add_mul, one_mul, smul_mul_assoc, e]
        exact add_mem (M.smul_mem _ (hW k)) (hW _)
    · rcases le_or_gt 0 k with hk | hk
      · rw [mul_heckeWord_of_nonneg _ _ hk]; exact hW _
      · have e := mul_heckeWord_of_nonneg T₁ D (show 0 ≤ -1 - k by omega)
        rw [show -1 - (-1 - k) = k by ring] at e
        rw [← e, ← mul_assoc, h₀, add_mul, one_mul, smul_mul_assoc, e]
        exact add_mem (M.smul_mem _ (hW k)) (hW _)
  have hPM : ∀ a ∈ P, ∀ z ∈ M, a * z ∈ M := fun a ha z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨m, k⟩, rfl⟩ := hz
      rw [← mul_assoc]
      exact hPW _ (hPP a ha _ (Submodule.subset_span ⟨m, rfl⟩)) k
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact M.smul_mem r hb
  have hDM : ∀ D ∈ ({T₁, T₀} : Set A), ∀ z ∈ M, D * z ∈ M := fun D hD z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨m, k⟩, rfl⟩ := hz
      obtain ⟨p, hp, p', hp', e⟩ := move D hD m
      rw [← mul_assoc, e, add_mul, mul_assoc]
      exact add_mem (hPM p hp _ (hword D hD k)) (hPW p' hp' k)
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact M.smul_mem r hb
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · have hclosed : ∀ z ∈ M, a * z ∈ M := by
      have hmem : a ∈ Algebra.adjoin R {(x : A), ↑x⁻¹, T₁, T₀} := ha
      clear ha
      induction hmem using Algebra.adjoin_induction with
      | mem a ha =>
        rcases ha with rfl | rfl | rfl | rfl
        · exact hPM _ (Submodule.subset_span ⟨1, by simp⟩)
        · exact hPM _ (Submodule.subset_span ⟨-1, by simp⟩)
        · exact hDM _ (by simp)
        · exact hDM _ (by simp)
      | algebraMap r => exact fun z hz => by rw [← Algebra.smul_def]; exact M.smul_mem r hz
      | add a b _ _ ha hb => exact fun z hz => by rw [add_mul]; exact add_mem (ha z hz) (hb z hz)
      | mul a b _ _ ha hb => exact fun z hz => by rw [mul_assoc]; exact ha _ (hb z hz)
    simpa using hclosed 1 (Submodule.subset_span ⟨(0, 0), by simp⟩)
  · rintro _ ⟨⟨m, k⟩, rfl⟩
    set S := Algebra.adjoin R {(x : A), ↑x⁻¹, T₁, T₀}
    have hgen : ∀ a ∈ ({(x : A), ↑x⁻¹, T₁, T₀} : Set A), a ∈ S := fun a ha =>
      Algebra.subset_adjoin ha
    refine mul_mem (s := S) ?_ (list_prod_mem (S := S) fun a ha => ?_)
    · induction m using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add_one, Units.val_mul]; exact mul_mem ih (hgen _ (by simp))
      | pred i ih => rw [zpow_sub_one, Units.val_mul]; exact mul_mem ih (hgen _ (by simp))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      split_ifs <;> exact hgen _ (by simp)

end DAHA.RankOne

end

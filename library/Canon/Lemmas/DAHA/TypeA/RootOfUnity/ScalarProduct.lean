/-
Norms of the Macdonald polynomials for `t = q^β`.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.FiniteDensity
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.LabelPoints
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Levels

/-!
# Orthogonality and norms for `t = q^β`

The Macdonald polynomials for `t = q^β` are orthogonal for the constant term of `P Q* Δ`, where `Δ`
is the Laurent polynomial `∏ (1 - q^m X_i / X_j)` over `i ≠ j` and `0 ≤ m < β`, and the quotients of
their norms are `macdonaldNormRatio`.

If `q` is a primitive root of unity of order `M`, the constant term of a Laurent polynomial with
small exponents is a sum over the points with coordinates `v^(-n) q^a`, and there the density is the
sum of the weights of the finite-dimensional representation over the orders of the coordinates.  So
at a root of unity the statement is the orthogonality of the eigenvectors in that representation.
The parameters `(q, q^β)` with `q` a root of unity are dense on the curve `t = q^β`, which gives all
other values of `q`.

## Main results

* `DAHA.TypeA.coeff_mul_finiteDensity_of_level`: the norms at a root of unity.
* `DAHA.TypeA.coeff_mul_finiteDensity`: the norms for every `q`.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} {q v : Kˣ}

/-- The powers of a root of unity other than `1` add up to zero. -/
theorem sum_pow_val [NeZero M] {w : Kˣ} (hw : w ^ M = 1) (h1 : w ≠ 1) :
    ∑ x : ZMod M, (w : K) ^ x.val = 0 := by
  have h : (w : K) * ∑ x : ZMod M, (w : K) ^ x.val = ∑ x : ZMod M, (w : K) ^ x.val := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod M))]
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have h2 : w ^ (1 : ZMod M).val = w := by simpa using pow_val_eq_zpow hw 1
    rw [Equiv.coe_addRight, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      pow_val_add hw, h2, Units.val_mul, mul_comm]
  rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, sub_eq_zero, Units.val_eq_one] at h
  exact h.resolve_left h1

/-- **The sum over all tuples of residues is the constant term.** -/
theorem sum_evalPoint [NeZero M] (hq : IsPrimitiveRoot q M) {F : Laurent K n}
    (hF : ∀ a, F.coeff a ≠ 0 → ∀ j, |a j| < M) :
    ∑ p : Fin (n + 1) → ZMod M, evalPoint (pointCoord q v p) F = (M : K) ^ (n + 1) * F.coeff 0 := by
  classical
  have hmon : ∀ a : Exponent n, (∀ j, |a j| < M) →
      ∑ p : Fin (n + 1) → ZMod M, evalPoint (pointCoord q v p) (mon a) =
        if a = 0 then (M : K) ^ (n + 1) else 0 := fun a ha => by
    have h1 : ∀ p : Fin (n + 1) → ZMod M, evalPoint (pointCoord q v p) (mon a) =
        ∏ j, ((v ^ (-(n : ℤ) * a j) : Kˣ) : K) * ((q ^ a j : Kˣ) : K) ^ (p j).val := fun p => by
      rw [evalPoint_mon, Units.coe_prod]
      refine prod_congr rfl fun j _ => ?_
      rw [pointCoord, mul_zpow, ← zpow_mul, Units.val_mul, ← Units.val_pow_eq_pow_val,
        ← zpow_natCast, ← zpow_natCast, zpow_comm]
    simp only [h1]
    rw [← Fintype.prod_sum fun (j : Fin (n + 1)) (x : ZMod M) =>
      ((v ^ (-(n : ℤ) * a j) : Kˣ) : K) * ((q ^ a j : Kˣ) : K) ^ x.val]
    have h2 : ∀ j, ∑ x : ZMod M, ((v ^ (-(n : ℤ) * a j) : Kˣ) : K) * ((q ^ a j : Kˣ) : K) ^ x.val =
        if a j = 0 then (M : K) else 0 := fun j => by
      split_ifs with h0
      · simp [h0, ZMod.card]
      · rw [← mul_sum, sum_pow_val, mul_zero]
        · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow]
        · rw [Ne, hq.zpow_eq_one_iff_dvd]
          exact fun h => h0 (Int.eq_zero_of_abs_lt_dvd h (ha j))
    rw [prod_congr rfl fun j _ => h2 j]
    split_ifs with h0
    · simp [h0]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  have hF' : F = ∑ a ∈ F.coeff.support, F.coeff a • (mon a : Laurent K n) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum]
    exact sum_congr rfl fun a _ => by simp [mon]
  conv_lhs => rw [hF']
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [sum_comm, sum_congr rfl fun a ha => by
    rw [← mul_sum, hmon a (hF a (Finsupp.mem_support_iff.1 ha))]]
  simp +contextual [mul_comm]

/-- The values of the density at the points of tuples of residues. -/
theorem evalPoint_pointCoord_finiteDensity (p : Fin (n + 1) → ZMod M) :
    evalPoint (pointCoord q v p) (finiteDensity n β q) =
      ∏ x ∈ univ.offDiag, upperFactors q β ((p x.1).val - (p x.2).val) := by
  have h := evalPoint_finiteDensity (q := q) (β := β) (v ^ (-(n : ℤ))) fun j => ((p j).val : ℤ)
  simp only [zpow_natCast] at h
  exact h

/-- The symmetric factor as a product of two upper products. -/
theorem symmetricFactor_eq (q : Kˣ) (β : ℕ) (d : ℤ) :
    symmetricFactor q β d = (∏ m ∈ range β, -((q ^ (-(m : ℤ)) : Kˣ) : K)) *
      (upperFactors q β d * upperFactors q β (-d)) := by
  have h : ((q ^ (-(β : ℤ) * d) : Kˣ) : K) * lowerFactors q β d =
      (∏ m ∈ range β, -((q ^ (-(m : ℤ)) : Kˣ) : K)) * upperFactors q β (-d) := by
    have e : ((q ^ (-(β : ℤ) * d) : Kˣ) : K) = ∏ _m ∈ range β, ((q ^ (-d) : Kˣ) : K) := by
      rw [prod_const, card_range, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      congr 2
      ring
    rw [lowerFactors, upperFactors, e, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun m _ => ?_
    rw [mul_sub, mul_sub, mul_one, mul_one, neg_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add, show -d + (d - m) = -(m : ℤ) by ring, show -(m : ℤ) + (-d + m) = -d by ring]
    ring
  rw [symmetricFactor]
  linear_combination upperFactors q β d * h

/-- The factor of two residues at distance less than `β` is zero. -/
theorem pairWeight_eq_zero_of_lt (hq : q ^ M = 1) {d : ℕ} (hd : d < M) (h : d < β ∨ M ≤ d + β) :
    pairWeight q β d = (0 : K) := by
  rcases h with h | h
  · refine mul_eq_zero_of_right _ (prod_eq_zero (i := β - 1 - d) (mem_range.2 (by omega)) ?_)
    rw [show (d : ℤ) - β + 1 + ((β - 1 - d : ℕ) : ℤ) = 0 by omega, zpow_zero, Units.val_one,
      sub_self]
  · refine mul_eq_zero_of_right _ (prod_eq_zero (i := M - d + β - 1) (mem_range.2 (by omega)) ?_)
    rw [show (d : ℤ) - β + 1 + ((M - d + β - 1 : ℕ) : ℤ) = (M : ℤ) by omega, zpow_natCast, hq,
      Units.val_one, sub_self]

/-- The weight is zero at the points that are not admissible. -/
theorem pointWeight_eq_zero [NeZero M] (hq : q ^ M = 1) {p : Fin (n + 1) → ZMod M}
    (hp : ¬ IsAdmissiblePoint β p) : pointWeight q β p = (0 : K) := by
  simp only [IsAdmissiblePoint, not_forall] at hp
  obtain ⟨a, b, hab, h⟩ := hp
  exact prod_eq_zero (i := (a, b)) (by simp [indexPairs, hab])
    (pairWeight_eq_zero_of_lt hq (ZMod.val_lt _) (by dsimp only; omega))

/-- **The density is the sum of the weights over the orders**, up to a constant. -/
theorem exists_sum_perm_pointWeight [NeZero M] (hq : IsPrimitiveRoot q M) (hβ : 0 < β) (hM : β < M)
    (n : ℕ) (v : Kˣ) :
    ∃ C : K, ∀ p : Fin (n + 1) → ZMod M,
      ∑ σ : Equiv.Perm (Fin (n + 1)), pointWeight q β (p ∘ σ) =
        C * evalPoint (pointCoord q v p) (finiteDensity n β q) := by
  obtain ⟨C, hC⟩ := exists_setWeight_eq hq hβ hM n
  refine ⟨C * ∏ _x ∈ indexPairs n, ∏ m ∈ range β, -((q ^ (-(m : ℤ)) : Kˣ) : K), fun p => ?_⟩
  have hval : ∀ j, (((p j).val : ℤ) : ZMod M) = p j := fun j => by simp
  rw [evalPoint_pointCoord_finiteDensity]
  by_cases hp : ∀ a b, a ≠ b → β ≤ (p b - p a).val
  · have h := hC (fun j => (p j).val) (by simpa only [hval] using hp)
    simp only [hval] at h
    rw [← setWeight_eq_sum_perm hq.pow_eq_one hβ hM hp, h, mul_assoc,
      prod_offDiag_eq fun a b => upperFactors q β ((p a).val - (p b).val), ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun x _ => ?_
    rw [symmetricFactor_eq, neg_sub]
  · push Not at hp
    obtain ⟨a, b, hab, h⟩ := hp
    have h0 : upperFactors q β ((p a).val - (p b).val) = (0 : K) := by
      refine prod_eq_zero (mem_range.2 h) ?_
      rw [sub_eq_zero, eq_comm, Units.val_eq_one, ← pow_val_eq_zpow hq.pow_eq_one]
      simp
    have h1 : ∏ x ∈ univ.offDiag, upperFactors q β ((p x.1).val - (p x.2).val) = (0 : K) :=
      prod_eq_zero (i := (a, b)) (by simpa using hab) h0
    rw [h1, mul_zero]
    refine sum_eq_zero fun σ _ => pointWeight_eq_zero hq.pow_eq_one fun hσ => ?_
    have := hσ.le_val_sub (a := σ.symm a) (b := σ.symm b) (by simpa using hab)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega

/-- **The weighted sum is the constant term with the density**, up to a constant. -/
theorem exists_weightSum_eq [NeZero M] (hq : IsPrimitiveRoot q M) (hβ : 0 < β) (hM : β < M)
    (n : ℕ) (v : Kˣ) :
    ∃ C : K, ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) →
      (∀ a, (f * finiteDensity n β q).coeff a ≠ 0 → ∀ j, |a j| < M) →
      ((n + 1).factorial : K) * weightSum (M := M) q v β f =
        C * (f * finiteDensity n β q).coeff 0 := by
  classical
  obtain ⟨C, hC⟩ := exists_sum_perm_pointWeight hq hβ hM n v
  refine ⟨C * (M : K) ^ (n + 1), fun f hf ha => ?_⟩
  have hw : weightSum (M := M) q v β f =
      ∑ p : Fin (n + 1) → ZMod M, pointWeight q β p * evalPoint (pointCoord q v p) f := by
    rw [weightSum_apply]
    refine sum_subset (filter_subset _ _) fun p _ hp => ?_
    rw [pointWeight_eq_zero hq.pow_eq_one fun h => hp (mem_filter.2 ⟨mem_univ _, h⟩), zero_mul]
  have hσ : ∀ σ : Equiv.Perm (Fin (n + 1)), ∑ p : Fin (n + 1) → ZMod M,
      pointWeight q β (p ∘ σ) * evalPoint (pointCoord q v p) f = weightSum (M := M) q v β f :=
    fun σ => by
      rw [hw, ← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (ZMod M)))]
      refine sum_congr rfl fun p _ => ?_
      rw [show Equiv.arrowCongr σ (Equiv.refl (ZMod M)) p = p ∘ σ.symm from rfl,
        evalPoint_comp_perm p σ.symm hf, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
  rw [mul_assoc, ← sum_evalPoint (v := v) hq ha, mul_sum]
  calc _ = ∑ σ : Equiv.Perm (Fin (n + 1)), weightSum (M := M) q v β f := by
        simp [Fintype.card_perm]
    _ = ∑ p : Fin (n + 1) → ZMod M, ∑ σ : Equiv.Perm (Fin (n + 1)),
          pointWeight q β (p ∘ σ) * evalPoint (pointCoord q v p) f := by
        rw [sum_comm]
        exact sum_congr rfl fun σ _ => (hσ σ).symm
    _ = _ := sum_congr rfl fun p _ => by
        rw [← sum_mul, hC, map_mul]
        ring

/-! ### Orthogonality -/

section Eigenvectors

variable [NeZero M] {r : Kˣ} {P : (Fin (n + 1) → ZMod M) → Laurent K n}
  (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot (r ^ 2) M) (ht : v ^ 2 = (r ^ 2) ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p))

include hβ hM hq ht hP in
/-- **Eigenvectors at different sets of residues are orthogonal for the weighted sum.** -/
theorem setWeight_mul_weightSum {p p' : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p)
    (hp' : IsAdmissiblePoint β p') {Q Q' : Laurent K n} (hQ : IsPointEigenvector (r ^ 2) v p Q)
    (hQ' : IsPointEigenvector (r ^ 2) v p' Q') :
    setWeight (r ^ 2) β n (univ.image p) *
        weightSum (M := M) (r ^ 2) v β (Q' * invertVars Q) =
      if univ.image p' = univ.image p then
        fourierConstant (r ^ 2) v β P * (evalRho v Q * evalRho v Q') else 0 := by
  classical
  have hv := sq_ne_one_of_isPrimitiveRoot (K := K) hβ hM hq ht
  set f : Laurent K n := setIndicator (r ^ 2) v (univ.image p)
  have hf : ∀ i, simpleSwap i f = f := simpleSwap_setIndicator _ _ _
  have hf' := simpleSwap_invertVars hf
  set g := fourierMap (r ^ 2) v β P (invertVars f)
  have hg : ∀ i, simpleSwap i g = g := simpleSwap_fourierMap hP hf'
  set W := setWeight (r ^ 2) β n (univ.image p)
  have hmem : evalRho v Q • g - W • Q ∈ vanishingSubmodule (r ^ 2) v β M := by
    have h : evalRho v Q • (⟨g, mem_symmetricLaurent.2 hg⟩ : symmetricLaurent K n) -
        W • ⟨Q, mem_symmetricLaurent.2 hQ.1⟩ ∈ LinearMap.ker (pointCoefficient r v β M) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, sub_eq_zero]
      funext S
      obtain ⟨p₁, hp₁, hS⟩ := mem_image.1 S.2
      obtain ⟨-, hp₁⟩ := mem_filter.1 hp₁
      obtain rfl : S = ⟨univ.image p₁, image_mem_admissibleSets hp₁⟩ := Subtype.ext hS.symm
      rw [hQ.pointCoefficient_eq (Q := ⟨Q, mem_symmetricLaurent.2 hQ.1⟩) hβ hq hp, Pi.smul_apply,
        pointCoefficient_fourierMap hP hβ hq hf' rfl hp₁, invertVars_invertVars,
        evalPoint_setIndicator hβ hq (image_mem_admissibleSets hp) hp₁]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Subtype.mk.injEq]
      split_ifs with h
      · rw [h]
        ring
      · simp
    rwa [ker_pointCoefficient hβ hM hq ht hP, mem_evaluationKernel_iff hβ hM hq ht hP] at h
  have h0 : weightSum (M := M) (r ^ 2) v β (Q' * invertVars (evalRho v Q • g - W • Q)) = 0 := by
    rw [weightSum_apply]
    refine sum_eq_zero fun p₁ hp₁ => ?_
    rw [map_mul, (invertVars_mem_vanishingSubmodule hq.pow_eq_one ht fun i => by
      rw [map_sub, map_smul, map_smul, hg, hQ.1]).2 hmem p₁ (mem_filter.1 hp₁).2, mul_zero,
      mul_zero]
  have h1 : weightSum (M := M) (r ^ 2) v β (Q' * invertVars g) =
      if univ.image p' = univ.image p then fourierConstant (r ^ 2) v β P * evalRho v Q' else 0 := by
    have h2 := pairing_eq_zero_of_mem hβ hM hq ht (yLaurent Q')
      (fourierMap_fourierMap hβ hM hq ht hP (sq r).symm hf')
    rw [map_sub scaledOfLaurent, map_smul, invertVars_invertVars, mul_sub, map_sub, mul_smul_comm,
      map_smul, sub_eq_zero, pairing_fourierMap hP hg hQ'.1, smul_eq_mul,
      evaluation_yLaurent_mul_ofLaurent_comm hv hQ'.1 hf, hQ'.pairing hf,
      evalPoint_setIndicator hβ hq (image_mem_admissibleSets hp) hp'] at h2
    rw [h2]
    split_ifs <;> simp
  rw [map_sub, map_smul, map_smul, mul_sub, map_sub, mul_smul_comm, mul_smul_comm, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero, h1] at h0
  rw [← h0]
  split_ifs <;> ring

end Eigenvectors

/-! ### Levels -/

variable {k : ℕ} {r v : ℂˣ} {μ ν : YoungDiagram} {P Q : Laurent ℂ n}

/-- The exponents of a specialised Macdonald polynomial lie between `0` and `μ_1`. -/
theorem IsMacdonaldSpecialization.exponent_mem (h : IsMacdonaldSpecialization r v μ P)
    {a : Exponent n} (ha : P.coeff a ≠ 0) (j : Fin (n + 1)) : 0 ≤ a j ∧ a j ≤ μ.rowLen 0 := by
  obtain ⟨R, V, G, -, -, hG, hv⟩ := h
  obtain ⟨h0, h1, -⟩ := hG.triangular a ((hv a).ne_zero ha)
  exact ⟨h0 j, by simpa [partialSum] using h1 {j}⟩

/-- The exponents of the product of two Macdonald polynomials with the density. -/
theorem abs_lt_of_coeff_mul_density_ne_zero (hL : IsRefinedLevel n k β r v)
    (hP : IsMacdonaldSpecialization r v μ P) (hQ : IsMacdonaldSpecialization r v ν Q)
    (hμ : μ.rowLen 0 ≤ k) (hν : ν.rowLen 0 ≤ k) {a : Exponent n}
    (ha : (P * invertVars Q * finiteDensity n β (r ^ 2)).coeff a ≠ 0) (j : Fin (n + 1)) :
    |a j| < (k + β * (n + 1) : ℕ) := by
  have hQ' : ∀ b : Exponent n, (invertVars Q).coeff b ≠ 0 → Q.coeff (-b) ≠ 0 := fun b hb => by
    simpa [invertVars] using hb
  have hβ := hL.beta_pos
  have h1 : a j ≤ k + 0 + β * n :=
    le_add_of_coeff_mul_ne_zero (Pi.evalAddMonoidHom _ j)
      (le_add_of_coeff_mul_ne_zero _
        (fun b hb => ((hP.exponent_mem hb j).2.trans (by exact_mod_cast hμ)))
        fun b hb => by simpa using (hQ.exponent_mem (hQ' b hb) j).1)
      (fun b hb => (abs_le.1 (abs_le_of_coeff_finiteDensity_ne_zero hb j)).2) a ha
  have h2 : -a j ≤ 0 + k + β * n :=
    le_add_of_coeff_mul_ne_zero (-Pi.evalAddMonoidHom _ j)
      (le_add_of_coeff_mul_ne_zero _
        (fun b hb => by simpa using (hP.exponent_mem hb j).1)
        fun b hb => ((hQ.exponent_mem (hQ' b hb) j).2.trans (by exact_mod_cast hν)))
      (fun b hb => by
        simpa using neg_le.1 (abs_le.1 (abs_le_of_coeff_finiteDensity_ne_zero hb j)).1) a ha
  rw [abs_lt]
  push_cast
  constructor <;> nlinarith

/-- **The norms of the Macdonald polynomials at a level.** -/
theorem coeff_mul_finiteDensity_of_level (hL : IsRefinedLevel n k β r v)
    (hP : IsMacdonaldSpecialization r v μ P) (hQ : IsMacdonaldSpecialization r v ν Q)
    (hμ : μ.rowLen 0 ≤ k) (hν : ν.rowLen 0 ≤ k) :
    (finiteDensity n β (r ^ 2)).coeff 0 ≠ (0 : ℂ) ∧
      (μ ≠ ν → (P * invertVars Q * finiteDensity n β (r ^ 2)).coeff 0 = 0) ∧
      (P * invertVars P * finiteDensity n β (r ^ 2)).coeff 0 =
        macdonaldNormRatio n β (r ^ 2) μ * (finiteDensity n β (r ^ 2)).coeff 0 := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hβ := hL.beta_pos
  have hM := hL.lt_order
  have hβM : β < k + β * (n + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right β n.succ_pos) hM
  have hq := hL.isPrimitiveRoot_sq
  have ht := hL.sq_root
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨C, hC⟩ := exists_weightSum_eq hq hβ hβM n v
  have hfac : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hF := fourierConstant_ne_zero hβ hM hq ht hE
  have hbound := fun {μ ν : YoungDiagram} {P Q : Laurent ℂ n}
    (hP : IsMacdonaldSpecialization r v μ P) (hQ : IsMacdonaldSpecialization r v ν Q)
    (hμ : μ.rowLen 0 ≤ k) (hν : ν.rowLen 0 ≤ k) => hC (P * invertVars Q)
      (fun i => by
        rw [map_mul, (hP.isPointEigenvector hL hP.colLen_le (by omega)).1,
          simpleSwap_invertVars (hQ.isPointEigenvector hL hQ.colLen_le (by omega)).1])
      fun a ha => abs_lt_of_coeff_mul_density_ne_zero hL hP hQ hμ hν ha
  -- the polynomial of the empty partition
  obtain ⟨U, hU, hUe, hU1, -⟩ := exists_isMacdonaldSpecialization hL (μ := (⊥ : YoungDiagram))
    (by simp [colLen_bot]) (by simp [rowLen_bot])
  obtain rfl := hU1 rfl
  rw [partitionPoint_bot] at hUe
  have h1 := setWeight_mul_weightSum hβ hM hq ht hE (isAdmissiblePoint_rhoPoint hM)
    (isAdmissiblePoint_rhoPoint hM) hUe hUe
  rw [if_pos rfl, map_one invertVars, map_one (evalRho v), mul_one, mul_one, mul_one,
    setWeight_rhoPoint hβ hM] at h1
  have hC1 := hbound hU hU (by simp [rowLen_bot]) (by simp [rowLen_bot])
  rw [map_one invertVars, mul_one, one_mul] at hC1
  have hne : C * (finiteDensity n β (r ^ 2)).coeff 0 ≠ 0 := by
    rw [← hC1]
    refine mul_ne_zero hfac fun h => hF ?_
    rw [← h1, h, mul_zero]
  -- the weights of the sets
  have hw : ∀ {μ : YoungDiagram} {P : Laurent ℂ n}, IsMacdonaldSpecialization r v μ P →
      μ.rowLen 0 ≤ k → evalRho v P ≠ 0 ∧
        setWeight (r ^ 2) β n (univ.image (partitionPoint n (k + β * (n + 1)) β μ)) ≠ 0 ∧
        setWeight (r ^ 2) β n (univ.image (partitionPoint n (k + β * (n + 1)) β μ)) *
          macdonaldNormRatio n β (r ^ 2) μ =
            pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) * evalRho v P ^ 2 := by
    intro μ P hP hμ
    obtain ⟨P', hP', he, -, h⟩ := exists_isMacdonaldSpecialization hL hP.colLen_le
      (show μ.rowLen 0 ≤ μ.rowLen n + k by omega)
    obtain rfl := hP.unique hP'
    have hn : macdonaldNormRatio n β (r ^ 2) μ ≠ 0 :=
      macdonaldNormRatio_ne_zero hq hM (μ := μ) (by omega)
    rw [div_eq_iff he.2.1] at h
    refine ⟨he.2.1, ?_, ?_⟩
    · rw [h]
      exact mul_ne_zero (mul_ne_zero (pointWeight_rhoPoint_ne_zero hM hq) (div_ne_zero he.2.1 hn))
        he.2.1
    · rw [h]
      field_simp
  have hP' := hw hP hμ
  have hQ' := hw hQ hν
  have hμa : μ.rowLen 0 + β * (n + 1) ≤ k + β * (n + 1) + μ.rowLen n := by omega
  have hνa : ν.rowLen 0 + β * (n + 1) ≤ k + β * (n + 1) + ν.rowLen n := by omega
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint hM hμa
  obtain ⟨τ, hτ⟩ := exists_perm_isAdmissiblePoint_partitionPoint hM hνa
  have himg : ∀ (μ : YoungDiagram) (σ : Equiv.Perm (Fin (n + 1))),
      univ.image (partitionPoint n (k + β * (n + 1)) β μ ∘ σ) =
        univ.image (partitionPoint n (k + β * (n + 1)) β μ) := fun μ σ => by
    rw [← image_image, image_univ_of_surjective σ.surjective]
  have hPe := (hP.isPointEigenvector hL hP.colLen_le (by omega)).comp_perm σ
  have hQe := (hQ.isPointEigenvector hL hQ.colLen_le (by omega)).comp_perm τ
  refine ⟨right_ne_zero_of_mul hne, fun hμν => ?_, ?_⟩
  · have h := setWeight_mul_weightSum hβ hM hq ht hE hτ hσ hQe hPe
    rw [himg, himg, if_neg fun e => hμν (eq_of_image_partitionPoint_eq hβ hP.colLen_le hQ.colLen_le
      (by rw [mul_add]; omega) (by rw [mul_add]; omega) e), mul_eq_zero] at h
    have h2 := hbound hP hQ hμ hν
    rw [h.resolve_left hQ'.2.1, mul_zero, eq_comm, mul_eq_zero] at h2
    exact h2.resolve_left (left_ne_zero_of_mul hne)
  · have h := setWeight_mul_weightSum hβ hM hq ht hE hσ hσ hPe hPe
    rw [himg, if_pos rfl] at h
    have h2 := hbound hP hP hμ hμ
    refine mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hne) hP'.2.1) ?_
    linear_combination -setWeight (r ^ 2) β n
        (univ.image (partitionPoint n (k + β * (n + 1)) β μ)) * h2 +
      ((n + 1).factorial : ℂ) * h - ((n + 1).factorial : ℂ) * evalRho v P ^ 2 * h1 +
      evalRho v P ^ 2 * pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) * hC1 -
      C * (finiteDensity n β (r ^ 2)).coeff 0 * hP'.2.2

/-! ### Other parameters -/

open MvPolynomial in
/-- A rational function that is zero at the levels of one `β` is zero on the curve `t = q^β`. -/
theorem eq_zero_of_isRationalValue_level (n g : ℕ) (hβ : 0 < β)
    {x : FractionRing (MvPolynomial (Fin 2) ℚ)} {z : ℂ}
    (hx : IsRationalValue ![(r : ℂ), ((r ^ β : ℂˣ) : ℂ)] x z)
    (h : ∀ (k : ℕ) (w : ℂˣ), IsRefinedLevel n k β w (w ^ β) → g ≤ k →
      IsRationalValue ![(w : ℂ), ((w ^ β : ℂˣ) : ℂ)] x 0) : z = 0 := by
  obtain ⟨A, B, hB, hA, hz⟩ := hx
  have heval : ∀ w : ℂˣ, aeval ![(w : ℂ), ((w ^ β : ℂˣ) : ℂ)] A =
      Polynomial.aeval (w : ℂ) (aeval ![(Polynomial.X : Polynomial ℚ), Polynomial.X ^ β] A) :=
    fun w => by
      refine AlgHom.congr_fun (φ₁ := aeval _) (φ₂ := (Polynomial.aeval (w : ℂ)).comp
        (aeval ![(Polynomial.X : Polynomial ℚ), Polynomial.X ^ β])) ?_ A
      exact MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp
  suffices hP : aeval ![(Polynomial.X : Polynomial ℚ), Polynomial.X ^ β] A = 0 by
    rw [heval, hP, map_zero, mul_eq_zero] at hz
    exact hz.resolve_right hB
  by_contra hP
  choose c hr _ hlev _ using fun j : ℕ => exists_isRefinedLevel n (g + j) hβ
  refine Set.infinite_range_of_injective (f := fun j : ℕ => ((c j ^ (n + 1) : ℂˣ) : ℂ))
    (fun i j hij => ?_)
    ((Polynomial.finite_setOfPred_isRoot (p := (aeval ![(Polynomial.X : Polynomial ℚ),
      Polynomial.X ^ β] A).map (algebraMap ℚ ℂ))
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hP)).subset ?_)
  · have := (Units.ext hij ▸ hr i).unique (hr j)
    omega
  · rintro _ ⟨j, rfl⟩
    obtain ⟨A', B', hB', hA', hz'⟩ := h _ _ (hlev j) (by omega)
    have e : A * B' = A' * B := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (by rw [map_mul, map_mul, ← hA, ← hA']; ring)
    have e' := congrArg (aeval ![((c j ^ (n + 1) : ℂˣ) : ℂ), (((c j ^ (n + 1)) ^ β : ℂˣ) : ℂ)]) e
    rw [map_mul, map_mul, ← hz', zero_mul, zero_mul, mul_eq_zero] at e'
    show Polynomial.eval _ (Polynomial.map _ _) = 0
    rw [Polynomial.eval_map_algebraMap, ← heval]
    exact e'.resolve_right hB'

/-- Lifts of finite products. -/
theorem LaurentLifts.prod {K₀ K : Type*} [Field K₀] [Field K] {S : Subring (K₀ × K)} {ι : Type*}
    {s : Finset ι} {f : ι → Laurent K₀ n} {g : ι → Laurent K n}
    (h : ∀ i ∈ s, LaurentLifts S (f i) (g i)) :
    LaurentLifts S (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa [mon, AddMonoidAlgebra.one_def] using laurentLifts_mon (S := S) (0 : Exponent n)
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The norm has values at the points where `q` is not a root of unity of small order. -/
theorem isRationalValue_macdonaldNormRatio {R : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    {p : Fin 2 → ℂ}
    (hR : MvPolynomial.IsRationalValue p (R : FractionRing (MvPolynomial (Fin 2) ℚ)) r)
    (hr : ∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → (r ^ 2) ^ d ≠ 1) :
    MvPolynomial.IsRationalValue p (macdonaldNormRatio n β (R ^ 2) μ)
      (macdonaldNormRatio n β (r ^ 2) μ) := by
  have hz : ∀ z : ℤ, MvPolynomial.IsRationalValue p
      (1 - (((R ^ 2) ^ z : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
        FractionRing (MvPolynomial (Fin 2) ℚ))) (1 - (((r ^ 2) ^ z : ℂˣ) : ℂ)) := fun z => by
    refine (MvPolynomial.isRationalValue_one p).sub ?_
    simpa using (hR.pow 2).zpow (pow_ne_zero 2 r.ne_zero) z
  have hne : ∀ z : ℤ, 0 < z → z < μ.rowLen 0 + β * (n + 1) →
      (1 : ℂ) - (((r ^ 2) ^ z : ℂˣ) : ℂ) ≠ 0 := fun z h0 h1 h => by
    rw [sub_eq_zero, eq_comm, Units.val_eq_one] at h
    lift z to ℕ using h0.le
    exact hr z (by omega) (by exact_mod_cast h1) (by simpa using h)
  refine .prod fun i _ => .prod fun j hj => .prod fun m hm => ?_
  have hij : (i, j) ∈ indexPairs n := by simpa [indexPairs] using hj
  have hm' := mem_range.1 hm
  have h1 := pairExponent_mem_range (β := β) (μ := μ) (M := μ.rowLen 0 + β * (n + 1)) (by omega) hij
  have h2 := pairExponent_mem_range (β := β) (μ := ⊥) (M := β * (n + 1)) (by simp [rowLen_bot]) hij
  simp only [pairExponent, rowLen_bot] at h1 h2
  push_cast at h1 h2
  refine ((hz _).mul (hz _)).div ((hz _).mul (hz _)) (mul_ne_zero (hne _ ?_ ?_) (hne _ ?_ ?_)) <;>
    linarith

section Lifts

open MvPolynomial

variable {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))

include hR hV in
/-- A specialised Macdonald polynomial has the values of the generic one. -/
theorem IsMacdonaldSpecialization.laurentLifts
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (h : IsMacdonaldSpecialization r v μ P) :
    LaurentLifts (valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)]) G P := by
  obtain ⟨R', V', G', hR', hV', hG', hv⟩ := h
  obtain rfl : R = R' := Units.ext (hR.trans hR'.symm)
  obtain rfl : V = V' := Units.ext (hV.trans hV'.symm)
  obtain rfl := hG.unique (independentParameters_sq_variables hR hV) hG'
  exact hv

include hR in
/-- The density has the values at all points. -/
theorem laurentLifts_finiteDensity :
    LaurentLifts (valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)])
      (finiteDensity n β (R ^ 2)) (finiteDensity n β (r ^ 2)) := by
  have hm : ∀ m : ℕ, ((((R ^ 2) ^ m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin 2) ℚ)), (((r ^ 2) ^ m : ℂˣ) : ℂ)) ∈
      valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)] := fun m => by
    have h := isRationalValue_X (k := ℚ) ![(r : ℂ), (v : ℂ)] 0
    rw [← hR] at h
    simpa [mem_valuePairs] using (h.pow 2).pow m
  have h1 : LaurentLifts (valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)])
      (1 : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n) 1 := by
    simpa [mon, AddMonoidAlgebra.one_def] using
      laurentLifts_mon (S := valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)]) (0 : Exponent n)
  exact LaurentLifts.prod fun m _ => LaurentLifts.prod fun x _ =>
    h1.sub ((laurentLifts_mon _).smul (hm m))

include hR in
/-- The values of the constant term of a product with the density. -/
theorem isRationalValue_coeff_mul {F G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hF : LaurentLifts (valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)]) F P)
    (hG : LaurentLifts (valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)]) G Q) :
    IsRationalValue ![(r : ℂ), (v : ℂ)]
      ((F * invertVars G * finiteDensity n β (R ^ 2)).coeff 0)
      ((P * invertVars Q * finiteDensity n β (r ^ 2)).coeff 0) := by
  have hinv : LaurentLifts (valuePairs (k := ℚ) ![(r : ℂ), (v : ℂ)])
      (invertVars G) (invertVars Q) :=
    fun a => by simpa [invertVars] using hG (-a)
  exact (hF.mul hinv).mul (laurentLifts_finiteDensity hR) 0

end Lifts

/-- **Macdonald polynomials for `t = q^β` are orthogonal, with the norms `macdonaldNormRatio`.** -/
theorem coeff_mul_finiteDensity (hβ : 0 < β) (hP : IsMacdonaldSpecialization r (r ^ β) μ P)
    (hQ : IsMacdonaldSpecialization r (r ^ β) ν Q) :
    (μ ≠ ν → (P * invertVars Q * finiteDensity n β (r ^ 2)).coeff 0 = 0) ∧
      ((∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → (r ^ 2) ^ d ≠ 1) →
        (P * invertVars P * finiteDensity n β (r ^ 2)).coeff 0 =
          macdonaldNormRatio n β (r ^ 2) μ * (finiteDensity n β (r ^ 2)).coeff 0) := by
  obtain ⟨R, V, F, hR, hV, hF, -⟩ := id hP
  obtain ⟨R', V', G, hR', hV', hG, -⟩ := id hQ
  obtain rfl : R = R' := Units.ext (hR.trans hR'.symm)
  obtain rfl : V = V' := Units.ext (hV.trans hV'.symm)
  have hlev : ∀ (k : ℕ) (w : ℂˣ), IsRefinedLevel n k β w (w ^ β) → μ.rowLen 0 + ν.rowLen 0 ≤ k →
      ∃ P' Q' : Laurent ℂ n, IsMacdonaldSpecialization w (w ^ β) μ P' ∧
        IsMacdonaldSpecialization w (w ^ β) ν Q' := fun k w hL hk => by
    have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
    obtain ⟨P', hP', -⟩ := exists_isMacdonaldSpecialization hL hP.colLen_le (by omega)
    obtain ⟨Q', hQ', -⟩ := exists_isMacdonaldSpecialization hL hQ.colLen_le (by omega)
    exact ⟨P', Q', hP', hQ'⟩
  refine ⟨fun hne => ?_, fun hr => ?_⟩
  · refine eq_zero_of_isRationalValue_level n (μ.rowLen 0 + ν.rowLen 0) hβ
      (isRationalValue_coeff_mul hR (hP.laurentLifts hR hV hF) (hQ.laurentLifts hR hV hG))
      fun k w hL hk => ?_
    obtain ⟨P', Q', hP', hQ'⟩ := hlev k w hL hk
    have h := isRationalValue_coeff_mul (β := β) hR (hP'.laurentLifts hR hV hF)
      (hQ'.laurentLifts hR hV hG)
    rwa [(coeff_mul_finiteDensity_of_level hL hP' hQ' (by omega) (by omega)).2.1 hne] at h
  · have hval : ∀ {w : ℂˣ} {P : Laurent ℂ n}, IsMacdonaldSpecialization w (w ^ β) μ P →
        (∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → (w ^ 2) ^ d ≠ 1) →
        MvPolynomial.IsRationalValue ![(w : ℂ), ((w ^ β : ℂˣ) : ℂ)]
          ((F * invertVars F * finiteDensity n β (R ^ 2)).coeff 0 -
            macdonaldNormRatio n β (R ^ 2) μ * (finiteDensity n β (R ^ 2)).coeff 0)
          ((P * invertVars P * finiteDensity n β (w ^ 2)).coeff 0 -
            macdonaldNormRatio n β (w ^ 2) μ * (finiteDensity n β (w ^ 2)).coeff 0) :=
      fun {w P} hP hw => by
        have h := MvPolynomial.isRationalValue_X (k := ℚ) ![(w : ℂ), ((w ^ β : ℂˣ) : ℂ)] 0
        rw [← hR] at h
        exact (isRationalValue_coeff_mul hR (hP.laurentLifts hR hV hF)
          (hP.laurentLifts hR hV hF)).sub ((isRationalValue_macdonaldNormRatio h hw).mul
            (MvPolynomial.mem_valuePairs.1 (laurentLifts_finiteDensity hR 0)))
    refine sub_eq_zero.1 (eq_zero_of_isRationalValue_level n (μ.rowLen 0 + ν.rowLen 0) hβ
      (hval hP hr) fun k w hL hk => ?_)
    obtain ⟨P', Q', hP', hQ'⟩ := hlev k w hL hk
    have h := hval hP' fun d h0 hd h => by
      have := Nat.le_of_dvd h0 (hL.isPrimitiveRoot_sq.dvd_of_pow_eq_one d h)
      omega
    rwa [(coeff_mul_finiteDensity_of_level hL hP' hQ' (by omega) (by omega)).2.2, sub_self] at h

end DAHA.TypeA

end

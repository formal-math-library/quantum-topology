/-
Almost orthogonality of the listed elements of the canonical basis of idempotented quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedDividedPowers
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists

/-!
# Products of two divided powers of one colour are almost orthogonal

Two different elements `E_i^(a) F_i^(b) 1_ζ` and `E_i^(a') F_i^(b') 1_ζ` of one weight space of the
idempotented quantum group, with `⟨h_i, ζ⟩ ≤ b - a`, have an inner product in `q ℚ[[q]]` for
Lusztig's form; so do two different elements `F_i^(b) E_i^(a) 1_ζ` and `F_i^(b') E_i^(a') 1_ζ` with
`⟨h_i, ζ⟩ ≥ b - a`.  In the tensor square of Lusztig's algebra `f` both elements are combinations
of the orthogonal vectors `θ_i^(c) ⊗ θ_i^(d)`, and a vector that occurs in both has a positive
power of `q` as coefficient in the longer one.

## Main results

* `ComparisonTheorems.Sl2Dot.form_EF_EF`: the inner product of two elements `E_i^(a) F_i^(b) 1_ζ`.
* `ComparisonTheorems.Sl2Dot.form_FE_FE`: the inner product of two elements `F_i^(b) E_i^(a) 1_ζ`.
-/

namespace ComparisonTheorems.Sl2Dot

open QuantumGroup QuantumGroup.UdotOver QuantumGroup.Udot QuantumGroup.Udot.TensorRep
  QuantumGroup.LusztigAlgebraB
open Crystal (regularAtZero evalZero)
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- Inner products of divided powers of `θ_i` are regular at `q = 0`. -/
theorem form_dividedPower_mem_regularAtZero (i : I) (m n : ℕ) :
    form C (dividedPowerB (indeterminate ^ C.d i) (theta C i) m)
      (dividedPowerB (indeterminate ^ C.d i) (theta C i) n) ∈ regularAtZero := by
  by_cases hmn : m = n
  · subst hmn
    exact (isOnePlusExpansion_divNorm C i m).mem_regularAtZero
  · rw [form_dividedPower_theta_of_ne C i hmn]
    exact zero_mem _

/-- Inner products of the elements `θ_i^(b - t)` are regular at `q = 0`. -/
theorem form_thetaSub_mem_regularAtZero (i : I) (b t b' t' : ℕ) :
    form C (thetaSub C i b t) (thetaSub C i b' t') ∈ regularAtZero := by
  unfold thetaSub
  split_ifs
  · exact form_dividedPower_mem_regularAtZero C i _ _
  · rw [map_zero]; exact zero_mem _
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  · rw [map_zero]; exact zero_mem _

/-- A power of `q` with nonnegative exponent times a square length of a divided power is regular
at `q = 0`. -/
theorem zpow_mul_divNorm_mem_regularAtZero (i : I) (t : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ k * divNorm C i t ∈ regularAtZero := by
  rw [← zpow_natCast, ← zpow_mul]
  exact mul_mem (Crystal.X_zpow_mem_regularAtZero (by positivity))
    (isOnePlusExpansion_divNorm C i t).mem_regularAtZero

/-- A power of `q` with positive exponent times a square length of a divided power vanishes at
`q = 0`. -/
theorem evalZero_zpow_mul_divNorm (i : I) (t : ℕ) {k : ℤ} (hk : 0 < k) :
    evalZero (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ k * divNorm C i t) = 0 := by
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdk : 0 < (C.d i : ℤ) * k := mul_pos hd hk
  rw [← zpow_natCast, ← zpow_mul, show (C.d i : ℤ) * k = 1 + ((C.d i : ℤ) * k - 1) by ring,
    zpow_add₀ RatFunc.X_ne_zero, zpow_one, mul_assoc]
  exact Crystal.evalZero_X_mul (mul_mem (Crystal.X_zpow_mem_regularAtZero (by omega))
    (isOnePlusExpansion_divNorm C i t).mem_regularAtZero)

/-- The inner product in `f ⊗ f` of the images of `E_i^(a) F_i^(b) 1_ζ` and of the longer element
`E_i^(a') F_i^(b') 1_ζ` of the same weight space is regular and vanishes at `q = 0`. -/
theorem tensorForm_EF_EF_of_lt (ζ : X) (i : I) {a b a' b' : ℕ} (ha : a < a')
    (hab : a + b' = a' + b) (hn : h i ζ ≤ (b : ℤ) - a) :
    tensorForm C
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a'), (-1, i, b')]) (vac C)) ∈
        regularAtZero ∧
      evalZero (tensorForm C
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a'), (-1, i, b')])
          (vac C))) = 0 := by
  have hterm : ∀ t ∈ Finset.range (a + 1), ∀ t' ∈ Finset.range (a' + 1),
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t' : ℤ) * (t' + b' - a' - h i ζ)) * divNorm C i t') *
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) *
          (form C (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t))
              (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a' - t')) *
            form C (thetaSub C i b t) (thetaSub C i b' t'))) ∈ regularAtZero ∧
      evalZero
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t' : ℤ) * (t' + b' - a' - h i ζ)) *
            divNorm C i t') *
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) *
          (form C (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t))
              (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a' - t')) *
            form C (thetaSub C i b t) (thetaSub C i b' t')))) = 0 := by
    intro t ht t' ht'
    rw [Finset.mem_range] at ht ht'
    have h1 : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) *
        divNorm C i t ∈ regularAtZero :=
      zpow_mul_divNorm_mem_regularAtZero C i t (mul_nonneg (Int.natCast_nonneg t) (by omega))
    have h2 := mul_mem h1 (mul_mem (form_dividedPower_mem_regularAtZero C i (a - t) (a' - t'))
      (form_thetaSub_mem_regularAtZero C i b t b' t'))
    rcases Nat.eq_zero_or_pos t' with rfl | hpos
    · rw [form_dividedPower_theta_of_ne C i (show a - t ≠ a' - 0 by omega), zero_mul, mul_zero,
        mul_zero]
      exact ⟨zero_mem _, Crystal.evalZero_zero⟩
    · have hk : 0 < (t' : ℤ) * (t' + b' - a' - h i ζ) :=
        mul_pos (by exact_mod_cast hpos) (by omega)
      have h3 := zpow_mul_divNorm_mem_regularAtZero C i t' hk.le
      exact ⟨mul_mem h3 h2, by
        rw [Crystal.evalZero_mul h3 h2, evalZero_zpow_mul_divNorm C i t' hk, zero_mul]⟩
  have hsum : tensorForm C
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
      (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a'), (-1, i, b')]) (vac C)) =
      ∑ t' ∈ Finset.range (a' + 1), ∑ t ∈ Finset.range (a + 1),
        (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t' : ℤ) * (t' + b' - a' - h i ζ)) *
            divNorm C i t') *
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((t : ℤ) * (t + b - a - h i ζ)) * divNorm C i t) *
          (form C (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a - t))
              (dividedPowerB (indeterminate ^ C.d i) (theta C i) (a' - t')) *
            form C (thetaSub C i b t) (thetaSub C i b' t'))) := by
    rw [rep_divWordFree_EF_vac, rep_divWordFree_EF_vac, map_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, tensorForm_tmul, smul_eq_mul, smul_eq_mul]
  rw [hsum]
  have hreg : ∀ t' ∈ Finset.range (a' + 1), _ := fun t' ht' =>
    sum_mem fun t ht => (hterm t ht t' ht').1
  refine ⟨sum_mem hreg, ?_⟩
  rw [Crystal.evalZero_sum _ _ hreg]
  refine Finset.sum_eq_zero fun t' ht' => ?_
  rw [Crystal.evalZero_sum _ _ fun t ht => (hterm t ht t' ht').1]
  exact Finset.sum_eq_zero fun t ht => (hterm t ht t' ht').2

/-- The inner product in `f ⊗ f` of the images of two different elements `E_i^(a) F_i^(b) 1_ζ` and
`E_i^(a') F_i^(b') 1_ζ` of one weight space is regular and vanishes at `q = 0`, when
`⟨h_i, ζ⟩ ≤ b - a`. -/
theorem tensorForm_EF_EF_of_ne (ζ : X) (i : I) {a b a' b' : ℕ} (ha : a ≠ a')
    (hab : a + b' = a' + b) (hn : h i ζ ≤ (b : ℤ) - a) :
    tensorForm C
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a'), (-1, i, b')]) (vac C)) ∈
        regularAtZero ∧
      evalZero (tensorForm C
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a), (-1, i, b)]) (vac C))
        (rep C h ζ (divWordFree C (RatFunc ℚ) indeterminate [(1, i, a'), (-1, i, b')])
          (vac C))) = 0 := by
  rcases ha.lt_or_gt with hlt | hlt
  · exact tensorForm_EF_EF_of_lt C h ζ i hlt hab hn
  · rw [tensorForm_symm]
    exact tensorForm_EF_EF_of_lt C h ζ i hlt hab.symm (by omega)

/-- Two products of powers of `E_i` and `F_i` that lead from one weight to one weight have the same
difference of exponents. -/
theorem add_eq_add_of_wtDiv_eq (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) {a b a' b' : ℕ}
    (hw : wtDiv α [((1 : ℤˣ), i, a), ((-1 : ℤˣ), i, b)] =
      wtDiv α [((1 : ℤˣ), i, a'), ((-1 : ℤˣ), i, b')]) : a + b' = a' + b := by
  have h1 := congrArg (h i) hw
  simp only [wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zsmul,
    hα, C.cartan_diag, map_zero, Units.val_one, Units.val_neg, smul_eq_mul] at h1
  have h2 : ((a : ℤ) + b') = a' + b := by linarith
  exact_mod_cast h2

/-- Lusztig's form on two different elements `E_i^(a) F_i^(b) 1_lam`, `E_i^(a') F_i^(b') 1_lam` of
one weight space has a value that is regular at `q = 0` and vanishes there, when
`⟨h_i, lam⟩ ≤ b - a`. -/
theorem form_EF_EF (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) {a b a' b' : ℕ} (ha : a ≠ a')
    (lam mu : X) (hw : lam + wtDiv α [((1 : ℤˣ), i, a), ((-1 : ℤˣ), i, b)] = mu)
    (hw' : lam + wtDiv α [((1 : ℤˣ), i, a'), ((-1 : ℤˣ), i, b')] = mu)
    (hn : h i lam ≤ (b : ℤ) - a) :
    Udot.form C α h lam mu (AUdot.divWord C α h _ lam mu hw).1
        (AUdot.divWord C α h _ lam mu hw').1 ∈ regularAtZero ∧
      evalZero (Udot.form C α h lam mu (AUdot.divWord C α h _ lam mu hw).1
        (AUdot.divWord C α h _ lam mu hw').1) = 0 := by
  rw [Udot.form_eq_lusztigForm hα]
  exact tensorForm_EF_EF_of_ne C h lam i ha
    (add_eq_add_of_wtDiv_eq C α h hα i (add_left_cancel (hw.trans hw'.symm))) hn

/-- Lusztig's form on two different elements `F_i^(b) E_i^(a) 1_lam`, `F_i^(b') E_i^(a') 1_lam` of
one weight space has a value that is regular at `q = 0` and vanishes there, when
`⟨h_i, lam⟩ ≥ b - a`. -/
theorem form_FE_FE (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) {a b a' b' : ℕ} (ha : a ≠ a')
    (lam mu : X) (hw : lam + wtDiv α [((-1 : ℤˣ), i, b), ((1 : ℤˣ), i, a)] = mu)
    (hw' : lam + wtDiv α [((-1 : ℤˣ), i, b'), ((1 : ℤˣ), i, a')] = mu)
    (hn : (b : ℤ) - a ≤ h i lam) :
    Udot.form C α h lam mu (AUdot.divWord C α h _ lam mu hw).1
        (AUdot.divWord C α h _ lam mu hw').1 ∈ regularAtZero ∧
      evalZero (Udot.form C α h lam mu (AUdot.divWord C α h _ lam mu hw).1
        (AUdot.divWord C α h _ lam mu hw').1) = 0 := by
  have hswap : ∀ a b : ℕ, wtDiv α [((-1 : ℤˣ), i, b), ((1 : ℤˣ), i, a)] =
      wtDiv α [((1 : ℤˣ), i, a), ((-1 : ℤˣ), i, b)] := fun a b => by
    simp only [wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact add_comm _ _
  have hab : a + b' = a' + b := add_eq_add_of_wtDiv_eq C α h hα i
    (by rw [← hswap, ← hswap]; exact add_left_cancel (hw.trans hw'.symm))
  have h1 := tensorForm_EF_EF_of_ne C h (-lam) i (a := b) (b := a) (a' := b') (b' := a')
    (by omega) (by omega) (by rw [map_neg]; omega)
  rw [← tensorForm_comm, ← rep_divWordFree_FE_vac, ← rep_divWordFree_FE_vac] at h1
  rw [Udot.form_eq_lusztigForm hα]
  exact h1

end ComparisonTheorems.Sl2Dot

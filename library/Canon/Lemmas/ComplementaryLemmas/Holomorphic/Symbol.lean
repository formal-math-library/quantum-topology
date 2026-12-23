import Canon.Lemmas.ComplementaryLemmas.Holomorphic.FunctionModule
import Canon.Lemmas.FurtherNotions.PrincipalSymbol.Commutator

/-!
# Symbols of differential operators on the complex line

The symbol of an operator of order at most `n` on an open subset of the complex line is its
coefficient of `(d/dz)^n`. Symbols are multiplicative, and the order drops when the symbol vanishes.
So an operator some power of which agrees with an operator of lower order, up to a multiple of `r`,
does so itself when the symbol of `r` is a function with simple zeros.

## Main results

* `ComplementaryLemmas.Holomorphic.Line.exists_eq_add_mul`
-/

noncomputable section

open TopologicalSpace DerivedGeometry FurtherNotions.PrincipalSymbol
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Holomorphic.Line

variable {U V : Opens ℂ} {P Q T r : Op U} {m n : ℕ}

theorem Op.add_app (P Q : Op U) (h : V ≤ U) : (P + Q).app h = P.app h + Q.app h :=
  rfl

/-- The coefficient of `(d/dz)^n` in an operator of order at most `n`. -/
def symbol (n : ℕ) : Op U →+ Fn U :=
  AddMonoidHom.mk' (fun Q => symbolAlong ℂ n (coord U) (Q.app le_rfl)) fun P Q => by
    rw [Op.add_app, map_add]

theorem symbol_mul (hP : HasOrderLE m P) (hQ : HasOrderLE n Q) :
    symbol (m + n) (P * Q) = symbol m P * symbol n Q :=
  symbolAlong_mul (hP U le_rfl) (hQ U le_rfl) (coord U)

theorem symbol_eq_zero (h : m < n) (hP : HasOrderLE m P) : symbol n P = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  exact symbolAlong_succ_eq_zero ((hP U le_rfl).mono (Nat.le_of_lt_succ h)) (coord U)

theorem symbol_mulOp (f : Fn U) : symbol 0 (mulOp U f) = f :=
  (symbolAlong_zero_apply _ _).trans (mul_one (M := Fn U) f)

theorem symbol_partialOp : symbol 1 (partialOp U) = 1 := by
  have h : commutatorForm 1 ((partialOp U).app le_rfl) (fun _ => coord U) = 1 := by
    change derivative U (coord U * 1) - coord U * derivative U 1 = 1
    rw [mul_one, derivative_coord, (derivative U).map_one_eq_zero, mul_zero, sub_zero]
  refine (symbolAlong_apply 1 (coord U) _).trans ?_
  rw [h, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

theorem HasOrderLE.mul (hP : HasOrderLE m P) (hQ : HasOrderLE n Q) : HasOrderLE (m + n) (P * Q) :=
  fun V h => (hP V h).comp (hQ V h)

theorem HasOrderLE.mono (h : m ≤ n) (hP : HasOrderLE m P) : HasOrderLE n P := fun V h' =>
  (hP V h').mono h

theorem HasOrderLE.add (hP : HasOrderLE n P) (hQ : HasOrderLE n Q) : HasOrderLE n (P + Q) :=
  fun V h => (hP V h).add (hQ V h)

theorem HasOrderLE.neg (hP : HasOrderLE n P) : HasOrderLE n (-P) := fun V h => by
  convert (hP V h).smul (-1 : ℂ) using 1
  exact (neg_one_smul ℂ (P.app h)).symm

theorem HasOrderLE.sub (hP : HasOrderLE n P) (hQ : HasOrderLE n Q) : HasOrderLE n (P - Q) :=
  sub_eq_add_neg P Q ▸ hP.add hQ.neg

theorem HasOrderLE.pow (hP : HasOrderLE m P) (n : ℕ) : HasOrderLE (n * m) (P ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (mulOp U)]
    exact hasOrderLE_mulOp 1 _
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

theorem symbol_pow (hP : HasOrderLE m P) (n : ℕ) : symbol (n * m) (P ^ n) = symbol m P ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Nat.zero_mul, ← map_one (mulOp U), symbol_mulOp]
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul, symbol_mul (hP.pow n) hP, ih]

theorem hasOrderLE_mulOp_mul_partialOp_pow (f : Fn U) (n : ℕ) :
    HasOrderLE n (mulOp U f * partialOp U ^ n) := by
  have h := (hasOrderLE_mulOp f 0).mul ((hasOrderLE_partialOp U).pow n)
  rwa [Nat.zero_add, Nat.mul_one] at h

theorem symbol_mulOp_mul_partialOp_pow (f : Fn U) (n : ℕ) :
    symbol n (mulOp U f * partialOp U ^ n) = f := by
  have h := symbol_mul (hasOrderLE_mulOp f 0) ((hasOrderLE_partialOp U).pow n)
  rw [symbol_pow (hasOrderLE_partialOp U), symbol_partialOp, one_pow, symbol_mulOp, Nat.zero_add,
    Nat.mul_one] at h
  exact h.trans (mul_one (M := Fn U) f)

/-- The operator is zero or has order less than `n`. -/
def HasOrderLT (n : ℕ) (Q : Op U) : Prop :=
  Q = 0 ∨ ∃ m < n, HasOrderLE m Q

theorem HasOrderLT.hasOrderLE (hQ : HasOrderLT n Q) : HasOrderLE n Q := by
  obtain rfl | ⟨m, hm, h⟩ := hQ
  · exact fun V _ => IsDifferentialOperatorLE.zero n
  · exact h.mono hm.le

theorem HasOrderLT.symbol_eq_zero (hQ : HasOrderLT n Q) : symbol n Q = 0 := by
  obtain rfl | ⟨m, hm, h⟩ := hQ
  · exact map_zero _
  · exact Line.symbol_eq_zero hm h

/-- The order drops when the symbol vanishes. -/
theorem hasOrderLT_of_symbol_eq_zero (hQ : HasOrderLE n Q) (h : symbol n Q = 0) :
    HasOrderLT n Q := by
  obtain ⟨a, rfl⟩ := hQ.exists_eq_sum
  have h1 (k : ℕ) (hk : k ≤ n) :
      HasOrderLE k (∑ i ∈ Finset.range (k + 1), mulOp U (a i) * partialOp U ^ i) := by
    induction k with
    | zero => simpa using hasOrderLE_mulOp (a 0) 0
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact ((ih (Nat.le_of_succ_le hk)).mono k.le_succ).add
        (hasOrderLE_mulOp_mul_partialOp_pow _ _)
  rcases n with - | n
  · left
    rw [Finset.sum_range_one, pow_zero, mul_one, symbol_mulOp] at h
    rw [Finset.sum_range_one, h, map_zero, zero_mul]
  · rw [Finset.sum_range_succ, map_add, symbol_mulOp_mul_partialOp_pow,
      symbol_eq_zero n.lt_succ_self (h1 n n.le_succ), zero_add] at h
    right
    refine ⟨n, n.lt_succ_self, ?_⟩
    rw [Finset.sum_range_succ, h, map_zero, zero_mul, add_zero]
    exact h1 n n.le_succ

theorem hasOrderLT_commutator (hP : HasOrderLE m P) (hQ : HasOrderLE n Q) :
    HasOrderLT (m + n) (P * Q - Q * P) := by
  have h : HasOrderLE (m + n) (Q * P) := Nat.add_comm n m ▸ hQ.mul hP
  refine hasOrderLT_of_symbol_eq_zero ((hP.mul hQ).sub h) ?_
  have h1 : symbol (m + n) (Q * P) = symbol n Q * symbol m P :=
    (congrArg (fun k => symbol k (Q * P)) (Nat.add_comm m n)).trans (symbol_mul hQ hP)
  rw [map_sub, symbol_mul hP hQ, h1, mul_comm, sub_self]

variable {d k : ℕ}

/-- The symbols of the multiples of `r` are multiples of the symbol of `r`, if this is no zero
divisor, and the multiples of lower order than `r` are zero. -/
theorem dvd_symbol_mul (hr : HasOrderLE d r) (hc : ∀ f, f * symbol d r = 0 → f = 0)
    (hT : HasOrderLE n T) (h : HasOrderLE m (T * r)) :
    symbol d r ∣ symbol m (T * r) ∧ (m < d → T * r = 0) := by
  induction n using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    obtain h1 | rfl | h1 := lt_trichotomy m (n + d)
    · have h2 : symbol n T = 0 := hc _ ((symbol_mul hT hr).symm.trans (symbol_eq_zero h1 h))
      obtain rfl | ⟨k, hk, h3⟩ := hasOrderLT_of_symbol_eq_zero hT h2
      · simp
      · exact ih k hk h3 h
    · exact ⟨symbol_mul hT hr ▸ dvd_mul_left _ _, fun h => by omega⟩
    · exact ⟨symbol_eq_zero h1 (hT.mul hr) ▸ dvd_zero _, fun h => by omega⟩

instance (U : Opens ℂ) : IsReduced (Fn U) :=
  isReduced_of_injective (ContMDiffMap.coeFnRingHom : Fn U →+* (U → ℂ)) DFunLike.coe_injective

/-- **Symbols detect powers modulo `r`** if the symbol of `r` is a function with simple zeros. -/
theorem exists_eq_add_mul (hd : d ≤ 1) (hr : HasOrderLE d r)
    (hc : ∀ f, f * symbol d r = 0 → f = 0) (hc' : IsRadical (symbol d r)) (hP : HasOrderLE m P)
    (hQ : HasOrderLT (n * m) Q) (hT : HasOrderLE k T) (h : P ^ n = Q + T * r) :
    ∃ Q' T', HasOrderLT m Q' ∧ P = Q' + T' * r := by
  have h1 : T * r = P ^ n - Q := by rw [h, add_sub_cancel_left]
  have h2 := (hP.pow n).sub hQ.hasOrderLE
  have h3 : symbol (n * m) (T * r) = symbol m P ^ n := by
    rw [h1, map_sub, symbol_pow hP, hQ.symbol_eq_zero, sub_zero]
  obtain ⟨h4, h5⟩ := dvd_symbol_mul hr hc hT (h1 ▸ h2)
  obtain hm | hm := lt_or_ge m d
  · obtain rfl : m = 0 := by omega
    rw [h5 hm, map_zero] at h3
    exact ⟨P, 0, hasOrderLT_of_symbol_eq_zero hP (eq_zero_of_pow_eq_zero h3.symm), by simp⟩
  · obtain ⟨g, hg⟩ := hc' n _ (h3 ▸ h4)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h6 := hasOrderLE_mulOp_mul_partialOp_pow g i
    refine ⟨P - mulOp U g * partialOp U ^ i * r, mulOp U g * partialOp U ^ i,
      hasOrderLT_of_symbol_eq_zero (hP.sub (h6.mul hr)) ?_, (sub_add_cancel _ _).symm⟩
    rw [map_sub, symbol_mul h6 hr, symbol_mulOp_mul_partialOp_pow, hg, mul_comm, sub_self]

end ComplementaryLemmas.Holomorphic.Line

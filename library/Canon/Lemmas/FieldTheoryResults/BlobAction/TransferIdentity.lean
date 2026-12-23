/-
The identity behind the transfer of a module structure along a contraction.
-/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Transfer of a module structure along a contraction, on graded modules

For a differential algebra `A` acting on a differential module `M` and a contraction of `M` onto
`B`, the nested operations `a₀ h(a₁ h(… h(aₙ (i y))))`, with the signs of the degrees, satisfy
the identity whose image under the retraction is the A∞ relation.

## Main definitions

* `FieldTheoryResults.BlobAction.TransferData`: the data and their laws, with gradings forgotten up to
  parity.
* `FieldTheoryResults.BlobAction.TransferData.nested`: the nested operations.
* `FieldTheoryResults.BlobAction.TransferData.operation`: their images under the retraction.

## Main results

* `FieldTheoryResults.BlobAction.TransferData.nested_relation`: the identity.
* `FieldTheoryResults.BlobAction.TransferData.operation_relation`: the relation on `B`.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.BlobAction

/-- A differential algebra acting on a differential module `M`, with parities of the algebra, and
a contraction of `M` onto `B`. -/
structure TransferData (R : Type u) [CommRing R] (A B M : Type v) [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M] where
  /-- The differential of the algebra. -/
  dA : A →ₗ[R] A
  /-- The differential of `B`. -/
  dB : B →ₗ[R] B
  /-- The differential of `M`. -/
  dM : M →ₗ[R] M
  /-- The sign of the degree. -/
  parity : A →ₗ[R] A
  /-- The product. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The action. -/
  act : A →ₗ[R] M →ₗ[R] M
  /-- The inclusion. -/
  incl : B →ₗ[R] M
  /-- The retraction. -/
  retr : M →ₗ[R] B
  /-- The contracting homotopy. -/
  htpy : M →ₗ[R] M
  parity_dA : ∀ a, parity (dA a) = -dA (parity a)
  parity_mul : ∀ a b, parity (mul a b) = mul (parity a) (parity b)
  act_mul : ∀ a b z, act (mul a b) z = act a (act b z)
  dM_act : ∀ a z, dM (act a z) = act (dA a) z + act (parity a) (dM z)
  dM_incl : ∀ y, dM (incl y) = incl (dB y)
  dB_retr : ∀ z, dB (retr z) = retr (dM z)
  dM_htpy : ∀ z, dM (htpy z) = incl (retr z) - z - htpy (dM z)

namespace TransferData

variable {R : Type u} [CommRing R] {A B M : Type v} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M] (D : TransferData R A B M)

/-- The parity applied `n` times. -/
def twist : ℕ → A →ₗ[R] A
  | 0 => LinearMap.id
  | n + 1 => D.parity ∘ₗ twist n

/-- The nested operation of `n + 1` elements. -/
def nested : ℕ → (ℕ → A) → B →ₗ[R] M
  | 0, a => D.act (a 0) ∘ₗ D.incl
  | n + 1, a => D.act (D.twist (n + 1) (a 0)) ∘ₗ D.htpy ∘ₗ nested n fun i => a (i + 1)

/-- The transferred operation of `n` elements; without elements, the differential. -/
def operation : ℕ → (ℕ → A) → B →ₗ[R] B
  | 0, _ => D.dB
  | n + 1, a => D.retr ∘ₗ D.nested n a

/-- The nested operations only see their own inputs. -/
theorem nested_congr {n : ℕ} {a b : ℕ → A} (h : ∀ i ≤ n, a i = b i) :
    D.nested n a = D.nested n b := by
  induction n generalizing a b with
  | zero => simp [nested, h 0 le_rfl]
  | succ n ih => rw [nested, nested, h 0 (Nat.zero_le _), ih fun i hi => h (i + 1) (by omega)]

/-- The operations only see their own inputs. -/
theorem operation_congr {n : ℕ} {a b : ℕ → A} (h : ∀ i < n, a i = b i) :
    D.operation n a = D.operation n b := by
  cases n with
  | zero => rfl
  | succ n => rw [operation, operation, D.nested_congr fun i hi => h i (by omega)]

/-- The twist of an element with a parity. -/
theorem twist_apply {p : ℕ} {a : A} (h : D.parity a = (-1 : R) ^ p • a) (n : ℕ) :
    D.twist n a = (-1 : R) ^ (n * p) • a := by
  induction n with
  | zero => simp [twist]
  | succ n ih =>
    rw [twist, LinearMap.comp_apply, ih, map_smul, h, smul_smul]
    ring_nf

/-- The twist of a differential. -/
theorem dA_twist (n : ℕ) (a : A) : D.dA (D.twist n a) = (-1 : R) ^ n • D.twist n (D.dA a) := by
  induction n with
  | zero => simp [twist]
  | succ n ih =>
    have := D.parity_dA (D.twist n a)
    rw [ih, map_smul] at this
    rw [twist, LinearMap.comp_apply, LinearMap.comp_apply, pow_succ, mul_neg_one, neg_smul, this,
      neg_neg]

/-- The twist is multiplicative. -/
theorem twist_mul (n : ℕ) (a b : A) :
    D.twist n (D.mul a b) = D.mul (D.twist n a) (D.twist n b) := by
  induction n with
  | zero => simp [twist]
  | succ n ih => simp [twist, ih, D.parity_mul]

/-- The tuple with the entries `i` and `i + 1` replaced by their product. -/
def contract (i : ℕ) (a : ℕ → A) (k : ℕ) : A :=
  if k < i then a k else if k = i then D.mul (a i) (a (i + 1)) else a (k + 1)

/-- The tail of a contraction after the head. -/
theorem contract_succ (i : ℕ) (a : ℕ → A) :
    (fun k => D.contract (i + 1) a (k + 1)) = D.contract i fun k => a (k + 1) := by
  funext k
  simp only [contract, Nat.succ_lt_succ_iff, Nat.succ_inj]

/-- The head of a later contraction. -/
theorem contract_succ_zero (i : ℕ) (a : ℕ → A) : D.contract (i + 1) a 0 = a 0 := by
  simp [contract]

/-- The first contraction at its head. -/
theorem contract_zero_zero (a : ℕ → A) : D.contract 0 a 0 = D.mul (a 0) (a 1) := by
  simp [contract]

/-- The tail of the first contraction. -/
theorem contract_zero_succ (a : ℕ → A) :
    (fun k => D.contract 0 a (k + 1)) = fun k => a (k + 1 + 1) := by
  funext k
  simp [contract]

/-- The sum of the first `i` degrees. -/
def degreeSum (p : ℕ → ℕ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range i, p l

/-- The first degree can be split off. -/
theorem degreeSum_succ (p : ℕ → ℕ) (i : ℕ) :
    degreeSum p (i + 1) = p 0 + degreeSum (fun l => p (l + 1)) i := by
  rw [degreeSum, Finset.sum_range_succ', add_comm]
  rfl

/-- The terms with a differentiated input. -/
def diffTerm (n : ℕ) (p : ℕ → ℕ) (a : ℕ → A) (y : B) : M :=
  (-1 : R) ^ (n + 1) • ∑ i ∈ Finset.range (n + 1),
    (-1 : R) ^ degreeSum p i • D.nested n (Function.update a i (D.dA (a i))) y

/-- The term with a differentiated module element. -/
def endTerm (n : ℕ) (p : ℕ → ℕ) (a : ℕ → A) (y : B) : M :=
  (-1 : R) ^ (n + 1 + degreeSum p (n + 1)) • D.nested n a (D.dB y)

/-- The terms with an inner operation on the module element. -/
def innerTerm (n : ℕ) (p : ℕ → ℕ) (a : ℕ → A) (y : B) : M :=
  ∑ r ∈ Finset.range n, (-1 : R) ^ (r + 1 + (n + 1 - r) * degreeSum p (r + 1)) •
    D.nested r a (D.operation (n - r) (fun i => a (r + 1 + i)) y)

/-- The terms with a product of neighbouring inputs. -/
def mulTerm : ℕ → (ℕ → A) → B → M
  | 0, _, _ => 0
  | n + 1, a, y => ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i • D.nested n (D.contract i a) y

section step

variable {p : ℕ → ℕ} {a : ℕ → A} (ha : D.parity (a 0) = (-1 : R) ^ p 0 • a 0) (n : ℕ) (y : B)

include ha

/-- A nested operation with the head split off. -/
theorem nested_succ_apply {k : ℕ} {b : ℕ → A} (hb : b 0 = a 0) (z : B) :
    D.nested (k + 1) b z =
      (-1 : R) ^ ((k + 1) * p 0) • D.act (a 0) (D.htpy (D.nested k (fun i => b (i + 1)) z)) := by
  rw [nested, hb, LinearMap.comp_apply, LinearMap.comp_apply, D.twist_apply ha, map_smul,
    LinearMap.smul_apply]

/-- The recursion of the terms with a differentiated input. -/
theorem diffTerm_succ :
    D.diffTerm (n + 1) p a y =
      (-1 : R) ^ n • D.nested (n + 1) (Function.update a 0 (D.dA (a 0))) y -
        (-1 : R) ^ (n * p 0) • D.act (a 0) (D.htpy
          (D.diffTerm n (fun i => p (i + 1)) (fun i => a (i + 1)) y)) := by
  have e : ∀ i, D.nested (n + 1) (Function.update a (i + 1) (D.dA (a (i + 1)))) y =
      (-1 : R) ^ ((n + 1) * p 0) • D.act (a 0) (D.htpy (D.nested n
        (Function.update (fun i => a (i + 1)) i (D.dA (a (i + 1)))) y)) := fun i => by
    rw [D.nested_succ_apply ha (by simp [Function.update])]
    have hf : (fun j => Function.update a (i + 1) (D.dA (a (i + 1))) (j + 1)) =
        Function.update (fun i => a (i + 1)) i (D.dA (a (i + 1))) := funext fun j => by
      simp [Function.update_apply]
    rw [hf]
  simp only [diffTerm]
  rw [Finset.sum_range_succ' (n := n + 1)]
  simp only [map_smul, map_sum, Finset.smul_sum, smul_smul, smul_add, e]
  rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_smul]
    congr 1
    rw [degreeSum_succ, pow_add, ← pow_add, add_mul n 1 (p 0), one_mul]
    simp only [pow_add, pow_one]
    have h2 : ((-1 : R) ^ p 0) * (-1) ^ p 0 = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : R) ^ n * (-1) ^ (n * p 0) *
      (-1) ^ degreeSum (fun l => p (l + 1)) i) * h2
  · congr 1
    simp [degreeSum, pow_succ]

/-- The recursion of the term with a differentiated module element. -/
theorem endTerm_succ :
    D.endTerm (n + 1) p a y =
      -((-1 : R) ^ (n * p 0) • D.act (a 0) (D.htpy
        (D.endTerm n (fun i => p (i + 1)) (fun i => a (i + 1)) y))) := by
  simp only [endTerm]
  rw [D.nested_succ_apply ha rfl, degreeSum_succ p (n + 1), map_smul, map_smul, smul_smul,
    smul_smul, ← neg_smul]
  congr 1
  simp only [pow_add, add_mul, one_mul, pow_one]
  have h2 : ((-1 : R) ^ p 0) * (-1) ^ p 0 = 1 := by rw [← mul_pow]; simp
  linear_combination ((-1 : R) ^ n * (-1) ^ (n * p 0) *
    (-1) ^ degreeSum (fun l => p (l + 1)) (n + 1)) * h2

/-- The recursion of the terms with an inner operation. -/
theorem innerTerm_succ :
    D.innerTerm (n + 1) p a y =
      -((-1 : R) ^ (n * p 0) • D.act (a 0) (D.htpy
        (D.innerTerm n (fun i => p (i + 1)) (fun i => a (i + 1)) y))) -
        (-1 : R) ^ (n * p 0) • D.act (a 0) (D.incl (D.retr
          (D.nested n (fun i => a (i + 1)) y))) := by
  simp only [innerTerm]
  rw [Finset.sum_range_succ' (n := n), sub_eq_add_neg]
  congr 1
  · simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < n := Finset.mem_range.1 hr
    rw [D.nested_succ_apply ha rfl, smul_smul, ← neg_smul,
      show n + 1 - (r + 1) = n - r by omega, show n + 1 + 1 - (r + 1) = n + 1 - r by omega]
    have he : (fun i => a (r + 1 + 1 + i)) = fun i => a (r + 1 + i + 1) :=
      funext fun i => congrArg a (by omega)
    rw [he]
    congr 1
    rw [degreeSum_succ p (r + 1), mul_add]
    obtain ⟨d, rfl⟩ : ∃ d, n = r + d := ⟨n - r, by omega⟩
    rw [show r + d + 1 - r = d + 1 by omega]
    simp only [pow_add, add_mul, one_mul, pow_one]
    have h2 : ((-1 : R) ^ p 0) * (-1) ^ p 0 = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : R) ^ r * (-1) ^ (r * p 0) * (-1) ^ (d * p 0) *
      (-1) ^ (d * degreeSum (fun l => p (l + 1)) (r + 1)) *
      (-1) ^ degreeSum (fun l => p (l + 1)) (r + 1)) * h2
  · rw [← neg_smul]
    simp only [nested, operation, LinearMap.comp_apply, Nat.sub_zero]
    rw [show (fun i => a (0 + 1 + i)) = fun i => a (i + 1) from
      funext fun i => congrArg a (by omega)]
    congr 1
    rw [degreeSum, Finset.sum_range_one]
    simp only [pow_add, add_mul, one_mul, pow_one]
    have h2 : ((-1 : R) ^ p 0) * (-1) ^ p 0 = 1 := by rw [← mul_pow]; simp
    linear_combination (-((-1 : R) ^ (n * p 0))) * h2

/-- The recursion of the terms with a product. -/
theorem mulTerm_succ :
    D.mulTerm (n + 1) a y =
      (-1 : R) ^ (n * p 0) • D.act (a 0) (D.nested n (fun i => a (i + 1)) y) -
        (-1 : R) ^ (n * p 0) • D.act (a 0) (D.htpy
          (D.mulTerm n (fun i => a (i + 1)) y)) := by
  have head : D.nested n (D.contract 0 a) y =
      (-1 : R) ^ (n * p 0) • D.act (a 0) (D.nested n (fun i => a (i + 1)) y) := by
    cases n with
    | zero => simp [nested, D.contract_zero_zero, D.act_mul]
    | succ m =>
      simp only [nested, LinearMap.comp_apply, D.contract_zero_zero, D.contract_zero_succ,
        D.twist_mul, D.act_mul, D.twist_apply ha, map_smul, LinearMap.smul_apply, zero_add]
  simp only [mulTerm]
  rw [Finset.sum_range_succ' (n := n), sub_eq_neg_add]
  congr 1
  · cases n with
    | zero => simp
    | succ m =>
      simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.nested_succ_apply ha (D.contract_succ_zero i a), D.contract_succ, smul_smul, ← neg_smul]
      congr 1
      rw [pow_succ]
      ring
  · rw [pow_zero, one_smul, head]

end step

/-- **The transfer identity**: the differential of a nested operation is cancelled by the terms
with a differentiated input, with an inner operation and with a product. -/
theorem nested_relation (n : ℕ) (p : ℕ → ℕ) (a : ℕ → A)
    (ha : ∀ i, D.parity (a i) = (-1 : R) ^ p i • a i) (y : B) :
    D.dM (D.nested n a y) + D.diffTerm n p a y + D.endTerm n p a y + D.innerTerm n p a y +
      D.mulTerm n a y = 0 := by
  induction n generalizing p a with
  | zero =>
    simp [diffTerm, endTerm, innerTerm, mulTerm, nested, degreeSum, D.dM_act, D.dM_incl, ha 0,
      pow_succ, pow_add]
  | succ n ih =>
    have h := ih (fun i => p (i + 1)) (fun i => a (i + 1)) fun i => ha (i + 1)
    rw [D.diffTerm_succ (ha 0), D.endTerm_succ (ha 0), D.innerTerm_succ (ha 0),
      D.mulTerm_succ (ha 0)]
    have e0 : D.nested (n + 1) (Function.update a 0 (D.dA (a 0))) y =
        D.act (D.twist (n + 1) (D.dA (a 0))) (D.htpy (D.nested n (fun i => a (i + 1)) y)) := by
      simp [nested, Function.update]
    have e1 : D.parity (D.twist (n + 1) (a 0)) = (-1 : R) ^ (n * p 0) • a 0 := by
      rw [← LinearMap.comp_apply, ← twist, D.twist_apply (ha 0)]
      congr 1
      simp [add_mul, pow_add, mul_assoc, ← mul_pow]
    rw [nested, LinearMap.comp_apply, LinearMap.comp_apply, D.dM_act, D.dA_twist, e0, e1,
      map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, D.dM_htpy]
    have h' : D.dM (D.nested n (fun i => a (i + 1)) y) =
        -(D.diffTerm n (fun i => p (i + 1)) (fun i => a (i + 1)) y +
          D.endTerm n (fun i => p (i + 1)) (fun i => a (i + 1)) y +
          D.innerTerm n (fun i => p (i + 1)) (fun i => a (i + 1)) y +
          D.mulTerm n (fun i => a (i + 1)) y) := by
      rw [← sub_eq_zero, ← h]
      abel
    rw [h']
    simp only [map_neg, map_add, map_sub, smul_sub, smul_add, smul_neg, pow_succ, mul_neg,
      mul_one, neg_smul]
    abel

/-- **The relation of the transferred operations**, on inputs indexed by the natural numbers. -/
theorem operation_relation (n : ℕ) (p : ℕ → ℕ) (a : ℕ → A)
    (ha : ∀ i, D.parity (a i) = (-1 : R) ^ p i • a i) (y : B) :
    (∑ r ∈ Finset.range (n + 2), (-1 : R) ^ (r + (n + 2 - r) * degreeSum p r) •
        D.operation r a (D.operation (n + 1 - r) (fun i => a (r + i)) y)) +
      (-1 : R) ^ (n + 1) • (∑ i ∈ Finset.range (n + 1), (-1 : R) ^ degreeSum p i •
        D.operation (n + 1) (Function.update a i (D.dA (a i))) y) +
      (∑ i ∈ Finset.range n, (-1 : R) ^ i • D.operation n (D.contract i a) y) = 0 := by
  have h := congrArg D.retr (D.nested_relation n p a ha y)
  rw [map_zero, map_add, map_add, map_add, map_add, ← D.dB_retr] at h
  rw [← h]
  have hmul : D.retr (D.mulTerm n a y) =
      ∑ i ∈ Finset.range n, (-1 : R) ^ i • D.operation n (D.contract i a) y := by
    cases n with
    | zero => simp [mulTerm]
    | succ n => simp [mulTerm, map_sum, operation]
  rw [hmul]
  congr 1
  rw [Finset.sum_range_succ' (n := n + 1), Finset.sum_range_succ (n := n)]
  simp only [innerTerm, endTerm, diffTerm, map_sum, map_smul, operation, LinearMap.comp_apply,
    Nat.sub_zero, Nat.sub_self, zero_add, Nat.add_sub_add_right, degreeSum, Finset.range_zero,
    Finset.sum_empty, mul_zero, pow_zero, one_smul]
  have e : n + 2 - (n + 1) = 1 := by omega
  have hs : ∀ r : ℕ, n + 2 - (r + 1) = n + 1 - r := fun r => by omega
  simp only [e, hs, one_mul]
  abel

end TransferData

end FieldTheoryResults.BlobAction

end

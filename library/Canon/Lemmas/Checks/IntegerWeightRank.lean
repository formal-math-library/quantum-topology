/-
The ranks of the categories of the quantum groups of type `A` and of their subcategories of
integer weights.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights
import Canon.Lemmas.Tilting.LowRank.IntegerWeightRank
import Mathlib.Data.Sym.Card

/-!
# The ranks of the subcategories of integer weights in type `A`

The weights of the Weyl alcove of `A_n` at the level `k` are the tuples of `n + 1` natural numbers
with sum `k`, the first of which is left out.  A weight lies in the root lattice when the sum of
its coordinates, the `i`-th one multiplied by `i`, is divisible by `n + 1`.  A rotation of the
tuple adds `k` to this sum, so for `k` prime to `n + 1` the root lattice contains one in `n + 1` of
the weights.  These are the ranks in the table of Rowell, Stong and Wang.

## Main statements

* `Checks.IntegerWeightRank.rank_typeA`: the category of the quantum group of type `A_n` at the
  level `k` has `(k + n).choose k` classes of simple objects.
* `Checks.IntegerWeightRank.succ_mul_rank_integerWeight_typeA`: for `k` prime to `n + 1` its
  subcategory of integer weights has `(k + n).choose k / (n + 1)` of them.
-/

namespace Checks.IntegerWeightRank

open Finset QuantumGroup QuantumGroup.CartanDatum Tilting

variable {n : ℕ}

/-- The number of tuples of `n + 1` natural numbers with sum `k`. -/
theorem card_tuples (n k : ℕ) :
    Nat.card {a : Fin (n + 1) → ℕ // ∑ i, a i = k} = (k + n).choose k := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (n + 1)) k), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- The class of a tuple modulo `n + 1`: the sum of its entries, each multiplied by its place. -/
def congruenceClass (a : Fin (n + 1) → ℕ) : ZMod (n + 1) :=
  ∑ i : Fin (n + 1), (i : ℕ) * (a i : ZMod (n + 1))

/-- A rotation of a tuple adds the sum of its entries to its class. -/
theorem congruenceClass_rotate (a : Fin (n + 1) → ℕ) :
    congruenceClass (a ∘ (finRotate (n + 1)).symm) =
      congruenceClass a + ((∑ i, a i : ℕ) : ZMod (n + 1)) := by
  rw [congruenceClass, ← Equiv.sum_comp (finRotate (n + 1)), congruenceClass, Nat.cast_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Equiv.symm_apply_apply, finRotate_apply, Fin.val_add,
    ZMod.natCast_mod, Nat.cast_add, add_mul, Fin.val_one', ZMod.natCast_mod, Nat.cast_one, one_mul]

/-- If `k` is prime to `n + 1`, one in `n + 1` of the tuples with sum `k` has class `0`. -/
theorem succ_mul_card_congruenceClass_eq_zero {k : ℕ} (h : (n + 1).Coprime k) :
    (n + 1) * Nat.card {a : {a : Fin (n + 1) → ℕ // ∑ i, a i = k} // congruenceClass a.1 = 0} =
      (k + n).choose k := by
  let S := {a : Fin (n + 1) → ℕ // ∑ i, a i = k}
  let c : S → ZMod (n + 1) := fun a => congruenceClass a.1
  have : Finite S := Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) k)
  let e : S ≃ S := (Equiv.arrowCongr (finRotate (n + 1)) (Equiv.refl ℕ)).subtypeEquiv fun a =>
    (Equiv.sum_comp (finRotate (n + 1)).symm a).symm ▸ Iff.rfl
  have he (a : S) : c (e a) = c a + k := by
    refine (congruenceClass_rotate a.1).trans ?_
    rw [a.2]
  have hz (m : ℕ) : Nat.card {a // c a = m * k} = Nat.card {a // c a = 0} := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih]
      refine (Nat.card_congr (e.subtypeEquiv fun a => ?_)).symm
      rw [he, Nat.cast_succ, add_mul, one_mul, add_left_inj]
  have hall (z : ZMod (n + 1)) : Nat.card {a // c a = z} = Nat.card {a // c a = 0} := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m * k : ZMod (n + 1)) = z :=
      ⟨(z * (k : ZMod (n + 1))⁻¹).val, by
        rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (k : ZMod (n + 1)),
          ZMod.coe_mul_inv_eq_one k h.symm, mul_one]⟩
    rw [← hm, hz]
  rw [← card_tuples, ← Nat.card_congr (Equiv.sigmaFiberEquiv c), Nat.card_sigma,
    Fintype.sum_congr _ _ hall, sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- The weight of the combination of the simple roots of `A_n` with the coefficients
`B 1, …, B n`, where `B 0 = B (n + 1) = 0`. -/
theorem toWeight_typeA (B : ℕ → ℤ) (h0 : B 0 = 0) (hn : B (n + 1) = 0) (i : Fin n) :
    (typeA n).toWeight (fun j : Fin n => B (j + 1)) i = 2 * B (i + 1) - B i - B (i + 2) := by
  have hi := i.isLt
  have h (j : Fin n) : B (j + 1) * (typeA n).cartan i j =
      (if (j : ℕ) = i then 2 * B (j + 1) else 0) - (if (j : ℕ) = i + 1 then B (j + 1) else 0) -
        (if (i : ℕ) = 0 then 0 else if (j : ℕ) = i - 1 then B (j + 1) else 0) := by
    have hc : (typeA n).cartan i j =
        if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := rfl
    simp only [hc, Fin.ext_iff]
    split_ifs <;> omega
  have h1 : (if (i : ℕ) + 1 < n then B (i + 1 + 1) else 0) = B (i + 2) := by
    split_ifs with hlt
    · rfl
    · rw [show (i : ℕ) + 2 = n + 1 by omega, hn]
  have h2 : ∑ j : Fin n, (if (i : ℕ) = 0 then 0 else if (j : ℕ) = i - 1 then B (j + 1) else 0) =
      B i := by
    split_ifs with hi0
    · rw [hi0, h0, sum_const_zero]
    · rw [sum_boole_val (f := fun j => B (j + 1)), if_pos (by omega), Nat.sub_add_cancel (by omega)]
  rw [toWeight_apply, Fintype.sum_congr _ _ h, sum_sub_distrib, sum_sub_distrib, h2,
    sum_boole_val (f := fun j => 2 * B (j + 1)), sum_boole_val (f := fun j => B (j + 1)), h1,
    if_pos hi]
  ring

/-- The sum of the second differences of a sequence, each multiplied by its place. -/
theorem sum_succ_mul_difference (B : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℤ) + 1) * (2 * B (i + 1) - B i - B (i + 2)) =
      (n + 1) * B n - n * B (n + 1) - B 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- A weight of `A_n` lies in the root lattice if and only if the sum of its coordinates, the
`i`-th one multiplied by `i`, is divisible by `n + 1`. -/
theorem mem_closure_range_simpleRoot_typeA_iff (x : Fin n → ℤ) :
    x ∈ AddSubgroup.closure (Set.range (typeA n).simpleRoot) ↔
      ((n : ℤ) + 1) ∣ ∑ i : Fin n, ((i : ℤ) + 1) * x i := by
  rw [mem_addSubgroup_closure_range_simpleRoot_iff]
  constructor
  · rintro ⟨β, rfl⟩
    let B : ℕ → ℤ := fun m => if h : 0 < m ∧ m ≤ n then β ⟨m - 1, by omega⟩ else 0
    have hB : β = fun j : Fin n => B (j + 1) := by
      funext j
      simp [B, Nat.succ_le_of_lt j.isLt]
    have hn : B (n + 1) = 0 := by simp [B]
    rw [hB, Fintype.sum_congr _ _ fun i : Fin n =>
      congrArg (((i : ℤ) + 1) * ·) (toWeight_typeA B rfl hn i),
      Fin.sum_univ_eq_sum_range fun i => ((i : ℤ) + 1) * (2 * B (i + 1) - B i - B (i + 2)),
      sum_succ_mul_difference, hn, mul_zero, sub_zero, show B 0 = 0 from rfl, sub_zero]
    exact dvd_mul_right _ _
  · rintro ⟨s, hs⟩
    let X : ℕ → ℤ := fun l => if h : l < n then x ⟨l, h⟩ else 0
    have hX (i : Fin n) : X i = x i := dif_pos i.isLt
    have hXn : X n = 0 := dif_neg (lt_irrefl n)
    let P : ℕ → ℤ := fun m => ∑ l ∈ range m, X l
    let Q : ℕ → ℤ := fun m => ∑ l ∈ range m, l * X l
    have hP (m : ℕ) : P (m + 1) = P m + X m := sum_range_succ _ _
    have hQ (m : ℕ) : Q (m + 1) = Q m + m * X m := sum_range_succ _ _
    have hs' : Q n + P n = (n + 1) * s := by
      rw [← hs, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range fun i => i * X i + X i]
      exact sum_congr rfl fun i _ => by rw [hX]; ring
    let B : ℕ → ℤ := fun m => m * (P n - s) - (m - 1) * P m + Q m
    refine ⟨fun j => B (j + 1), funext fun i => ?_⟩
    rw [toWeight_typeA B (by simp [B, P, Q]) ?_ i, ← hX]
    · simp only [B, hP, hQ]
      push_cast
      ring
    · simp only [B, hP, hQ, hXn]
      push_cast
      linear_combination hs'

/-- The weights of the Weyl alcove of `A_n` at the level `k` are the tuples of `n + 1` natural
numbers with sum `k`, without their first entries. -/
noncomputable def alcoveEquiv (hn : 1 ≤ n) (k : ℕ) :
    {a : Fin (n + 1) → ℕ // ∑ i, a i = k} ≃ (typeA n).alcove (k + n + 1) := by
  have hsum (a : Fin (n + 1) → ℕ) (ha : ∑ i, a i = k) :
      (a 0 : ℤ) + ∑ i : Fin n, (a i.succ : ℤ) = k := by
    rw [← ha, Fin.sum_univ_succ]
    push_cast
    rfl
  refine Equiv.ofBijective (fun a => ⟨fun i => (a.1 i.succ : ℤ), ?_⟩) ⟨?_, ?_⟩
  · have := hsum a.1 a.2
    refine (mem_alcove_typeA hn _ _).2 ⟨fun i => Int.natCast_nonneg _, ?_⟩
    push_cast
    omega
  · intro a b hab
    have hab' (i : Fin n) : a.1 i.succ = b.1 i.succ :=
      Int.natCast_inj.1 (congrFun (congrArg Subtype.val hab) i)
    have ha := hsum a.1 a.2
    have hb := hsum b.1 b.2
    simp only [hab'] at ha
    exact Subtype.ext (funext (Fin.cases (by omega) hab'))
  · rintro ⟨x, hx⟩
    obtain ⟨h0, hlt⟩ := (mem_alcove_typeA hn _ _).1 hx
    have hx₀ (i : Fin n) : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (h0 i)
    push_cast at hlt
    refine ⟨⟨Fin.cons (k - ∑ i, x i).toNat fun i => (x i).toNat, ?_⟩, Subtype.ext (funext hx₀)⟩
    zify
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hx₀]
    omega

/-- The class of a tuple is `0` if and only if its weight lies in the root lattice. -/
theorem congruenceClass_eq_zero_iff (hn : 1 ≤ n) {k : ℕ}
    (a : {a : Fin (n + 1) → ℕ // ∑ i, a i = k}) :
    congruenceClass a.1 = 0 ↔
      (alcoveEquiv hn k a).1 ∈ AddSubgroup.closure (Set.range (typeA n).simpleRoot) := by
  have h (i : Fin n) : (alcoveEquiv hn k a).1 i = a.1 i.succ := rfl
  rw [mem_closure_range_simpleRoot_typeA_iff, congruenceClass, Fin.sum_univ_succ, ← Nat.cast_succ,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [h]

/-- The parameter of the level `k` in type `A_n` has a square of order `k + n + 1`. -/
theorem orderOf_levelRMatrixRoot_typeA (hn : 1 ≤ n) (k : ℕ) :
    orderOf (((typeA n).levelRMatrixRoot k ^ (typeA n).index) ^ 2) = k + n + 1 := by
  rw [(isSimple_typeA hn).orderOf_levelRMatrixRoot_zpow_index_sq k, typeA_lacingNumber hn,
    typeA_dualCoxeterNumber, one_mul, add_assoc]

/-- The category of the quantum group of type `A_n` at the level `k` has `(k + n).choose k` simple
objects up to isomorphism. -/
theorem rank_typeA (hn : 1 ≤ n) (k : ℕ) :
    TensorCat.rank (quantumGroupCategory (typeA n)
      ((typeA n).levelRMatrixRoot k ^ (typeA n).index)) = (k + n).choose k := by
  have ho := orderOf_levelRMatrixRoot_typeA hn k
  rw [quantumGroupCategory.rank_eq_ncard_alcove_of_lacingNumber_eq_one (typeA n) _
    (isSimple_typeA hn) (typeA_lacingNumber hn) (by rw [typeA_dualCoxeterNumber, ho]; omega), ho,
    ← card_tuples, Nat.card_congr (alcoveEquiv hn k), Nat.card_coe_set_eq]

/-- For `k` prime to `n + 1`, the objects with integer weights of the category of the quantum group
of type `A_n` at the level `k` account for one in `n + 1` of its simple objects. -/
theorem succ_mul_rank_integerWeight_typeA (hn : 1 ≤ n) {k : ℕ} (h : (n + 1).Coprime k) :
    (n + 1) * TensorCat.rank (quantumGroupCategory.integerWeight (typeA n)
      ((typeA n).levelRMatrixRoot k ^ (typeA n).index)).FullSubcategory = (k + n).choose k := by
  have ho := orderOf_levelRMatrixRoot_typeA hn k
  rw [quantumGroupCategory.rank_integerWeight (typeA n) _ (isSimple_typeA hn)
    (fun hd => absurd (by rw [typeA_lacingNumber hn]; exact one_dvd _) hd)
    (fun _ => by rw [typeA_lacingNumber hn, typeA_dualCoxeterNumber, ho, Nat.div_one]; omega), ho,
    ← succ_mul_card_congruenceClass_eq_zero h,
    Nat.card_congr ((alcoveEquiv hn k).subtypeEquiv
      (q := fun x => x.1 ∈ AddSubgroup.closure (Set.range (typeA n).simpleRoot))
      (congruenceClass_eq_zero_iff hn)),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)]
  rfl

end Checks.IntegerWeightRank

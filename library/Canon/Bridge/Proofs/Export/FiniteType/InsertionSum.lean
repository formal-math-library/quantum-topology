import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass

/-!
# Products of differences as alternating sums over subsets

The class of a braid followed by factors braid minus one is the alternating sum, over the sets
of factors kept, of the classes of the braid followed by the ordered product of those kept.

## Main results

* `Export.classMap_mul_prod_sub_one`: the expansion.
-/

noncomputable section

namespace Export

open Canon.BraidGroup MonoidAlgebra

/-- The ordered product of the members of a family that a mask keeps. -/
def keptProd {G : Type*} [Monoid G] {d : ℕ} (b : Fin d → G) (S : Finset (Fin d)) : G :=
  (List.ofFn fun i => if i ∈ S then b i else 1).prod

/-- A set of `Fin (d + 1)` is the choice at `0` and a set of `Fin d`. -/
def consFinsetEquiv (d : ℕ) : Bool × Finset (Fin d) ≃ Finset (Fin (d + 1)) where
  toFun p := if p.1 then insert 0 (p.2.map (Fin.succEmb d)) else p.2.map (Fin.succEmb d)
  invFun S := (decide (0 ∈ S), Finset.univ.filter fun i => i.succ ∈ S)
  left_inv p := by
    obtain ⟨b, T⟩ := p
    cases b <;> simp [Fin.succ_ne_zero]
  right_inv S := by
    ext i
    induction i using Fin.cases with
    | zero => by_cases h : 0 ∈ S <;> simp [h, Fin.succ_ne_zero]
    | succ i => by_cases h : 0 ∈ S <;> simp [h, Fin.succ_ne_zero]

/-- A product of differences from one, expanded over the sets of factors kept. -/
theorem prod_ofFn_sub_one {A : Type*} [Ring A] {d : ℕ} (a : Fin d → A) :
    (List.ofFn fun i => a i - 1).prod =
      ∑ S : Finset (Fin d), (-1 : ℤ) ^ (d - S.card) • keptProd a S := by
  induction d with
  | zero => simp [keptProd]
  | succ d ih =>
    have hc : ∀ (b : Bool) (T : Finset (Fin d)), (consFinsetEquiv d (b, T)).card =
        (if b then 1 else 0) + T.card := fun b T => by
      cases b <;> simp [consFinsetEquiv, Fin.succ_ne_zero, add_comm]
    have hk : ∀ (b : Bool) (T : Finset (Fin d)), keptProd a (consFinsetEquiv d (b, T)) =
        (if b then a 0 else 1) * keptProd (fun i => a i.succ) T := fun b T => by
      cases b <;> simp [keptProd, consFinsetEquiv, List.ofFn_succ, Fin.succ_ne_zero]
    rw [List.ofFn_succ, List.prod_cons, ih fun i => a i.succ, ← (consFinsetEquiv d).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun T _ => ?_
    · rw [hc, hk, if_pos rfl, if_pos rfl, mul_smul_comm, show d + 1 - (1 + T.card) = d - T.card by
        omega]
    · have hT : T.card ≤ d := by simpa using T.card_le_univ
      rw [hc, hk, show d + 1 - ((if false then 1 else 0) + T.card) = d - T.card + 1 by
        simp only [Bool.false_eq_true, if_false]; omega, pow_succ]
      simp

/-- **Expansion.** The class of `β ∏ (b i - 1)` is the alternating sum of the classes of `β`
followed by the kept factors. -/
theorem classMap_mul_prod_sub_one {n d : ℕ} (φ : Fin n → ℤ) (β : Canon.BraidGroup n)
    (b : Fin d → Canon.BraidGroup n) :
    classMap n φ (of ℚ _ β * (List.ofFn fun i => of ℚ _ (b i) - 1).prod) =
      ∑ S : Finset (Fin d), (-1 : ℚ) ^ (d - S.card) • closureClass (β * keptProd b S) φ := by
  rw [prod_ofFn_sub_one, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : keptProd (fun i => of ℚ (Canon.BraidGroup n) (b i)) S = of ℚ _ (keptProd b S) := by
    rw [keptProd, keptProd, map_list_prod, List.map_ofFn]
    exact congrArg _ (congrArg _ (funext fun i => by
      show _ = of ℚ _ (if i ∈ S then b i else 1)
      split_ifs <;> simp [MonoidAlgebra.one_def]))
  rw [h, mul_smul_comm, ← map_mul, map_zsmul, classMap_of, ← Int.cast_smul_eq_zsmul ℚ]
  norm_num

end Export

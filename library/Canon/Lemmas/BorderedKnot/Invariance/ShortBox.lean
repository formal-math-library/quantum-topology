/-
Box products with an outer bimodule that has short operations.
-/
import Canon.Lemmas.BorderedKnot.BoxStructure

/-!
# Box products with short operations

When the operations of the outer bimodule take at most one input or at most two, the operations
of a box product are short sums: the outer operation without input, the outer operation on an
output of the inner one, and the outer operation on the outputs of two consecutive inner ones.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.box_op_of_length_one`: at most one input.
* `BorderedKnot.DAOperations.box_op_of_length_two`: at most two inputs.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra Coefficients Finsupp Filter

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- A linear extension, through the coefficients. -/
theorem toFinsupp_extend {m k n l : ℕ} {S T : Finset ℕ}
    (f : PureElement m k S → SliceAlgebra n l T) (a : SliceAlgebra m k S) :
    toFinsupp (extend f a) = spread (fun x => toFinsupp (f x)) (toFinsupp a) := by
  induction a using SliceAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single p r => simp [map_smul, spread]

/-- The outer bimodule on the outputs of steps, at one generator. -/
theorem sliceAt_thenOp (g : X.Gen) (q : X.Gen × Y.Gen)
    (r : List (PureElement m₂ k₂ S₂) × Y.Gen) :
    sliceAt q (thenOp X.opSum g r) =
      if r.2 = q.2 then toFinsupp (X.op g r.1 q.1) else 0 := by
  obtain ⟨q1, q2⟩ := q
  simp only [thenOp, DAOperations.opSum, Finsupp.mapDomain_finsetSum, ← Finsupp.mapDomain_comp,
    map_sum, Function.comp_def]
  by_cases hp : r.2 = q2
  · subst hp
    rw [if_pos rfl, Finset.sum_eq_single q1 (fun y _ hy => by simp [sliceAt_mapDomain, hy])
      (by simp)]
    simp [sliceAt_mapDomain]
  · rw [if_neg hp]
    exact Finset.sum_eq_zero fun y _ => by simp [sliceAt_mapDomain, hp]

/-- The part of an operation of a box product in which the inner bimodule does not act. -/
theorem sliceAt_term_zero (p q : X.Gen × Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    sliceAt q (term X.opSum Y.opSum 0 p as) =
      toFinsupp (if as = [] ∧ p.2 = q.2 then X.op p.1 [] q.1 else 0) := by
  by_cases has : as = []
  · subst has
    simp only [term, iterate, if_true, spread_single, sliceAt_thenOp, true_and]
    split_ifs <;> simp
  · simp [term, iterate, has]

/-- One more step of the inner bimodule, at one generator. -/
theorem sliceAt_term_succ (n : ℕ) (p q : X.Gen × Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    sliceAt q (term X.opSum Y.opSum (n + 1) p as) =
      splitSum (fun u v => ∑ z : Y.Gen, toFinsupp (extend (fun b => toFinsupp.symm
        (sliceAt q (spread (thenOp X.opSum p.1)
          (mapDomain (consFst b) (iterate Y.opSum n z v))))) (Y.op p.2 u z))) as := by
  rw [term, iterate_succ, spread_splitSum]
  refine (map_splitSum (sliceAt q).toAddMonoidHom _ as).trans (splitSum_congr as fun u v => ?_)
  rw [LinearMap.toAddMonoidHom_coe, spread_spread, spread_opSum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [toFinsupp_extend]
  simp [spread, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, prepend, map_smul]

/-- With at most `L` inputs outside, only `L` steps inside contribute. -/
theorem box_op_eq_sum (L : ℕ) (hL : ∀ g as g', L < as.length → X.op g as g' = 0)
    (p q : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁)) :
    toFinsupp ((X.box Y).op p as q) =
      ∑ n ∈ Finset.range (L + 1), sliceAt q.1 (term X.opSum Y.opSum n p.1 as) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((settled_of_length (Y := Y) L hL).eventually_box_op p as)
  rw [hN (N + (L + 1)) (Nat.le_add_right _ _) q, map_sum]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_).symm
  rw [term, spread_eq_zero fun r hr => ?_, map_zero]
  rw [thenOp, opSum_eq_zero fun g' => hL _ _ g' ?_, mapDomain_zero]
  have := length_of_mem_iterate _ _ _ _ r hr
  simp only [Finset.mem_range, not_lt] at hn
  omega

/-- The part of an operation of a box product in which the inner bimodule acts once. -/
theorem sliceAt_term_one (p q : X.Gen × Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    sliceAt q (term X.opSum Y.opSum 1 p as) =
      toFinsupp (extend (fun b => X.op p.1 [b] q.1) (Y.op p.2 as q.2)) := by
  rw [sliceAt_term_succ, splitSum_of_snd _ as fun u a v => ?_]
  · rw [Finset.sum_eq_single q.2 (fun z _ hz => ?_) (by simp)]
    · congr 1
      refine LinearMap.congr_fun (ext_basisElem fun b => toFinsupp.injective ?_) _
      simp [iterate, mapDomain_single, spread_single, sliceAt_thenOp, consFst]
    · rw [map_eq_zero_iff _ toFinsupp.injective]
      refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) _
      simp [iterate, mapDomain_single, spread_single, sliceAt_thenOp, consFst, hz]
  · refine Finset.sum_eq_zero fun z _ => ?_
    simp [iterate, toFinsupp_extend]

/-- The part of an operation of a box product in which the inner bimodule acts twice. -/
theorem sliceAt_term_two (p q : X.Gen × Y.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    sliceAt q (term X.opSum Y.opSum 2 p as) =
      toFinsupp (splitSum (fun u v => ∑ z : Y.Gen, extend (fun b =>
        extend (fun b' => X.op p.1 [b, b'] q.1) (Y.op z v q.2)) (Y.op p.2 u z)) as) := by
  rw [sliceAt_term_succ]
  refine Eq.trans ?_ (map_splitSum toFinsupp.toLinearMap.toAddMonoidHom _ as).symm
  refine splitSum_congr as fun u v => ?_
  simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, map_sum]
  refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
  refine LinearMap.congr_fun (ext_basisElem fun b => toFinsupp.injective ?_) _
  simp only [extend_basisElem, LinearEquiv.apply_symm_apply, iterate_one, spread_mapDomain,
    spread_opSum, map_sum]
  rw [Finset.sum_eq_single q.2 (fun y _ hy => ?_) (by simp), toFinsupp_extend]
  · simp [spread, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      sliceAt_thenOp, consFst, map_smul]
  · simp [spread, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      sliceAt_thenOp, consFst, map_smul, hy]

/-- The operations of a box product with an outer bimodule with at most one input: an operation
without input inside, or one that feeds a single output of the inner bimodule. -/
theorem box_op_of_length_one (hX : ∀ g as g', 1 < as.length → X.op g as g' = 0)
    (p q : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁)) :
    (X.box Y).op p as q = (if as = [] ∧ p.1.2 = q.1.2 then X.op p.1.1 [] q.1.1 else 0) +
      extend (fun b => X.op p.1.1 [b] q.1.1) (Y.op p.1.2 as q.1.2) := by
  refine toFinsupp.injective ?_
  rw [box_op_eq_sum 1 hX, Finset.sum_range_succ, Finset.sum_range_one, map_add]
  exact congrArg₂ (· + ·) (sliceAt_term_zero p.1 q.1 as) (sliceAt_term_one p.1 q.1 as)

/-- The operations of a box product with an outer bimodule with at most two inputs. -/
theorem box_op_of_length_two (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0)
    (p q : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁)) :
    (X.box Y).op p as q = (if as = [] ∧ p.1.2 = q.1.2 then X.op p.1.1 [] q.1.1 else 0) +
      extend (fun b => X.op p.1.1 [b] q.1.1) (Y.op p.1.2 as q.1.2) +
      splitSum (fun u v => ∑ z : Y.Gen, extend (fun b =>
        extend (fun b' => X.op p.1.1 [b, b'] q.1.1) (Y.op z v q.1.2)) (Y.op p.1.2 u z)) as := by
  refine toFinsupp.injective ?_
  rw [box_op_eq_sum 2 hX, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    map_add, map_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (sliceAt_term_zero p.1 q.1 as)
    (sliceAt_term_one p.1 q.1 as)) (sliceAt_term_two p.1 q.1 as)

end BorderedKnot.DAOperations

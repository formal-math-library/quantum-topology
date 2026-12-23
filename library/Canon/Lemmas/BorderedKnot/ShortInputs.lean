/-
The structure equation on few inputs.
-/
import Canon.BorderedKnot.Bimodule
import Mathlib.Algebra.BigOperators.Fin

/-!
# The structure equation with at most two inputs

The left side of the structure equation written out for zero, one and two inputs, and its
vanishing on long lists when the operations have bounded length.

## Main results

* `BorderedKnot.DAOperations.relation_nil`, `BorderedKnot.DAOperations.relation_single`,
  `BorderedKnot.DAOperations.relation_pair`: the short cases.
* `BorderedKnot.DAOperations.relation_eq_zero_of_long`: the long cases.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)

/-- The structure equation without input. -/
theorem relation_nil (x y : X.Gen) :
    X.relation x [] y = differential (X.op x [] y) + ∑ z : X.Gen, X.op x [] z * X.op z [] y := by
  simp [relation]

/-- The structure equation with one input. -/
theorem relation_single (x : X.Gen) (a : PureElement m₁ k₁ S₁) (y : X.Gen) :
    X.relation x [a] y = differential (X.op x [a] y) +
      extend (fun b => X.op x [b] y) (differential (basisElem a)) +
      (∑ z : X.Gen, X.op x [] z * X.op z [a] y + ∑ z : X.Gen, X.op x [a] z * X.op z [] y) := by
  simp [relation, Finset.sum_range_succ]

/-- The structure equation with two inputs. -/
theorem relation_pair (x : X.Gen) (a b : PureElement m₁ k₁ S₁) (y : X.Gen) :
    X.relation x [a, b] y = differential (X.op x [a, b] y) +
      (extend (fun u => X.op x [u, b] y) (differential (basisElem a)) +
        extend (fun u => X.op x [a, u] y) (differential (basisElem b))) +
      extend (fun u => X.op x [u] y) (basisElem a * basisElem b) +
      (∑ z : X.Gen, X.op x [] z * X.op z [a, b] y + ∑ z : X.Gen, X.op x [a] z * X.op z [b] y +
        ∑ z : X.Gen, X.op x [a, b] z * X.op z [] y) := by
  simp [relation, Finset.sum_range_succ, Fin.sum_univ_two]

/-- Operations with fewer than `L` inputs satisfy the equation on lists of `2 L - 1` or more. -/
theorem relation_eq_zero_of_long (L : ℕ)
    (h : ∀ x as y, L ≤ as.length → X.op x as y = 0) (x : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (y : X.Gen) (hlen : 2 * L ≤ as.length + 1)
    (hlen' : L + 1 ≤ as.length) :
    X.relation x as y = 0 := by
  have h0 : ∀ (f : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂),
      (∀ p, f p = 0) → ∀ v, extend f v = 0 := by
    intro f hf v
    induction v using SliceAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single p r => simp [hf]
  unfold relation
  rw [h x as y (by omega), map_zero, zero_add,
    Finset.sum_eq_zero fun j _ => h0 _ (fun p => h x _ y (by rw [List.length_set]; omega)) _,
    zero_add, Finset.sum_eq_zero fun j _ => h0 _ (fun p => h x _ y (by
      have := j.isLt
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega)) _, zero_add]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases hj : L ≤ j
  · rw [h x _ z (by rw [List.length_take]; omega), zero_mul]
  · rw [h z _ y (by rw [List.length_drop]; omega), mul_zero]

end BorderedKnot.DAOperations

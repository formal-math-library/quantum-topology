/-
The exterior generators of the algebra of a slice are central.
-/
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators

/-!
# Centrality of the exterior generators

The generator `C_j` commutes with every element of the algebra of a slice, in particular with
the idempotents, the shifts and the variables.

## Main results

* `BorderedKnot.SliceAlgebra.genC_mul_comm`: `C_j a = a C_j`.
-/

namespace BorderedKnot.SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The exterior generator at a position without an upward point is zero. -/
theorem genC_eq_zero {j : ℕ} (hj : j ∉ S ∩ Finset.Icc 1 m) :
    (genC j : SliceAlgebra m k S) = 0 := by
  rw [genC_eq_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [PureElement.ofData, dif_neg fun h => hj (h.2.2.2.1 (Finset.mem_singleton_self j))]
  rfl

/-- The exterior generators are central. -/
theorem genC_mul_comm (j : ℕ) (a : SliceAlgebra m k S) : genC j * a = a * genC j := by
  by_cases hj : j ∈ S ∩ Finset.Icc 1 m
  swap
  · simp [genC_eq_zero hj]
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [mul_add, add_mul, ha, ha']
  | single q r =>
    have h : genC j * basisElem q = basisElem q * genC j := by
      have hal : ∀ x : IdemState m k,
          PureElement.IsAllowed m S x.1 x.1 (fun _ => 0) {j} := fun x =>
        ⟨fun t => by simp, fun t => by simp, fun _ _ => rfl,
          Finset.singleton_subset_iff.2 hj, SliceState.not_vanishes_zero m x.1⟩
      have hl : ofOption (PureElement.ofData (S := S) q.left q.left (fun _ => 0) {j}) *
            basisElem q =
          ofOption (if Disjoint {j} q.gens then
            PureElement.ofData q.left q.right q.weight ({j} ∪ q.gens) else none) := by
        rw [show PureElement.ofData (S := S) q.left q.left (fun _ => 0) {j} = some _ from
          dif_pos (hal q.left), ofOption, mul_def, mulHom_basisElem, PureElement.mul]
        by_cases d : Disjoint {j} q.gens
        · rw [if_pos ⟨rfl, d⟩, if_pos d]
          simp
        · rw [if_neg d, if_neg fun e => d e.2]
      have hr : basisElem q *
            ofOption (PureElement.ofData (S := S) q.right q.right (fun _ => 0) {j}) =
          ofOption (if Disjoint {j} q.gens then
            PureElement.ofData q.left q.right q.weight ({j} ∪ q.gens) else none) := by
        rw [show PureElement.ofData (S := S) q.right q.right (fun _ => 0) {j} = some _ from
          dif_pos (hal q.right), ofOption, mul_def, mulHom_basisElem, PureElement.mul]
        by_cases d : Disjoint {j} q.gens
        · rw [if_pos ⟨rfl, d.symm⟩, if_pos d]
          simp [Finset.union_comm]
        · rw [if_neg d, if_neg fun e => d e.2.symm]
      rw [genC_eq_sum, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_eq_single q.left (fun x _ hx => ofData_mul_of_ne _ _ q hx) (by simp),
        Finset.sum_eq_single q.right (fun x _ hx => mul_ofData_of_ne _ _ q (Ne.symm hx)) (by simp),
        hl, hr]
    simp only [mul_def, map_smul, LinearMap.smul_apply] at h ⊢
    rw [h]

/-- The exterior generators commute with the variables. -/
theorem genC_mul_varU (i j : ℕ) :
    (genC j : SliceAlgebra m k S) * varU i = varU i * genC j :=
  genC_mul_comm j _

end BorderedKnot.SliceAlgebra

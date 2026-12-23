/-
The differential graded algebra laws of the algebra of a slice.
-/
import Canon.Lemmas.BorderedKnot.OperationsBridge
import Canon.Lemmas.BorderedKnot.PureOption
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Laws of the algebra of a slice

The two gradings and the weights add up under multiplication, and terms of products.

## Main results

* `BorderedKnot.SliceAlgebra.exists_mul_of_coeff_ne_zero`: the terms of a product.
-/

namespace BorderedKnot

open SliceState

variable {m k : ℕ} {S : Finset ℕ}

namespace PureElement

variable {p q r : PureElement m k S}

/-- Total weights add up in a product. -/
theorem totalWeight_mul (h : mul p q = some r) (t : ℕ) :
    r.totalWeight t = p.totalWeight t + q.totalWeight t := by
  obtain ⟨-, hd, -, -, hw, hg⟩ := of_mul_eq_some h
  simp only [totalWeight, hw, hg, Finset.mem_union]
  by_cases hp : t ∈ p.gens
  · have := Finset.disjoint_left.1 hd hp
    simp [hp, this]; omega
  · by_cases hq : t ∈ q.gens <;> simp [hp, hq] <;> omega

/-- The Maslov grading adds up in a product. -/
theorem maslov_mul (h : mul p q = some r) : r.maslov = p.maslov + q.maslov := by
  obtain ⟨-, hd, -, -, -, hg⟩ := of_mul_eq_some h
  simp only [maslov, totalWeight_mul h, hg, Finset.card_union_of_disjoint hd, Nat.cast_add,
    Finset.sum_add_distrib]
  ring

/-- The Alexander grading adds up in a product. -/
theorem alexander_mul (h : mul p q = some r) : r.alexander = p.alexander + q.alexander := by
  simp only [alexander, totalWeight_mul h, Nat.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The gradings and the weights of an idempotent vanish. -/
theorem idem_gradings (x : IdemState m k) : (idem x : PureElement m k S).maslov = 0 ∧
    (idem x : PureElement m k S).alexander = 0 ∧
      ∀ t, (idem x : PureElement m k S).totalWeight t = 0 := by
  simp [maslov, alexander, totalWeight, idem]

end PureElement

namespace SliceAlgebra

/-- An idempotent is a cycle. -/
theorem differential_idem (x : IdemState m k) :
    differential (basisElem (PureElement.idem x) : SliceAlgebra m k S) = 0 := by
  rw [differential_basisElem]
  exact Finset.sum_empty

open Classical in
/-- A term of a product is the product of two terms. -/
theorem exists_mul_of_coeff_ne_zero {a b : SliceAlgebra m k S} {r : PureElement m k S}
    (h : coeff (a * b) r ≠ 0) :
    ∃ p q, coeff a p ≠ 0 ∧ coeff b q ≠ 0 ∧ PureElement.mul p q = some r := by
  rw [coeff_eq, toFinsupp_mul, Coefficients.spread_apply, Finsupp.sum_apply] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Finsupp.smul_apply, smul_eq_mul] at hne
  have hne' := right_ne_zero_of_mul hne
  rw [Coefficients.spread_apply, Finsupp.sum_apply] at hne'
  obtain ⟨q, hq, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  simp only [Finsupp.smul_apply, smul_eq_mul] at hne'
  refine ⟨p, q, Finsupp.mem_support_iff.1 hp, Finsupp.mem_support_iff.1 hq, ?_⟩
  have h3 := right_ne_zero_of_mul hne'
  unfold mulCoef at h3
  cases hm : PureElement.mul p q with
  | none => simp [hm, ofOption] at h3
  | some u =>
    rw [hm, ofOption, toFinsupp_basisElem] at h3
    refine congrArg some ?_
    by_contra hne''
    exact h3 (Finsupp.single_eq_of_ne (Ne.symm hne''))

/-- An element whose terms start at `x` is fixed by the idempotent of `x` on the left. -/
theorem idem_mul_of_left {a : SliceAlgebra m k S} {x : IdemState m k}
    (h : ∀ p, coeff a p ≠ 0 → p.left = x) : basisElem (PureElement.idem x) * a = a := by
  refine toFinsupp.injective ?_
  rw [toFinsupp_mul, toFinsupp_basisElem, Coefficients.spread_single]
  refine (Coefficients.spread_congr (g := fun p => Finsupp.single p 1) fun p hp => ?_).trans ?_
  · rw [mulCoef, idem_mul, if_pos (h p (Finsupp.mem_support_iff.1 hp)).symm, ofOption,
      toFinsupp_basisElem]
  · simp [Coefficients.spread, Finsupp.linearCombination_apply]

/-- An element whose terms end at `y` is fixed by the idempotent of `y` on the right. -/
theorem mul_idem_of_right {a : SliceAlgebra m k S} {y : IdemState m k}
    (h : ∀ p, coeff a p ≠ 0 → p.right = y) : a * basisElem (PureElement.idem y) = a := by
  refine toFinsupp.injective ?_
  rw [toFinsupp_mul]
  refine (Coefficients.spread_congr (g := fun p => Finsupp.single p 1) fun p hp => ?_).trans ?_
  · rw [toFinsupp_basisElem, Coefficients.spread_single, mulCoef, mul_idem,
      if_pos (h p (Finsupp.mem_support_iff.1 hp)), ofOption, toFinsupp_basisElem]
  · simp [Coefficients.spread, Finsupp.linearCombination_apply]

end SliceAlgebra

end BorderedKnot

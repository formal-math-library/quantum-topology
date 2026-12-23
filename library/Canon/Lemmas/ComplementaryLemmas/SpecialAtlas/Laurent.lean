/-
Values of Laurent polynomials with natural coefficients.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order

/-!
# Values of Laurent polynomials with natural coefficients

A Laurent polynomial is given by its coefficients, indexed by the vectors of exponents.

## Main statements

* `ComplementaryLemmas.SpecialAtlas.sum_one`: the value at the point `1` is the sum of the coefficients.
* `ComplementaryLemmas.SpecialAtlas.exists_sum_inv`: the variables may be inverted.
* `ComplementaryLemmas.SpecialAtlas.sum_mem_closure`: the values lie in the semiring of the variables and
  their inverses.
* `ComplementaryLemmas.SpecialAtlas.sum_pos`: the values at positive points are positive.
-/

namespace ComplementaryLemmas.SpecialAtlas

variable {I J K : Type*}

section Field

variable [Field K]

/-- At the point `1` a Laurent polynomial is the sum of its coefficients. -/
theorem sum_one (p : (I →₀ ℤ) →₀ ℕ) :
    (p.sum fun d c => (c : K) * d.prod fun _ e => (1 : K) ^ e) =
      ((p.sum fun _ c => c : ℕ) : K) := by
  simp [Finsupp.sum, Finsupp.prod]

/-- A Laurent polynomial other than zero does not vanish at the point `1`. -/
theorem sum_one_ne_zero [CharZero K] {p : (I →₀ ℤ) →₀ ℕ} (hp : p ≠ 0) :
    (p.sum fun d c => (c : K) * d.prod fun _ e => (1 : K) ^ e) ≠ 0 := by
  rw [sum_one, Nat.cast_ne_zero]
  obtain ⟨d, hd⟩ := Finsupp.ne_iff.1 hp
  exact fun h => hd (Finset.sum_eq_zero_iff.1 h d (Finsupp.mem_support_iff.2 hd))

/-- A Laurent polynomial in the inverses of some variables is one in these variables. -/
theorem exists_sum_inv (e : I ≃ J) (p : (I →₀ ℤ) →₀ ℕ) : ∃ q : (J →₀ ℤ) →₀ ℕ, ∀ X : J → K,
    (p.sum fun d c => (c : K) * d.prod fun i n => (X (e i))⁻¹ ^ n) =
      q.sum fun d c => (c : K) * d.prod fun j n => X j ^ n := by
  refine ⟨p.mapDomain fun d => -d.mapDomain e, fun X => ?_⟩
  rw [Finsupp.sum_mapDomain_index (by simp) fun d a b => by push_cast; ring]
  refine Finsupp.sum_congr fun d _ => ?_
  rw [Finsupp.prod_neg_index (by simp), Finsupp.prod_mapDomain_index_inj e.injective]
  simp

/-- A Laurent polynomial with natural coefficients is a sum of products of the variables and their
inverses. -/
theorem sum_mem_closure (x : I → K) (p : (I →₀ ℤ) →₀ ℕ) :
    (p.sum fun d c => (c : K) * d.prod fun i n => x i ^ n) ∈
      Subsemiring.closure (Set.range x ∪ Set.range fun i => (x i)⁻¹) := by
  refine sum_mem fun d _ => mul_mem (natCast_mem _ _) (prod_mem fun i _ => ?_)
  have h1 := Subsemiring.subset_closure (s := Set.range x ∪ Set.range fun i => (x i)⁻¹)
    (Or.inl ⟨i, rfl⟩)
  have h2 := Subsemiring.subset_closure (s := Set.range x ∪ Set.range fun i => (x i)⁻¹)
    (Or.inr ⟨i, rfl⟩)
  cases d i with
  | ofNat n => simpa using pow_mem h1 n
  | negSucc n => simpa using pow_mem h2 (n + 1)

end Field

/-- A Laurent polynomial other than zero is positive at positive points. -/
theorem sum_pos [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : (I →₀ ℤ) →₀ ℕ} (hp : p ≠ 0)
    {X : I → K} (hX : ∀ i, 0 < X i) :
    0 < p.sum fun d c => (c : K) * d.prod fun i e => X i ^ e :=
  Finset.sum_pos
    (fun _ hd => mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hd)))
      (Finset.prod_pos fun i _ => zpow_pos (hX i) _)) (Finsupp.support_nonempty_iff.2 hp)

end ComplementaryLemmas.SpecialAtlas

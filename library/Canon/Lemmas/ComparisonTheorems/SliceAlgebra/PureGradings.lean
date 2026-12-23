/-
The pure elements of the algebra of a slice and their gradings.
-/
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.ExtendedHomomorphism

/-!
# Pure elements and their gradings

A basis vector of the algebra `B(m, k, S)` of Ozsváth and Szabó is given by two states that are
close enough, a monomial in the `U_i` that no monomial of a generating interval divides, and a
subset of `S`.  The pure elements of `BorderedKnot.SliceAlgebra` correspond to these data, and
their gradings are those that the weights of the basis vectors give.

## Main results

* `ComparisonTheorems.SliceAlgebra.exists_equiv_pureElement`: the correspondence and the gradings.
* `ComparisonTheorems.SliceAlgebra.exists_equiv_strictMono`: states as increasing sequences.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot MvPolynomial

variable {m k : ℕ} {S : Finset ℕ}

/-- **States are increasing sequences** `0 ≤ x_1 < ⋯ < x_k ≤ m`. -/
theorem exists_equiv_strictMono (m k : ℕ) :
    ∃ s : IdemState m k ≃ {x : Fin k → ℕ // StrictMono x ∧ ∀ i, x i ≤ m},
      ∀ x, (x.1 : Set ℕ) = Set.range (s x).1 := by
  refine ⟨{ toFun x := ⟨x.1.orderEmbOfFin x.card, (x.1.orderEmbOfFin x.card).strictMono,
              fun i => x.le _ (Finset.orderEmbOfFin_mem _ _ i)⟩
            invFun x := ⟨Finset.univ.map ⟨x.1, x.2.1.injective⟩, Finset.mem_powersetCard.2
              ⟨fun a ha => ?_, by simp⟩⟩
            left_inv x := Subtype.ext (Finset.coe_injective ?_)
            right_inv x := Subtype.ext ?_ }, fun x => (Finset.range_orderEmbOfFin _ _).symm⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
    exact Finset.mem_range.2 (Nat.lt_succ_iff.2 (x.2.2 i))
  · simp
  · refine (Finset.orderEmbOfFin_unique _ (fun i => ?_) x.2.1).symm
    exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩

/-- Twice the weight of a pure element is its total weight. -/
theorem totalWeight_toPureElement {x y : IdemState m k} {e : Finset.Icc 1 m →₀ ℕ} {T : Finset ℕ}
    (h : IsPure S x y e T) (i : Finset.Icc 1 m) :
    (h.toPureElement.totalWeight i : ℚ) =
      2 * (relativeWeight x y i + e i + if (i : ℕ) ∈ T then 1 else 0) := by
  have h1 : ((doubledWeight x y e i : ℕ) : ℚ) = 2 * (relativeWeight x y i + e i) := by
    rw [doubledWeight, dif_pos i.2, relativeWeight, Nat.cast_add, Nat.cast_natAbs]
    push_cast
    ring
  rw [PureElement.totalWeight, Nat.cast_add]
  refine (congrArg₂ (· + ·) h1 (?_ : _ = 2 * if (i : ℕ) ∈ T then (1 : ℚ) else 0)).trans
    (mul_add _ _ _).symm
  change ((if (i : ℕ) ∈ T then 2 else 0 : ℕ) : ℚ) = _
  split_ifs <;> simp

/-- **Pure elements and their gradings.**  Let `x` and `y` be states that are close enough, `U^e` a
monomial that the monomial of no generating interval divides, and `T` a subset of `S`.  The vector
`φ^{x,y}(U^e) ∏_{j ∈ T} C_j` of the algebra of Ozsváth and Szabó is a pure element of
`BorderedKnot.SliceAlgebra`, and every pure element arises from exactly one choice of these data.
With the weights `w_i = w^{x,y}_i + e_i`, and one more for `i ∈ T`, its gradings are
`A = -∑_{s ∈ S} w_s + ∑_{t ∉ S} w_t` and `M = #T - 2 ∑_{s ∈ S} w_s`. -/
theorem exists_equiv_pureElement (m k : ℕ) (S : Finset ℕ) :
    ∃ (Φ : (ExtendedAlgebra m k S).carrier ≃+* BorderedKnot.SliceAlgebra m k S)
      (ε : {q : IdemState m k × IdemState m k × (Finset.Icc 1 m →₀ ℕ) × Finset ℕ //
        IsPure S q.1 q.2.1 q.2.2.1 q.2.2.2} ≃ PureElement m k S),
      ∀ (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (T : Finset ℕ) (h : IsPure S x y e T),
        Φ (monomialElement x y e T) =
          BorderedKnot.SliceAlgebra.basisElem (ε ⟨(x, y, e, T), h⟩) ∧
        ∀ w : ℕ → ℚ, (∀ i : Finset.Icc 1 m,
            w i = relativeWeight x y i + e i + if (i : ℕ) ∈ T then 1 else 0) →
          (ε ⟨(x, y, e, T), h⟩).alexander =
            -∑ s ∈ Finset.Icc 1 m with s ∈ S, w s + ∑ t ∈ Finset.Icc 1 m with t ∉ S, w t ∧
          ((ε ⟨(x, y, e, T), h⟩).maslov : ℚ) =
            T.card - 2 * ∑ s ∈ Finset.Icc 1 m with s ∈ S, w s := by
  refine ⟨.ofBijective (extendedHom m k S) (extendedHom_bijective m k S), pureEquiv m k S,
    fun x y e T h => ⟨(extendedHom_monomialElement x y e h.2.2).trans (dif_pos h), fun w hw => ?_⟩⟩
  have ht : ∀ i ∈ Finset.Icc 1 m, (h.toPureElement.totalWeight i : ℚ) = 2 * w i := fun i hi =>
    (totalWeight_toPureElement h ⟨i, hi⟩).trans (congrArg (2 * ·) (hw ⟨i, hi⟩).symm)
  constructor
  · change h.toPureElement.alexander = _
    rw [PureElement.alexander, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ht i hi]
    split_ifs <;> ring
  · change ((h.toPureElement.maslov : ℤ) : ℚ) = _
    rw [PureElement.maslov, Finset.mul_sum, Finset.filter_mem_eq_inter, Finset.inter_comm]
    push_cast
    exact congrArg _ (Finset.sum_congr rfl fun i hi => ht i (Finset.mem_inter.1 hi).1)

end ComparisonTheorems.SliceAlgebra

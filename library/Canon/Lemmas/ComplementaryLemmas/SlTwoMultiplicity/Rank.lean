import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Count
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Independence
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The rank of the module `L(m, n, i, λ)`

The elements that span the module are a basis of it.
-/

noncomputable section

open Equiv QuiverHecke TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] {m n i : ℕ} (l : ℤ) (hm : i ≤ m) (hn : i ≤ n)

/-- The elements that span the module `L(m, n, i, λ)`. -/
def spanningElement (x : minLeftCosetReps m (m - i) × minRightCosetReps n (n - i) ×
    boxPartitions i (-((m : ℤ) - n + l) - i)) :
    BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn) :=
  element k hm hn x.1.1 x.2.1.1 x.2.2.1

/-- The elements that span the module `L(m, n, i, λ)` are linearly independent. -/
theorem linearIndependent_spanningElement :
    LinearIndependent k (spanningElement k l hm hn) := by
  refine (linearIndependent_element k hm hn).comp
    (fun x : minLeftCosetReps m (m - i) × minRightCosetReps n (n - i) ×
      boxPartitions i (-((m : ℤ) - n + l) - i) => ⟨x.1.1, x.2.1.1, x.2.2.1, x.2.2.2.2.1⟩)
    fun x y h => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) (Prod.ext (Subtype.ext h.2.1) (Subtype.ext h.2.2))

/-- The module `L(m, n, i, λ)` is the span of these elements. -/
theorem span_spanningElement :
    Submodule.span k (Set.range (spanningElement k l hm hn)) = bimoduleL k m n i l hm hn := by
  rw [bimoduleL]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨w, w', μ⟩, rfl⟩
    exact ⟨w.1, w.2, w'.1, w'.2, μ.1, μ.2, rfl⟩
  · rintro ⟨w, hw, w', hw', μ, hμ, rfl⟩
    exact ⟨⟨⟨w, hw⟩, ⟨w', hw'⟩, ⟨μ, hμ⟩⟩, rfl⟩

/-- The basis of the module `L(m, n, i, λ)`. -/
def basis : Module.Basis (minLeftCosetReps m (m - i) × minRightCosetReps n (n - i) ×
    boxPartitions i (-((m : ℤ) - n + l) - i)) k (bimoduleL k m n i l hm hn) :=
  (Module.Basis.span (linearIndependent_spanningElement k l hm hn)).map
    (LinearEquiv.ofEq _ _ (span_spanningElement k l hm hn))

/-- The elements of the basis. -/
theorem basis_apply (x : minLeftCosetReps m (m - i) × minRightCosetReps n (n - i) ×
    boxPartitions i (-((m : ℤ) - n + l) - i)) :
    (basis k l hm hn x : BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n)
      (shiftPairs k m n i hm hn)) = BalancedTensor.tmul k _ (permT k m x.1)
        (NilAffineHecke.poly k n (shiftedMonomial k n i hn x.2.2) * permT k n x.2.1) := by
  rw [basis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  rfl

/-- The module `L(m, n, i, λ)` is free. -/
instance free_bimoduleL : Module.Free k (bimoduleL k m n i l hm hn) :=
  Module.Free.of_basis (basis k l hm hn)

/-- The number of partitions under the module `L(m, n, i, λ)`. -/
theorem card_boxPartitions_int {r : ℤ} (hr : r ≤ 0) :
    Nat.card (boxPartitions i (-r - i)) = (-r).toNat.choose i := by
  obtain ⟨r, rfl⟩ : ∃ s : ℕ, r = -s := ⟨(-r).toNat, by omega⟩
  rw [neg_neg, Int.toNat_natCast]
  by_cases h : i ≤ r
  · rw [show ((r : ℤ) - i) = (r - i : ℕ) by omega, card_boxPartitions, Nat.add_sub_cancel' h]
  · rw [card_boxPartitions_of_neg i (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/-- The rank of the module `L(m, n, i, λ)`. -/
theorem finrank_bimoduleL [Nontrivial k] (h : (m : ℤ) - n + l ≤ 0) :
    Module.finrank k (bimoduleL k m n i l hm hn) =
      m.descFactorial i * n.descFactorial i * (-((m : ℤ) - n + l)).toNat.choose i := by
  rw [Module.finrank_eq_nat_card_basis (basis k l hm hn), Nat.card_prod, Nat.card_prod,
    card_minLeftCosetReps, card_minRightCosetReps, card_boxPartitions_int h, Nat.sub_sub_self hm,
    Nat.sub_sub_self hn, mul_assoc]

end ComplementaryLemmas.SlTwoMultiplicity

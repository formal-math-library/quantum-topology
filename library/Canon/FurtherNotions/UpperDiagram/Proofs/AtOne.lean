/-
Bigraded homotopy equivalences of complexes over F[v] at v = 1.
-/
import Canon.Models.FurtherNotions.FilteredHomotopyType
import Canon.FurtherNotions.UpperDiagram

/-!
# Bigraded homotopy equivalences at `v = 1`

At `v = 1` a bigraded complex over `F[v]` is a filtered complex over `F`, and bigraded maps keep the
filtration.  So a bigraded homotopy equivalence is one of filtered complexes.

## Main results

* `ComparisonTheorems.IteratedProduct.FilteredEquivalentAtOne.of_bigraded`: the equivalence at `v = 1`.
-/

namespace ComparisonTheorems.IteratedProduct

open BorderedKnot BigradedVComplex FurtherNotions FurtherNotions.FilteredHomotopyType BigradedBaseChange

set_option maxSynthPendingDepth 3

attribute [local instance] Classical.propDecidable

variable {w : ℚ} {C C' : BigradedVComplex w}

/-- Over a ring of characteristic two the difference from the identity is the sum. -/
theorem sub_id_eq_add_id {G : Type} (f : (G →₀ MvPolynomial (Fin 0) (ZMod 2)) →ₗ[
    MvPolynomial (Fin 0) (ZMod 2)] G →₀ MvPolynomial (Fin 0) (ZMod 2)) :
    f - LinearMap.id = f + LinearMap.id := by
  have h2 : (-1 : MvPolynomial (Fin 0) (ZMod 2)) = 1 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg]
    exact congrArg MvPolynomial.C (show (-1 : ZMod 2) = 1 by decide)
  rw [sub_eq_add_neg, ← neg_one_smul (MvPolynomial (Fin 0) (ZMod 2)) LinearMap.id, h2, one_smul]

/-- **Bigraded homotopy equivalences over `F[v]` are filtered homotopy equivalences at `v = 1`.** -/
theorem FilteredEquivalentAtOne.of_bigraded (hw : 0 ≤ w) (h : BigradedHomotopyEquivalent C C') :
    FilteredEquivalentAtOne C C' := by
  obtain ⟨hC, hC', P, Q, A, B, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨gP, gQ⟩, gA, gB⟩ :=
    bigradedHomotopyEquivalent_iff.1 h
  refine ⟨isFilteredComplex_baseMap hw hC, isFilteredComplex_baseMap hw hC',
    baseMap atOne P, baseMap atOne Q, baseMap atOne A, baseMap atOne B, ?_, ?_,
    baseMap_mem_maslovPart gA, baseMap_mem_maslovPart gB, baseMap_mem_alexanderLevel hw gP,
    baseMap_mem_alexanderLevel hw gQ, baseMap_mem_alexanderLevel hw gA,
    baseMap_mem_alexanderLevel hw gB, ?_, ?_, ?_, ?_⟩
  · exact fun e z hz => add_zero e ▸ baseMap_mem_maslovPart gP e z hz
  · exact fun e z hz => add_zero e ▸ baseMap_mem_maslovPart gQ e z hz
  · exact (baseMap_mul atOne _ _).symm.trans ((congrArg _ hP).trans (baseMap_mul atOne _ _))
  · exact (baseMap_mul atOne _ _).symm.trans ((congrArg _ hQ).trans (baseMap_mul atOne _ _))
  · rw [sub_id_eq_add_id, ← baseMap_mul, ← baseMap_one, ← baseMap_add, hA, baseMap_add,
      baseMap_mul, baseMap_mul, add_comm]
    rfl
  · rw [sub_id_eq_add_id, ← baseMap_mul, ← baseMap_one, ← baseMap_add, hB, baseMap_add,
      baseMap_mul, baseMap_mul, add_comm]
    rfl

end ComparisonTheorems.IteratedProduct

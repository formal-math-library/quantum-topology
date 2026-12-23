import Canon.Lemmas.Bicategory.GradedWords.TwistedPlanar

/-!
# The planar traces of the 2-category of words twisted by a character

In the 2-category of words of graded finite sets with the planar pivotal structure twisted by
a character `χ`, the right planar trace of a 2-endomorphism of a word is the sum of the
diagonal entries of its matrix, the entry at a multi-index `x` multiplied by `χ (-deg x) ^ 2`,
and the left planar trace is the same sum with the factors `χ (deg x) ^ 2`.  The two agree
when the fourth power of the character is `1`.

## Main results

* `GradedWords.toFun_rightTraceT_apply`, `GradedWords.toFun_leftTraceT_apply`: the two planar
  traces.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  (χ : AddChar G k)

/-- The row of the left planar trace of a 2-endomorphism of a word for the twisted planar
pivotal structure: the sum of the diagonal entries of its matrix, the entry at a multi-index
`x` multiplied by `χ (deg x)` twice, times the basis vector of the empty multi-index. -/
theorem toFun_leftTraceT {a b : Deloop G k} {f : a ⟶ b} (α : f ⟶ f) :
    Hom.toFun ((planarT χ).leftTrace α) [] =
      (∑ x : ↥(Ix (Word.letters f)),
        χ (deg (x : List (G × ℕ))) * χ (deg (x : List (G × ℕ))) * Hom.entry α ↑x ↑x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  simp only [PlanarPivotal.leftTrace]
  simp only [toFun_vcomp, letters_comp, letters_planarT_dual, toFun_planarT_adj_unit,
    ↓toFun_eqToHom_vcomp, toFun_whiskerRight, toFun_planarT_adj_counit, mulMat_row, rowMap_mulMat]
  simp only [cupTMat_row, map_sum, coe_append_mem_Ix_append, rowMap_single, kronMat_apply,
    take_coe_append, dualIx_coe_mem_Ix_dualLetters, idMat_row, drop_coe_append,
    toFun_coe_eq_sum α, map_smul, length_coe_Ix, conc_single_single, capTMat_dual_row,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_ite, smul_zero]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x), smul_smul, smul_smul,
    mul_right_comm]

/-- The right planar trace of a 2-endomorphism of a word for the twisted planar pivotal
structure is the sum of the diagonal entries of its matrix, the entry at a multi-index `x`
multiplied by `χ (-deg x) ^ 2`. -/
theorem toFun_rightTraceT_apply {a b : Deloop G k} {f : a ⟶ b} (α : f ⟶ f) :
    Hom.toFun ((planarT χ).rightTrace α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (-deg x) ^ 2 * Hom.toFun α x x := by
  rw [toFun_rightTraceT, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  refine (Finset.sum_coe_sort (Ix (Word.letters f))
    fun x => χ (-deg x) * χ (-deg x) * Hom.toFun α x x).trans ?_
  exact Finset.sum_congr rfl fun x _ => by rw [sq]

/-- The left planar trace of a 2-endomorphism of a word for the twisted planar pivotal
structure is the sum of the diagonal entries of its matrix, the entry at a multi-index `x`
multiplied by `χ (deg x) ^ 2`. -/
theorem toFun_leftTraceT_apply {a b : Deloop G k} {f : a ⟶ b} (α : f ⟶ f) :
    Hom.toFun ((planarT χ).leftTrace α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (deg x) ^ 2 * Hom.toFun α x x := by
  rw [toFun_leftTraceT, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  refine (Finset.sum_coe_sort (Ix (Word.letters f))
    fun x => χ (deg x) * χ (deg x) * Hom.toFun α x x).trans ?_
  exact Finset.sum_congr rfl fun x _ => by rw [sq]

end GradedWords

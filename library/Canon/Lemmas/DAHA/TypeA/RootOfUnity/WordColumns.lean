/-
Words in S and T and the words of torus knots in τ₊ and τ₋.
-/
import Canon.Lemmas.DAHA.TypeA.ModularColumn
import Canon.Lemmas.DAHA.TypeA.Symmetries

/-!
# Columns of words

The second column of a word in `S = [[0, -1], [1, 0]]` and `T = [[1, 1], [0, 1]]` is, up to sign,
the first column of a word in `τ₊ τ₋⁻¹ τ₊` and `τ₋`.

## Main results

* `DAHA.TypeA.exists_lift_column`: every coprime pair is a second column.
* `DAHA.TypeA.isTorusKnotWord_of_column`: the word of the torus knot.
-/

namespace DAHA.TypeA

open ModularGroup

/-- Every coprime pair is the second column of a word in `S` and `T`. -/
theorem exists_lift_column {m l : ℤ} (h : IsCoprime m l) : ∃ K : FreeGroup (Fin 2),
    ∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] K).1 a 1 = ![m, l] a := by
  obtain ⟨A, h0, h1⟩ := h.exists_SL2_col 1
  have hsurj : Function.Surjective (FreeGroup.lift ![S, T]) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
      Subgroup.closure_le]
    rintro M (rfl | rfl)
    exacts [⟨FreeGroup.of 0, by simp⟩, ⟨FreeGroup.of 1, by simp⟩]
  obtain ⟨K, rfl⟩ := hsurj A
  exact ⟨K, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩

/-- A word in `τ₊ τ₋⁻¹ τ₊` and the inverse of `τ₋` has, up to sign, the matrix of the word in `S`
and `T` conjugated by `S`. -/
theorem modularImage_lift_mul_S (K : FreeGroup (Fin 2)) :
    modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
        (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹] K)) * S =
        S * FreeGroup.lift ![S, T] K ∨
      modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
        (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹] K)) * S =
        -(S * FreeGroup.lift ![S, T] K) := by
  set ψ : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    (modularImage.comp (FreeGroup.lift ![sigmaWord, FreeGroup.of 1])).comp
      (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹])
  show ψ K * S = _ ∨ ψ K * S = _
  induction K using FreeGroup.induction_on with
  | C1 => exact Or.inl (by simp)
  | of i =>
    fin_cases i
    · refine Or.inr ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ψ, sigmaWord, modularImage, coe_upperLetter, coe_lowerLetter, coe_S, Matrix.mul_apply,
          Matrix.adjugate_fin_two, Fin.sum_univ_two]
    · refine Or.inl ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ψ, modularImage, coe_lowerLetter, coe_S, coe_T, Matrix.mul_apply,
          Matrix.adjugate_fin_two, Fin.sum_univ_two]
  | inv_of i h =>
    rw [map_inv, map_inv]
    refine h.imp (fun h => ?_) fun h => ?_
    · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
    · rw [inv_mul_eq_iff_eq_mul, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_inv_cancel_right]
  | mul x y hx hy =>
    rw [map_mul, map_mul, mul_assoc]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (by rw [hy, ← mul_assoc, hx, mul_assoc])
    · exact Or.inr (by rw [hy, mul_neg, ← mul_assoc, hx, mul_assoc])
    · exact Or.inr (by rw [hy, ← mul_assoc, hx, neg_mul, mul_assoc])
    · exact Or.inl (by rw [hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc])

/-- A word in `S` and `T` with the second column `(m, l)`, without one `S` on the left, is a word of
the torus knot `(m, l)` when `S` is read as `τ₊ τ₋⁻¹ τ₊` and `T` as the inverse of `τ₋`. -/
theorem isTorusKnotWord_of_column {m l : ℤ} {K : FreeGroup (Fin 2)}
    (hK : ∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] K).1 a 1 = ![m, l] a) :
    IsTorusKnotWord m l (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
      (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹] ((FreeGroup.of 0)⁻¹ * K))) := by
  have hcol : ∀ {A B : Matrix.SpecialLinearGroup (Fin 2) ℤ}, A * S = B →
      A.1 0 0 = -B.1 0 1 ∧ A.1 1 0 = -B.1 1 1 := by
    rintro A _ rfl
    simp [coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : S * FreeGroup.lift ![S, T] ((FreeGroup.of 0)⁻¹ * K) = FreeGroup.lift ![S, T] K := by
    simp
  have h0 : (FreeGroup.lift ![S, T] K).1 0 1 = m := hK 0
  have h1 : (FreeGroup.lift ![S, T] K).1 1 1 = l := hK 1
  have h := modularImage_lift_mul_S ((FreeGroup.of 0)⁻¹ * K)
  rw [hS] at h
  refine h.symm.imp (fun h => ?_) fun h => ?_ <;> obtain ⟨e0, e1⟩ := hcol h
  · rw [e0, e1, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.neg_apply, neg_neg,
      neg_neg, h0, h1]
    exact ⟨rfl, rfl⟩
  · rw [e0, e1, h0, h1]
    exact ⟨rfl, rfl⟩

end DAHA.TypeA

/-
Among the equations of a one-relator presentation in `SL₂`, the fourth entry of the relator is
redundant.
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Equations
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The fourth entry of a relator

The matrix `W` of a word in generic matrices and their adjugates has the determinant of the
product of its letters, which is `1` modulo the determinant equations.  Modulo the entries
`W 0 0 - 1`, `W 0 1` and `W 1 0` this determinant is `W 1 1`, so that `W 1 1 - 1` lies in the ideal
of the determinant equations and of the three other entries of `W - 1`.

## Main results

* `CharacterVariety.det_relatorMatrix`: the determinant of the matrix of a word.
* `CharacterVariety.relatorMatrix_sub_one_apply_one_one_mem`: the fourth entry of `W - 1` lies in
  every ideal with the determinant equations and the three other entries.
* `CharacterVariety.span_presentedRelations_surfaceRelator`: the equations of the presentation of
  the surface group generate the same ideal as the `2 g + 3` surface equations.
-/

namespace CharacterVariety

open Surface (surfaceRelator)

section Presented

variable (k : Type*) [CommRing k] {α : Type*} [DecidableEq α]

/-- The determinant of the matrix of a word is the product of the determinants of the generic
matrices of its letters: an inverse letter is read as an adjugate, which for a matrix of size `2`
has the determinant of the matrix. -/
theorem det_relatorMatrix (w : FreeGroup α) :
    (relatorMatrix k w).det = (w.toWord.map fun p => (generatorMatrix k p.1).det).prod := by
  have h := map_list_prod (Matrix.detMonoidHom (n := Fin 2)
    (R := MvPolynomial (α × Fin 2 × Fin 2) k))
    (w.toWord.map fun p => if p.2 then generatorMatrix k p.1 else (generatorMatrix k p.1).adjugate)
  rw [Matrix.coe_detMonoidHom, List.map_map] at h
  rw [relatorMatrix, h]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases hp : p.2
  · simp [hp]
  · simp [hp, Matrix.det_adjugate]

/-- An ideal that contains the determinant equations of the generators and the entries `0 0`,
`0 1` and `1 0` of `W - 1`, for the matrix `W` of a word, contains the entry `1 1` of `W - 1`. -/
theorem relatorMatrix_sub_one_apply_one_one_mem
    {J : Ideal (MvPolynomial (α × Fin 2 × Fin 2) k)} (w : FreeGroup α)
    (hdet : ∀ a, (generatorMatrix k a).det - 1 ∈ J)
    (h00 : (relatorMatrix k w - 1) 0 0 ∈ J) (h01 : (relatorMatrix k w - 1) 0 1 ∈ J)
    (h10 : (relatorMatrix k w - 1) 1 0 ∈ J) : (relatorMatrix k w - 1) 1 1 ∈ J := by
  set W := relatorMatrix k w with hW
  have hd : ∀ a, Ideal.Quotient.mk J (generatorMatrix k a).det = 1 := fun a => by
    have h := Ideal.Quotient.eq_zero_iff_mem.2 (hdet a)
    rwa [map_sub, map_one, sub_eq_zero] at h
  have hdetW : Ideal.Quotient.mk J W.det = 1 := by
    rw [hW, det_relatorMatrix, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact hd p.1
  have e00 : Ideal.Quotient.mk J (W 0 0) = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.2 h00
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one, sub_eq_zero] at h
  have e01 : Ideal.Quotient.mk J (W 0 1) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.2 h01
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero] at h
  have e10 : Ideal.Quotient.mk J (W 1 0) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.2 h10
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero] at h
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, e00, e01, one_mul, zero_mul, sub_zero]
    at hdetW
  rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one,
    hdetW, sub_self]

end Presented

/-- The equations of the presentation of the surface group of genus `g` in `SL₂` generate the
ideal of the `2 g + 3` surface equations: the determinants of the generators and the entries
`0 0`, `0 1` and `1 0` of the matrix of the relator minus `1`. -/
theorem span_presentedRelations_surfaceRelator (k : Type*) [CommRing k] (g : ℕ) :
    Ideal.span (presentedRelations k {surfaceRelator g}) =
      Ideal.span (Set.range (surfaceEquations k g)) := by
  have hdet : ∀ a : Fin g ⊕ Fin g, (generatorMatrix k a).det - 1 ∈
      Ideal.span (Set.range (surfaceEquations k g)) :=
    fun a => Ideal.subset_span ⟨Sum.inl a, rfl⟩
  have h00 : (relatorMatrix k (surfaceRelator g) - 1) 0 0 ∈
      Ideal.span (Set.range (surfaceEquations k g)) := Ideal.subset_span ⟨Sum.inr 0, rfl⟩
  have h01 : (relatorMatrix k (surfaceRelator g) - 1) 0 1 ∈
      Ideal.span (Set.range (surfaceEquations k g)) := Ideal.subset_span ⟨Sum.inr 1, rfl⟩
  have h10 : (relatorMatrix k (surfaceRelator g) - 1) 1 0 ∈
      Ideal.span (Set.range (surfaceEquations k g)) := Ideal.subset_span ⟨Sum.inr 2, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p (⟨a, rfl⟩ | ⟨r, hr, i, j, rfl⟩)
    · exact hdet a
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact relatorMatrix_sub_one_apply_one_one_mem k _ hdet h00 h01 h10
  · rw [Ideal.span_le]
    rintro p ⟨i, rfl⟩
    rcases i with a | i
    · exact Ideal.subset_span (Or.inl ⟨a, rfl⟩)
    · fin_cases i
      · exact Ideal.subset_span (Or.inr ⟨_, rfl, 0, 0, rfl⟩)
      · exact Ideal.subset_span (Or.inr ⟨_, rfl, 0, 1, rfl⟩)
      · exact Ideal.subset_span (Or.inr ⟨_, rfl, 1, 0, rfl⟩)

end CharacterVariety

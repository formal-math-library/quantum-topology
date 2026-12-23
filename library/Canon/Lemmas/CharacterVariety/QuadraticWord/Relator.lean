/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.Basic
import Canon.Lemmas.CharacterVariety.SurfaceGroup.FourthEntry
import Canon.Lemmas.CharacterVariety.SurfaceGroup.PresentedRepRing

/-!
# The equations of a quadratic word

The representations in `SL₂` of the one-relator group of a quadratic word, a product of
commutators `[a, b]` and squares `c²` of generators, are the zeros of the determinant equations of
the generators and of the entries of `W - 1`, where `W` is the matrix of the relator.  This file
replaces the matrix of the relator, which is defined through the reduced word, by the product
`quadraticMatrix` of the matrices of the factors, and keeps only three of its entries: the two
systems of equations generate the same ideal.

## Main definitions

* `CharacterVariety.QuadraticFactor.matrix k f`: the matrix of a factor, `A B adj(A) adj(B)` or
  `C C` in the generic matrices of its generators.
* `CharacterVariety.quadraticMatrix k fs`: the product of the matrices of the factors.
* `CharacterVariety.quadraticEquations k fs`: the determinant equations and the entries `0 0`,
  `0 1`, `1 0` of `quadraticMatrix k fs - 1`.

## Main results

* `CharacterVariety.map_mk_quadraticMatrix`: modulo the determinant equations the product of the
  matrices of the factors is the value on the quadratic word of the representation of the free
  group by the generic matrices.
* `CharacterVariety.span_presentedRelations_quadraticWord`: the equations of the presentation
  generate the ideal of `quadraticEquations`.
-/

namespace CharacterVariety

open Matrix

variable (k : Type*) [CommRing k] {α : Type*}

/-- The matrix of a factor of a quadratic word in the generic matrices of the generators:
`A B adj(A) adj(B)` for the commutator of `a` and `b`, and `C C` for the square of `c`. -/
noncomputable def QuadraticFactor.matrix :
    QuadraticFactor α → Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) k)
  | .comm a b => generatorMatrix k a * generatorMatrix k b * (generatorMatrix k a).adjugate *
      (generatorMatrix k b).adjugate
  | .sq c => generatorMatrix k c * generatorMatrix k c

/-- The product of the matrices of the factors of a quadratic word. -/
noncomputable def quadraticMatrix (fs : List (QuadraticFactor α)) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  (fs.map (QuadraticFactor.matrix k)).prod

/-- The equations of the representations of the group of a quadratic word: the determinants of
the generators and three entries of the product of the matrices of the factors. -/
noncomputable def quadraticEquations (fs : List (QuadraticFactor α)) :
    α ⊕ Fin 3 → MvPolynomial (α × Fin 2 × Fin 2) k :=
  Sum.elim (fun a => (generatorMatrix k a).det - 1)
    ![(quadraticMatrix k fs - 1) 0 0, (quadraticMatrix k fs - 1) 0 1,
      (quadraticMatrix k fs - 1) 1 0]

variable [DecidableEq α]

/-- Modulo the determinant equations, the product of the matrices of the factors of a quadratic
word is the value on the word of the representation of the free group which sends every generator
to the class of its generic matrix. -/
theorem map_mk_quadraticMatrix (fs : List (QuadraticFactor α)) :
    (quadraticMatrix k fs).map
        (Ideal.Quotient.mk (Ideal.span (presentedRelations k (∅ : Set (FreeGroup α))))) =
      (FreeGroup.lift (RepRing.generatorClass k (∅ : Set (FreeGroup α))) (quadraticWord fs)).1 := by
  induction fs with
  | nil =>
    rw [quadraticMatrix, quadraticWord, List.map_nil, List.prod_nil, List.map_nil, List.prod_nil,
      Matrix.map_one _ (map_zero _) (map_one _), map_one, SpecialLinearGroup.coe_one]
  | cons f fs ih =>
    have hf : (f.matrix k).map
        (Ideal.Quotient.mk (Ideal.span (presentedRelations k (∅ : Set (FreeGroup α))))) =
        (FreeGroup.lift (RepRing.generatorClass k (∅ : Set (FreeGroup α))) f.word).1 := by
      have hadj : ∀ a : α, ((generatorMatrix k a).adjugate).map
          (Ideal.Quotient.mk (Ideal.span (presentedRelations k (∅ : Set (FreeGroup α))))) =
          ((generatorMatrix k a).map (Ideal.Quotient.mk _)).adjugate := fun a =>
        (Ideal.Quotient.mk _).map_adjugate (generatorMatrix k a)
      cases f with
      | comm a b =>
        simp only [QuadraticFactor.matrix, QuadraticFactor.word, Matrix.map_mul, hadj, map_mul,
          map_inv, FreeGroup.lift_apply_of, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
        rfl
      | sq c =>
        simp only [QuadraticFactor.matrix, QuadraticFactor.word, Matrix.map_mul, map_mul,
          FreeGroup.lift_apply_of, SpecialLinearGroup.coe_mul]
        rfl
    have e1 : quadraticMatrix k (f :: fs) = f.matrix k * quadraticMatrix k fs := by
      rw [quadraticMatrix, List.map_cons, List.prod_cons, quadraticMatrix]
    have e2 : quadraticWord (f :: fs) = f.word * quadraticWord fs := by
      rw [quadraticWord, List.map_cons, List.prod_cons, quadraticWord]
    rw [e1, e2, Matrix.map_mul, hf, ih, map_mul, SpecialLinearGroup.coe_mul]

/-- The matrix of a quadratic word and the product of the matrices of its factors have the same
entries modulo every ideal which contains the determinant equations of the generators. -/
theorem relatorMatrix_quadraticWord_sub_quadraticMatrix_apply_mem
    {J : Ideal (MvPolynomial (α × Fin 2 × Fin 2) k)}
    (hdet : ∀ a, (generatorMatrix k a).det - 1 ∈ J) (fs : List (QuadraticFactor α))
    (i j : Fin 2) : (relatorMatrix k (quadraticWord fs) - quadraticMatrix k fs) i j ∈ J := by
  have hle : Ideal.span (presentedRelations k (∅ : Set (FreeGroup α))) ≤ J := by
    rw [Ideal.span_le]
    rintro p (⟨a, rfl⟩ | ⟨r, hr, -⟩)
    · exact hdet a
    · exact absurd hr (Set.notMem_empty r)
  have h := (RepRing.coe_lift_generatorClass k (∅ : Set (FreeGroup α))
    (quadraticWord fs)).symm.trans (map_mk_quadraticMatrix k fs).symm
  have hij := congrFun (congrFun h i) j
  rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq] at hij
  exact hle hij

/-- The equations of the presentation by a quadratic word in `SL₂` generate the ideal of the
determinant equations of the generators and of the entries `0 0`, `0 1` and `1 0` of the product of
the matrices of the factors minus `1`. -/
theorem span_presentedRelations_quadraticWord (fs : List (QuadraticFactor α)) :
    Ideal.span (presentedRelations k {quadraticWord fs}) =
      Ideal.span (Set.range (quadraticEquations k fs)) := by
  have hdet : ∀ a : α, (generatorMatrix k a).det - 1 ∈
      Ideal.span (Set.range (quadraticEquations k fs)) :=
    fun a => Ideal.subset_span ⟨Sum.inl a, rfl⟩
  have hdet' : ∀ a : α, (generatorMatrix k a).det - 1 ∈
      Ideal.span (presentedRelations k {quadraticWord fs}) :=
    fun a => Ideal.subset_span (Or.inl ⟨a, rfl⟩)
  -- an entry of the matrix of the word minus `1` lies in an ideal with the determinant
  -- equations as soon as the entry of the product of the factors does, and conversely
  have key : ∀ (J : Ideal (MvPolynomial (α × Fin 2 × Fin 2) k)),
      (∀ a, (generatorMatrix k a).det - 1 ∈ J) → ∀ i j : Fin 2,
      ((relatorMatrix k (quadraticWord fs) - 1) i j ∈ J ↔ (quadraticMatrix k fs - 1) i j ∈ J) := by
    intro J hJ i j
    have h := relatorMatrix_quadraticWord_sub_quadraticMatrix_apply_mem k hJ fs i j
    have e : (relatorMatrix k (quadraticWord fs) - 1) i j =
        (quadraticMatrix k fs - 1) i j +
          (relatorMatrix k (quadraticWord fs) - quadraticMatrix k fs) i j := by
      simp only [Matrix.sub_apply]
      ring
    rw [e]
    exact ⟨fun h' => (J.add_mem_iff_left h).1 h', fun h' => J.add_mem h' h⟩
  have h00 : (quadraticMatrix k fs - 1) 0 0 ∈ Ideal.span (Set.range (quadraticEquations k fs)) :=
    Ideal.subset_span ⟨Sum.inr 0, rfl⟩
  have h01 : (quadraticMatrix k fs - 1) 0 1 ∈ Ideal.span (Set.range (quadraticEquations k fs)) :=
    Ideal.subset_span ⟨Sum.inr 1, rfl⟩
  have h10 : (quadraticMatrix k fs - 1) 1 0 ∈ Ideal.span (Set.range (quadraticEquations k fs)) :=
    Ideal.subset_span ⟨Sum.inr 2, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p (⟨a, rfl⟩ | ⟨r, hr, i, j, rfl⟩)
    · exact hdet a
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      have g00 := (key _ hdet 0 0).2 h00
      have g01 := (key _ hdet 0 1).2 h01
      have g10 := (key _ hdet 1 0).2 h10
      fin_cases i <;> fin_cases j
      · exact g00
      · exact g01
      · exact g10
      · exact relatorMatrix_sub_one_apply_one_one_mem k _ hdet g00 g01 g10
  · rw [Ideal.span_le]
    rintro p ⟨i, rfl⟩
    rcases i with a | i
    · exact hdet' a
    · have hmem : ∀ i j : Fin 2, (relatorMatrix k (quadraticWord fs) - 1) i j ∈
          Ideal.span (presentedRelations k {quadraticWord fs}) := fun i j =>
        Ideal.subset_span (Or.inr ⟨_, rfl, i, j, rfl⟩)
      fin_cases i
      · exact (key _ hdet' 0 0).1 (hmem 0 0)
      · exact (key _ hdet' 0 1).1 (hmem 0 1)
      · exact (key _ hdet' 1 0).1 (hmem 1 0)

end CharacterVariety

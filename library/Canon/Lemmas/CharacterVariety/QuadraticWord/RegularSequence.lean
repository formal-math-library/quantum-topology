/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.Jacobian
import Canon.Lemmas.RingTheory.MvPolynomial.MonicRegular
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.LinearCombination

/-!
# A regular sequence for the factors of a quadratic word that are not regular

A point of the affine space with coordinates `α × Fin 2 × Fin 2` is a family of matrices, one for
each generator.  For a list `fs` of commutators and squares of distinct generators this file gives
a weakly regular sequence of polynomials, four for each commutator and two for each square, which
vanish at every family of matrices of determinant `1` at which no factor is regular: every
commutator `[a, b]` has commuting matrices and every square `c²` has a matrix of trace `0`.  When
the factors use every generator once the sequence has twice as many members as there are
generators.

For the commutator of `A = (a b; c d)` and `B = (p q; r s)` the four polynomials are those of the
orientable case, `b² r² - (s - p + c) q b r + (d - a) q² r`, the entry `c (p - s) - r (a - d)` of
`A B - B A`, `det A - 1` and `det B - 1`; each becomes monic in a variable, `r`, `c`, `a`, `p`
respectively, that the earlier ones do not involve, after a shear of one variable
(`b ↦ b + r`, `s ↦ s + p - c`, `d ↦ d + a`, `s ↦ s + p`).  For the square of `C = (a b; c d)` the
two polynomials are `a² + b c + 1`, which is `-det C + 1` when `tr C = 0`, and `a + d`.

## Main definitions and results

* `MvPolynomial.isWeaklyRegular_append_singleton_of_monic`: a weakly regular list stays weakly
  regular when a polynomial is appended which, after a change of variables, is monic in a variable
  that the members of the list do not involve.
* `MvPolynomial.shearEquiv`: the change of variables which adds to one variable a polynomial in
  the others.
* `CharacterVariety.QuadraticFactor.sequence`, `CharacterVariety.quadraticSequence`: the
  polynomials of a factor and of a list of factors.
* `CharacterVariety.isWeaklyRegular_quadraticSequence`: they form a weakly regular sequence.
* `CharacterVariety.exists_isWeaklyRegular_forall_eval_eq_zero_of_isQuadraticSystem`: the
  statement used for the Jacobian criterion.
-/

namespace MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*}

/-- A weakly regular list of polynomials stays weakly regular when a polynomial `p` is appended
such that, after a change of variables `ψ`, the polynomial `p` is monic in a variable `X v` (a
power of `X v` plus lower powers with coefficients in which `X v` does not occur) and `X v` does
not occur in the members of the list. -/
theorem isWeaklyRegular_append_singleton_of_monic {l : List (MvPolynomial σ R)}
    (hl : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) l)
    (ψ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) (v : σ) {p : MvPolynomial σ R} {d : ℕ}
    {c : Fin d → MvPolynomial σ R} (hc : ∀ m, c m ∈ supported R {y | y ≠ v})
    (hp : ψ p = X v ^ d + ∑ m, c m * X v ^ (m : ℕ))
    (hlow : ∀ u ∈ l, ψ u ∈ supported R {y | y ≠ v}) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) (l ++ [p]) := by
  refine (RingTheory.Sequence.isWeaklyRegular_append_iff _ l [p]).2
    ⟨hl, (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ p).2 ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro u hu
  rw [smul_eq_mul, Ideal.mul_top] at hu ⊢
  have hG : (ψ : MvPolynomial σ R → MvPolynomial σ R) '' {a | a ∈ l} ⊆
      supported R {y | y ≠ v} := by
    rintro _ ⟨a, ha, rfl⟩
    exact hlow a ha
  have hmap : (Ideal.ofList l).map ψ.toRingEquiv =
      Ideal.span ((ψ : MvPolynomial σ R → MvPolynomial σ R) '' {a | a ∈ l}) := by
    rw [Ideal.ofList, Ideal.map_span]
    rfl
  have h1 : ψ.toRingEquiv (p * u) ∈ (Ideal.ofList l).map ψ.toRingEquiv :=
    Ideal.mem_map_of_mem _ hu
  rw [hmap, map_mul] at h1
  have h2 : ψ.toRingEquiv p = X v ^ d + ∑ m, c m * X v ^ (m : ℕ) := by simpa using hp
  rw [h2] at h1
  have h3 := mem_span_of_monic_mul_mem v hG hc h1
  rw [← hmap] at h3
  exact Ideal.apply_mem_of_equiv_iff.1 h3

variable [DecidableEq σ]

/-- The change of variables which adds to the variable `X y` a polynomial `q` in which `X y` does
not occur, and fixes the other variables. -/
noncomputable def shearEquiv (y : σ) {q : MvPolynomial σ R} (hq : q ∈ supported R {l | l ≠ y}) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval (Function.update X y (X y + q)))
    (aeval (Function.update X y (X y - q)))
    (algHom_ext fun z => by
      by_cases hz : z = y
      · subst hz
        simp [aeval_update_X_of_mem_supported _ _ hq]
      · simp [Function.update_of_ne hz])
    (algHom_ext fun z => by
      by_cases hz : z = y
      · subst hz
        simp [aeval_update_X_of_mem_supported _ _ hq]
      · simp [Function.update_of_ne hz])

/-- The shear is the substitution of `X y + q` for `X y`. -/
theorem shearEquiv_apply (y : σ) {q : MvPolynomial σ R} (hq : q ∈ supported R {l | l ≠ y})
    (p : MvPolynomial σ R) : shearEquiv y hq p = aeval (Function.update X y (X y + q)) p :=
  rfl

/-- The result of substituting `0` for the variable `X v` does not involve `X v`. -/
theorem aeval_update_zero_mem_supported (v : σ) (p : MvPolynomial σ R) :
    aeval (Function.update X v 0) p ∈ supported R {y | y ≠ v} := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p z hp =>
    rw [map_mul, aeval_X]
    refine Subalgebra.mul_mem _ hp ?_
    by_cases hz : z = v
    · rw [hz, Function.update_self]
      exact Subalgebra.zero_mem _
    · rw [Function.update_of_ne hz]
      exact Algebra.subset_adjoin (Set.mem_image_of_mem _ hz)

/-- A polynomial which is not changed by the substitution of `0` for the variable `X v` does not
involve `X v`. -/
theorem mem_supported_of_aeval_update_zero {v : σ} {p : MvPolynomial σ R}
    (h : aeval (Function.update X v 0) p = p) : p ∈ supported R {y | y ≠ v} :=
  h ▸ aeval_update_zero_mem_supported v p

end MvPolynomial

namespace CharacterVariety

open MvPolynomial

variable (k : Type*) [CommRing k] {α : Type*}

/-- The four polynomials of the commutator of the generators `a` and `b`, with matrices
`A = (a b; c d)` and `B = (p q; r s)`: `b² r² - (s - p + c) q b r + (d - a) q² r`, the entry
`c (p - s) - r (a - d)` of `A B - B A`, and the two determinants minus `1`. -/
noncomputable def commPolynomial (a b : α) : Fin 4 → MvPolynomial (α × Fin 2 × Fin 2) k :=
  ![X (a, 0, 1) ^ 2 * X (b, 1, 0) ^ 2 -
      (X (b, 1, 1) - X (b, 0, 0) + X (a, 1, 0)) * X (b, 0, 1) * X (a, 0, 1) * X (b, 1, 0) +
      (X (a, 1, 1) - X (a, 0, 0)) * X (b, 0, 1) ^ 2 * X (b, 1, 0),
    X (a, 1, 0) * (X (b, 0, 0) - X (b, 1, 1)) - X (b, 1, 0) * (X (a, 0, 0) - X (a, 1, 1)),
    X (a, 0, 0) * X (a, 1, 1) - X (a, 0, 1) * X (a, 1, 0) - 1,
    X (b, 0, 0) * X (b, 1, 1) - X (b, 0, 1) * X (b, 1, 0) - 1]

/-- The two polynomials of the square of the generator `c`, with matrix `C = (a b; c d)`:
`a² + b c + 1` and the trace `a + d`. -/
noncomputable def sqPolynomial (c : α) : Fin 2 → MvPolynomial (α × Fin 2 × Fin 2) k :=
  ![X (c, 0, 0) ^ 2 + X (c, 0, 1) * X (c, 1, 0) + 1, X (c, 0, 0) + X (c, 1, 1)]

/-- The polynomials of a factor of a quadratic word: four for a commutator, two for a square. -/
noncomputable def QuadraticFactor.sequence :
    QuadraticFactor α → List (MvPolynomial (α × Fin 2 × Fin 2) k)
  | .comm a b => List.ofFn (commPolynomial k a b)
  | .sq c => List.ofFn (sqPolynomial k c)

/-- The polynomials of the factors of a quadratic word, factor after factor. -/
noncomputable def quadraticSequence (fs : List (QuadraticFactor α)) :
    List (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  fs.flatMap (QuadraticFactor.sequence k)

variable {k}

section Regular

variable [DecidableEq α] {l : List (MvPolynomial (α × Fin 2 × Fin 2) k)}

/-- Appending the four polynomials of a commutator of two distinct generators to a weakly regular
list of polynomials in the variables of the other generators gives a weakly regular list. -/
theorem isWeaklyRegular_append_ofFn_commPolynomial
    (hl : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k) l) {a b : α}
    (hab : a ≠ b)
    (hsupp : ∀ u ∈ l, u ∈ supported k {y : α × Fin 2 × Fin 2 | y.1 ≠ a ∧ y.1 ≠ b}) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ List.ofFn (commPolynomial k a b)) := by
  have hba : b ≠ a := hab.symm
  -- the members of `l` involve no variable of `a` or `b`, and are fixed by the shears
  have hl' : ∀ y : α × Fin 2 × Fin 2, (y.1 = a ∨ y.1 = b) → ∀ u ∈ l,
      u ∈ supported k {z | z ≠ y} := by
    intro y hy u hu
    refine supported_mono ?_ (hsupp u hu)
    rintro z ⟨hza, hzb⟩ rfl
    rcases hy with h | h
    · exact hza h
    · exact hzb h
  have hfix : ∀ (y : α × Fin 2 × Fin 2) (q : MvPolynomial (α × Fin 2 × Fin 2) k),
      (y.1 = a ∨ y.1 = b) → ∀ u ∈ l, aeval (Function.update X y (X y + q)) u = u :=
    fun y q hy u hu => aeval_update_X_of_mem_supported y _ (hl' y hy u hu)
  -- the first polynomial is monic in `r` after `b ↦ b + r`
  have h1 : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ [commPolynomial k a b 0]) := by
    have hq : (X (b, 1, 0) : MvPolynomial (α × Fin 2 × Fin 2) k) ∈
        supported k {z | z ≠ (a, 0, 1)} :=
      Algebra.subset_adjoin (Set.mem_image_of_mem _ (by simp [hba]))
    refine isWeaklyRegular_append_singleton_of_monic hl (shearEquiv (a, 0, 1) hq) (b, 1, 0)
      (d := 4) (c := ![0,
        (X (a, 1, 1) - X (a, 0, 0)) * X (b, 0, 1) ^ 2 -
          (X (b, 1, 1) - X (b, 0, 0) + X (a, 1, 0)) * X (b, 0, 1) * X (a, 0, 1),
        X (a, 0, 1) ^ 2 - (X (b, 1, 1) - X (b, 0, 0) + X (a, 1, 0)) * X (b, 0, 1),
        X (a, 0, 1) + X (a, 0, 1)]) ?_ ?_ ?_
    · intro m
      refine mem_supported_of_aeval_update_zero ?_
      fin_cases m <;> simp [hab]
    · simp [commPolynomial, shearEquiv_apply, hba, Fin.sum_univ_four]
      ring
    · intro u hu
      rw [shearEquiv_apply, hfix _ _ (Or.inl rfl) u hu]
      exact hl' _ (Or.inr rfl) u hu
  -- the second polynomial is monic in `c` after `s ↦ s + p - c`
  have h2 : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ [commPolynomial k a b 0] ++ [commPolynomial k a b 1]) := by
    have hq : (X (b, 0, 0) - X (a, 1, 0) : MvPolynomial (α × Fin 2 × Fin 2) k) ∈
        supported k {z | z ≠ (b, 1, 1)} :=
      Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by simp)))
        (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by simp [hab])))
    refine isWeaklyRegular_append_singleton_of_monic h1 (shearEquiv (b, 1, 1) hq) (a, 1, 0)
      (d := 2) (c := ![-(X (b, 1, 0) * (X (a, 0, 0) - X (a, 1, 1))), -X (b, 1, 1)]) ?_ ?_ ?_
    · intro m
      refine mem_supported_of_aeval_update_zero ?_
      fin_cases m <;> simp [hba]
    · simp [commPolynomial, shearEquiv_apply, hab, Fin.sum_univ_two]
      ring
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · rw [shearEquiv_apply, hfix _ _ (Or.inr rfl) u hu]
        exact hl' _ (Or.inl rfl) u hu
      · rw [List.mem_singleton] at hu
        subst hu
        refine mem_supported_of_aeval_update_zero ?_
        simp [commPolynomial, shearEquiv_apply, hab, hba]
        ring
  -- the determinant of `A` is monic in `a` after `d ↦ d + a`
  have h3 : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ [commPolynomial k a b 0] ++ [commPolynomial k a b 1] ++ [commPolynomial k a b 2]) := by
    have hq : (X (a, 0, 0) : MvPolynomial (α × Fin 2 × Fin 2) k) ∈
        supported k {z | z ≠ (a, 1, 1)} :=
      Algebra.subset_adjoin (Set.mem_image_of_mem _ (by simp))
    refine isWeaklyRegular_append_singleton_of_monic h2 (shearEquiv (a, 1, 1) hq) (a, 0, 0)
      (d := 2) (c := ![-(X (a, 0, 1) * X (a, 1, 0)) - 1, X (a, 1, 1)]) ?_ ?_ ?_
    · intro m
      refine mem_supported_of_aeval_update_zero ?_
      fin_cases m <;> simp
    · simp [commPolynomial, shearEquiv_apply, Fin.sum_univ_two]
      ring
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · rcases List.mem_append.1 hu with hu | hu
        · rw [shearEquiv_apply, hfix _ _ (Or.inl rfl) u hu]
          exact hl' _ (Or.inl rfl) u hu
        · rw [List.mem_singleton] at hu
          subst hu
          refine mem_supported_of_aeval_update_zero ?_
          simp [commPolynomial, shearEquiv_apply, hba]
      · rw [List.mem_singleton] at hu
        subst hu
        refine mem_supported_of_aeval_update_zero ?_
        simp [commPolynomial, shearEquiv_apply, hba]
  -- the determinant of `B` is monic in `p` after `s ↦ s + p`
  have h4 : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ [commPolynomial k a b 0] ++ [commPolynomial k a b 1] ++ [commPolynomial k a b 2] ++
        [commPolynomial k a b 3]) := by
    have hq : (X (b, 0, 0) : MvPolynomial (α × Fin 2 × Fin 2) k) ∈
        supported k {z | z ≠ (b, 1, 1)} :=
      Algebra.subset_adjoin (Set.mem_image_of_mem _ (by simp))
    refine isWeaklyRegular_append_singleton_of_monic h3 (shearEquiv (b, 1, 1) hq) (b, 0, 0)
      (d := 2) (c := ![-(X (b, 0, 1) * X (b, 1, 0)) - 1, X (b, 1, 1)]) ?_ ?_ ?_
    · intro m
      refine mem_supported_of_aeval_update_zero ?_
      fin_cases m <;> simp
    · simp [commPolynomial, shearEquiv_apply, Fin.sum_univ_two]
      ring
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · rcases List.mem_append.1 hu with hu | hu
        · rcases List.mem_append.1 hu with hu | hu
          · rw [shearEquiv_apply, hfix _ _ (Or.inr rfl) u hu]
            exact hl' _ (Or.inr rfl) u hu
          · rw [List.mem_singleton] at hu
            subst hu
            refine mem_supported_of_aeval_update_zero ?_
            simp [commPolynomial, shearEquiv_apply, hab]
        · rw [List.mem_singleton] at hu
          subst hu
          refine mem_supported_of_aeval_update_zero ?_
          simp [commPolynomial, shearEquiv_apply, hab]
      · rw [List.mem_singleton] at hu
        subst hu
        refine mem_supported_of_aeval_update_zero ?_
        simp [commPolynomial, shearEquiv_apply, hab]
  have e : l ++ List.ofFn (commPolynomial k a b) = l ++ [commPolynomial k a b 0] ++
      [commPolynomial k a b 1] ++ [commPolynomial k a b 2] ++ [commPolynomial k a b 3] := by
    simp [List.ofFn_succ, Fin.succ]
  rw [e]
  exact h4

/-- Appending the two polynomials of the square of a generator to a weakly regular list of
polynomials in the variables of the other generators gives a weakly regular list. -/
theorem isWeaklyRegular_append_ofFn_sqPolynomial
    (hl : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k) l) (c : α)
    (hsupp : ∀ u ∈ l, u ∈ supported k {y : α × Fin 2 × Fin 2 | y.1 ≠ c}) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ List.ofFn (sqPolynomial k c)) := by
  have hl' : ∀ y : α × Fin 2 × Fin 2, y.1 = c → ∀ u ∈ l, u ∈ supported k {z | z ≠ y} := by
    intro y hy u hu
    refine supported_mono ?_ (hsupp u hu)
    rintro z hz rfl
    exact hz hy
  -- the first polynomial is monic in `a`
  have h1 : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ [sqPolynomial k c 0]) := by
    refine isWeaklyRegular_append_singleton_of_monic hl AlgEquiv.refl (c, 0, 0)
      (d := 2) (c := ![X (c, 0, 1) * X (c, 1, 0) + 1, 0]) ?_ ?_ ?_
    · intro m
      refine mem_supported_of_aeval_update_zero ?_
      fin_cases m <;> simp
    · simp [sqPolynomial, Fin.sum_univ_two]
      ring
    · intro u hu
      exact hl' _ rfl u hu
  -- the trace is monic in `d`
  have h2 : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ [sqPolynomial k c 0] ++ [sqPolynomial k c 1]) := by
    refine isWeaklyRegular_append_singleton_of_monic h1 AlgEquiv.refl (c, 1, 1)
      (d := 1) (c := ![X (c, 0, 0)]) ?_ ?_ ?_
    · intro m
      refine mem_supported_of_aeval_update_zero ?_
      fin_cases m
      simp
    · simp [sqPolynomial]
      ring
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact hl' _ rfl u hu
      · rw [List.mem_singleton] at hu
        subst hu
        refine mem_supported_of_aeval_update_zero ?_
        simp [sqPolynomial]
  have e : l ++ List.ofFn (sqPolynomial k c) =
      l ++ [sqPolynomial k c 0] ++ [sqPolynomial k c 1] := by
    simp [List.ofFn_succ]
  rw [e]
  exact h2

/-- Appending the polynomials of a factor to a weakly regular list of polynomials in the variables
of the generators which the factor does not use gives a weakly regular list. -/
theorem isWeaklyRegular_append_sequence
    (hl : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k) l)
    {f : QuadraticFactor α} (hf : f.support.Nodup)
    (hsupp : ∀ u ∈ l, u ∈ supported k {y : α × Fin 2 × Fin 2 | y.1 ∉ f.support}) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (l ++ f.sequence k) := by
  cases f with
  | comm a b =>
    have hab : a ≠ b := by
      intro hab
      simp [QuadraticFactor.support, hab] at hf
    refine isWeaklyRegular_append_ofFn_commPolynomial hl hab fun u hu =>
      supported_mono ?_ (hsupp u hu)
    intro y hy
    simpa [QuadraticFactor.support] using hy
  | sq c =>
    refine isWeaklyRegular_append_ofFn_sqPolynomial hl c fun u hu =>
      supported_mono ?_ (hsupp u hu)
    intro y hy
    simpa [QuadraticFactor.support] using hy

omit [DecidableEq α] in
/-- The polynomials of a factor involve only the variables of the generators of the factor. -/
theorem QuadraticFactor.sequence_subset_supported (f : QuadraticFactor α) :
    ∀ u ∈ f.sequence k, u ∈ supported k {y : α × Fin 2 × Fin 2 | y.1 ∈ f.support} := by
  intro u hu
  cases f with
  | comm a b =>
    obtain ⟨m, rfl⟩ := (List.mem_ofFn' _ _).1 hu
    fin_cases m <;>
      simp only [commPolynomial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      repeat' first
        | with_reducible apply Subalgebra.pow_mem
        | with_reducible apply Subalgebra.add_mem
        | with_reducible apply Subalgebra.sub_mem
        | with_reducible apply Subalgebra.mul_mem
        | with_reducible exact Subalgebra.one_mem _
        | exact Algebra.subset_adjoin (Set.mem_image_of_mem _
            (by simp [QuadraticFactor.support]))
  | sq c =>
    obtain ⟨m, rfl⟩ := (List.mem_ofFn' _ _).1 hu
    fin_cases m <;>
      simp only [sqPolynomial, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] <;>
      repeat' first
        | with_reducible apply Subalgebra.pow_mem
        | with_reducible apply Subalgebra.add_mem
        | with_reducible apply Subalgebra.mul_mem
        | with_reducible exact Subalgebra.one_mem _
        | exact Algebra.subset_adjoin (Set.mem_image_of_mem _
            (by simp [QuadraticFactor.support]))

/-- Appending the polynomials of a list of factors, no generator of which is used twice, to a
weakly regular list of polynomials in the variables of the generators which the factors do not
use gives a weakly regular list. -/
theorem isWeaklyRegular_append_quadraticSequence :
    ∀ (fs : List (QuadraticFactor α)), (fs.flatMap QuadraticFactor.support).Nodup →
      ∀ {l : List (MvPolynomial (α × Fin 2 × Fin 2) k)},
        RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k) l →
        (∀ u ∈ l, u ∈ supported k
          {y : α × Fin 2 × Fin 2 | y.1 ∉ fs.flatMap QuadraticFactor.support}) →
        RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
          (l ++ quadraticSequence k fs)
  | [], _, l, hl, _ => by simpa [quadraticSequence] using hl
  | f :: fs, hfs, l, hl, hsupp => by
    rw [List.flatMap_cons, List.nodup_append] at hfs
    obtain ⟨hf, hfs', hdisj⟩ := hfs
    have e : l ++ quadraticSequence k (f :: fs) =
        (l ++ f.sequence k) ++ quadraticSequence k fs := by
      simp [quadraticSequence]
    rw [e]
    refine isWeaklyRegular_append_quadraticSequence fs hfs'
      (isWeaklyRegular_append_sequence hl hf fun u hu => supported_mono ?_ (hsupp u hu)) ?_
    · intro y hy h
      exact hy (by simp [h])
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · refine supported_mono ?_ (hsupp u hu)
        intro y hy h
        exact hy (by simp [List.mem_flatMap.1 h])
      · refine supported_mono ?_ (f.sequence_subset_supported u hu)
        intro y hy h
        exact hdisj _ hy _ h rfl

/-- **The polynomials of the factors of a quadratic word form a weakly regular sequence**, when
no generator is used twice. -/
theorem isWeaklyRegular_quadraticSequence {fs : List (QuadraticFactor α)}
    (hfs : (fs.flatMap QuadraticFactor.support).Nodup) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k)
      (quadraticSequence k fs) := by
  simpa using isWeaklyRegular_append_quadraticSequence fs hfs
    (RingTheory.Sequence.IsWeaklyRegular.nil _ (MvPolynomial (α × Fin 2 × Fin 2) k))
    (by simp)

end Regular

/-- The number of polynomials of a list of factors is twice the number of generators used. -/
theorem length_quadraticSequence (fs : List (QuadraticFactor α)) :
    (quadraticSequence k fs).length = 2 * (fs.flatMap QuadraticFactor.support).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have e : quadraticSequence k (f :: fs) = f.sequence k ++ quadraticSequence k fs := by
      simp [quadraticSequence]
    have hf : (f.sequence k).length = 2 * f.support.length := by
      cases f <;> simp [QuadraticFactor.sequence, QuadraticFactor.support]
    rw [e, List.length_append, List.flatMap_cons, List.length_append, mul_add, ih, hf]

/-- A list of factors which uses every generator exactly once uses as many generators as there
are. -/
theorem IsQuadraticSystem.length_flatMap_support [Fintype α] {fs : List (QuadraticFactor α)}
    (hfs : IsQuadraticSystem fs) :
    (fs.flatMap QuadraticFactor.support).length = Fintype.card α := by
  classical
  have h : (fs.flatMap QuadraticFactor.support).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun a => List.mem_toFinset.2 (hfs.2 a)
  rw [← List.toFinset_card_of_nodup hfs.1, h, Finset.card_univ]

/-- The polynomials of a factor vanish at the points whose matrices have determinant `1` and at
which the factor is not regular. -/
theorem QuadraticFactor.eval_sequence_eq_zero {x : α × Fin 2 × Fin 2 → k}
    (hdet : ∀ a, (pointMatrix x a).det = 1) {f : QuadraticFactor α} (hf : ¬ f.IsRegularAt x) :
    ∀ u ∈ f.sequence k, eval x u = 0 := by
  intro u hu
  cases f with
  | comm a b =>
    obtain ⟨m, rfl⟩ := (List.mem_ofFn' _ _).1 hu
    have hAB : pointMatrix x a * pointMatrix x b = pointMatrix x b * pointMatrix x a :=
      not_not.1 hf
    have hA := hdet a
    have hB := hdet b
    have h00 := congrFun (congrFun hAB 0) 0
    have h10 := congrFun (congrFun hAB 1) 0
    rw [Matrix.det_fin_two] at hA hB
    simp only [pointMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00 h10 hA hB
    fin_cases m <;> simp [commPolynomial]
    · linear_combination (x (b, 0, 1)) ^ 2 * h10 +
        (x (a, 0, 1) * x (b, 1, 0) + x (a, 1, 0) * x (b, 0, 1) -
          (x (b, 1, 1) - x (b, 0, 0) + x (a, 1, 0)) * x (b, 0, 1)) * h00
    · linear_combination h10
    · linear_combination hA
    · linear_combination hB
  | sq c =>
    obtain ⟨m, rfl⟩ := (List.mem_ofFn' _ _).1 hu
    have htr : (pointMatrix x c).trace = 0 := not_not.1 hf
    have hC := hdet c
    rw [Matrix.det_fin_two] at hC
    rw [Matrix.trace_fin_two] at htr
    simp only [pointMatrix, Matrix.of_apply] at htr hC
    fin_cases m <;> simp [sqPolynomial]
    · linear_combination x (c, 0, 0) * htr - hC
    · linear_combination htr

/-- For a list of factors which uses every generator exactly once there is a weakly regular
sequence, twice as long as there are generators, of polynomials that vanish at every family of
matrices of determinant `1` at which no factor is regular. -/
theorem exists_isWeaklyRegular_forall_eval_eq_zero_of_isQuadraticSystem (k : Type*) [CommRing k]
    [Fintype α] [DecidableEq α] {fs : List (QuadraticFactor α)} (hfs : IsQuadraticSystem fs) :
    ∃ hs : List (MvPolynomial (α × Fin 2 × Fin 2) k),
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (α × Fin 2 × Fin 2) k) hs ∧
      hs.length = 2 * Fintype.card α ∧
      ∀ x : α × Fin 2 × Fin 2 → k, (∀ a, (pointMatrix x a).det = 1) →
        (∀ f ∈ fs, ¬ f.IsRegularAt x) → ∀ h ∈ hs, eval x h = 0 := by
  refine ⟨quadraticSequence k fs, isWeaklyRegular_quadraticSequence hfs.1, ?_,
    fun x hdet hreg h hh => ?_⟩
  · rw [length_quadraticSequence, hfs.length_flatMap_support]
  · obtain ⟨f, hf, hu⟩ := List.mem_flatMap.1 hh
    exact QuadraticFactor.eval_sequence_eq_zero hdet (hreg f hf) h hu

end CharacterVariety

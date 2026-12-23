/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.RegularSequence
import Canon.Lemmas.CharacterVariety.SurfaceGroup.SkeinReduced
import Canon.Lemmas.RingTheory.Jacobian.Reduced

/-!
# Quadratic words on an odd number of generators

A quadratic system on an odd number of generators has an odd number of squares.  At a
representation in `SL₂` at which no factor is regular, the matrices of each commutator commute and
the matrix of each square has trace `0`, hence square `-1`; the relator then takes the value
`(-1) ^ m`, where `m` is the number of squares.  For `m` odd this is not the identity, so every
representation has a regular factor, the Jacobian of the equations is surjective at every zero,
and the representation scheme is smooth.  In particular the skein algebra over `ℂ` of the group
is reduced.  These are the groups of the closed non-orientable surfaces of odd Euler
characteristic.

## Main results

* `CharacterVariety.map_eval_quadraticMatrix_of_forall_not_isRegularAt`: the value of the relator
  at a point without regular factor.
* `CharacterVariety.exists_isRegularAt_of_odd`: on an odd number of generators every zero of the
  equations has a regular factor.
* `CharacterVariety.isReduced_groupSkeinAlgebra_quadraticWord_of_odd`: the skein algebra over `ℂ`
  is reduced.
-/

namespace CharacterVariety

open Matrix RingTheory.Sequence

section Regular

variable {R : Type*} [CommRing R]

/-- The constant sequence `1, …, 1` is weakly regular on every module. -/
theorem isWeaklyRegular_replicate_one (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    IsWeaklyRegular M (List.replicate n (1 : R)) := by
  induction n generalizing M with
  | zero => exact IsWeaklyRegular.nil R M
  | succ n ih => exact IsWeaklyRegular.cons (IsSMulRegular.one M) (ih _)

end Regular

section Singular

variable {k : Type*} [CommRing k] {α : Type*}

/-- A matrix of determinant `1` and trace `0` has square `-1`. -/
theorem mul_self_eq_neg_one_of_trace_eq_zero {C : Matrix (Fin 2) (Fin 2) k} (hdet : C.det = 1)
    (htr : C.trace = 0) : C * C = -1 := by
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  have h00 : C 0 0 * C 0 0 + C 0 1 * C 1 0 = -1 := by linear_combination C 0 0 * htr - hdet
  have h01 : C 0 0 * C 0 1 + C 0 1 * C 1 1 = 0 := by linear_combination C 0 1 * htr
  have h10 : C 1 0 * C 0 0 + C 1 1 * C 1 0 = 0 := by linear_combination C 1 0 * htr
  have h11 : C 1 0 * C 0 1 + C 1 1 * C 1 1 = -1 := by linear_combination C 1 1 * htr - hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]

/-- At a point all of whose matrices have determinant `1`, the matrix of a factor that is not
regular is `1` for a commutator and `-1` for a square. -/
theorem QuadraticFactor.map_eval_matrix_of_not_isRegularAt {x : α × Fin 2 × Fin 2 → k}
    (hdet : ∀ a, (pointMatrix x a).det = 1) {f : QuadraticFactor α} (hf : ¬ f.IsRegularAt x) :
    (f.matrix k).map (MvPolynomial.eval x) =
      (-1 : k) ^ f.support.length • (1 : Matrix (Fin 2) (Fin 2) k) := by
  cases f with
  | comm a b =>
    have hc : pointMatrix x a * pointMatrix x b = pointMatrix x b * pointMatrix x a :=
      not_not.mp hf
    rw [QuadraticFactor.map_eval_matrix_comm, hc, mul_assoc (pointMatrix x b), mul_adjugate,
      hdet, one_smul, mul_one, mul_adjugate, hdet, one_smul]
    simp [QuadraticFactor.support]
  | sq c =>
    have hc : (pointMatrix x c).trace = 0 := not_not.mp hf
    rw [QuadraticFactor.map_eval_matrix_sq, mul_self_eq_neg_one_of_trace_eq_zero (hdet c) hc]
    simp [QuadraticFactor.support]

/-- At a point all of whose matrices have determinant `1` and at which no factor is regular, the
product of the matrices of the factors is `1` or `-1`, according to the parity of the number of
generators used. -/
theorem map_eval_quadraticMatrix_of_forall_not_isRegularAt {x : α × Fin 2 × Fin 2 → k}
    (hdet : ∀ a, (pointMatrix x a).det = 1) (fs : List (QuadraticFactor α))
    (hfs : ∀ f ∈ fs, ¬ f.IsRegularAt x) :
    (quadraticMatrix k fs).map (MvPolynomial.eval x) =
      (-1 : k) ^ (fs.flatMap QuadraticFactor.support).length • (1 : Matrix (Fin 2) (Fin 2) k) := by
  induction fs with
  | nil => simp [quadraticMatrix]
  | cons f fs ih =>
    have e : quadraticMatrix k (f :: fs) = f.matrix k * quadraticMatrix k fs := by
      rw [quadraticMatrix, List.map_cons, List.prod_cons, quadraticMatrix]
    rw [e, Matrix.map_mul, QuadraticFactor.map_eval_matrix_of_not_isRegularAt hdet
      (hfs f List.mem_cons_self), ih fun g hg => hfs g (List.mem_cons_of_mem f hg),
      List.flatMap_cons, List.length_append, pow_add]
    rw [smul_mul_smul_comm, mul_one]

end Singular

section Odd

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- At a zero of the equations of a quadratic system on an odd number of generators some factor
is regular: otherwise the product of the matrices of the factors would be `-1`. -/
theorem exists_isRegularAt_of_odd {k : Type*} [Field k] [CharZero k]
    {fs : List (QuadraticFactor α)} (hfs : IsQuadraticSystem fs) (hodd : Odd (Fintype.card α))
    (x : α × Fin 2 × Fin 2 → k)
    (hx : ∀ i, MvPolynomial.eval x (quadraticEquations k fs i) = 0) :
    ∃ f ∈ fs, f.IsRegularAt x := by
  by_contra hcon
  push Not at hcon
  have hdet : ∀ a, (pointMatrix x a).det = 1 := by
    intro a
    have h := hx (Sum.inl a)
    rw [quadraticEquations, Sum.elim_inl, map_sub, map_one, eval_det_generatorMatrix] at h
    exact sub_eq_zero.1 h
  have hW := map_eval_quadraticMatrix_of_forall_not_isRegularAt hdet fs hcon
  rw [hfs.length_flatMap_support, hodd.neg_one_pow] at hW
  have h00 := hx (Sum.inr 0)
  have h1 : (quadraticMatrix k fs).map (MvPolynomial.eval x) 0 0 = 1 := by
    simpa [quadraticEquations, sub_eq_zero] using h00
  rw [hW] at h1
  norm_num at h1

/-- The representation scheme in `SL₂(ℂ)` of the group of a quadratic system on an odd number of
generators is reduced: the Jacobian of its equations is surjective at every zero. -/
theorem isReduced_quotient_presentedRelations_quadraticWord_of_odd
    (fs : List (QuadraticFactor α)) (hfs : IsQuadraticSystem fs) (hodd : Odd (Fintype.card α)) :
    IsReduced (MvPolynomial (α × Fin 2 × Fin 2) ℂ ⧸
      Ideal.span (presentedRelations ℂ {quadraticWord fs})) := by
  rw [span_presentedRelations_quadraticWord]
  refine MvPolynomial.isReduced_quotient_span_of_jacobian (quadraticEquations ℂ fs)
    (List.replicate (Fintype.card (α ⊕ Fin 3) + 1) 1) (isWeaklyRegular_replicate_one _ _)
    (by simp) ?_
  rintro x hx -
  exact surjective_jacobian_quadraticEquations hfs.1 x hx (exists_isRegularAt_of_odd hfs hodd x hx)

/-- The skein algebra over `ℂ` of the group of a quadratic system on an odd number of generators
is reduced. -/
theorem isReduced_groupSkeinAlgebra_quadraticWord_of_odd (fs : List (QuadraticFactor α))
    (hfs : IsQuadraticSystem fs) (hodd : Odd (Fintype.card α)) :
    IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {quadraticWord fs})) :=
  isReduced_groupSkeinAlgebra_of_isReduced_quotient ℂ _
    (isReduced_quotient_presentedRelations_quadraticWord_of_odd fs hfs hodd)

end Odd

end CharacterVariety

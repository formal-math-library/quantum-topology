/-
Shifted smoothings are nonzero objects, and the summands of single complexes.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank

/-!
# Shifted smoothings are nonzero

Over a nonzero ring no shifted smoothing is a zero object, so a formal direct sum is zero only when
it has no summand, and the complex of one smoothing has one summand.
-/

open CategoryTheory HahnSeries

namespace BarNatan

variable {R : Type} [CommRing R] {k : ℕ}

/-- The coefficient of `q ^ N` in `(q + q⁻¹) ^ N` is `1`, and higher ones vanish. -/
theorem coeff_loop_pow_top (N : ℕ) :
    ((single (1 : ℤ) (1 : R) + single (-1) 1) ^ N).coeff (N : ℤ) = 1 ∧
      ∀ e : ℤ, (N : ℤ) < e → ((single (1 : ℤ) (1 : R) + single (-1) 1) ^ N).coeff e = 0 := by
  induction N with
  | zero =>
    refine ⟨by simp, fun e he => ?_⟩
    rw [pow_zero]
    exact coeff_single_of_ne (by simp at he; omega)
  | succ N ih =>
    have key : ∀ e : ℤ, ((single (1 : ℤ) (1 : R) + single (-1) 1) ^ (N + 1)).coeff e =
        ((single (1 : ℤ) (1 : R) + single (-1) 1) ^ N).coeff (e - 1) +
          ((single (1 : ℤ) (1 : R) + single (-1) 1) ^ N).coeff (e + 1) := by
      intro e
      rw [pow_succ, mul_add, coeff_add]
      congr 1
      · conv_lhs => rw [show e = e - 1 + 1 by ring, coeff_mul_single_add, mul_one]
      · conv_lhs => rw [show e = e + 1 + -1 by ring, coeff_mul_single_add, mul_one]
    refine ⟨?_, fun e he => ?_⟩
    · rw [key, Nat.cast_succ, add_sub_cancel_right, ih.1, ih.2 _ (by omega), add_zero]
    · rw [key, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]

/-- Over a nonzero ring the identity of a shifted smoothing is not zero. -/
theorem id_shiftedDotted_ne_zero [Nontrivial R] (X : ShiftedDotted R k) : 𝟙 X ≠ 0 := by
  intro h
  let O := X.smoothing
  let N := Fintype.card O.Loop + (Fintype.card O.Loop + O.closingCircles O)
  have h1 := ShiftedDotted.closingTrace_id R O O (N + X.shift) X.shift
  rw [add_sub_cancel_right, (coeff_loop_pow_top (R := R) N).1] at h1
  have h2 : ShiftedDotted.closingTrace R O (N + X.shift) X (𝟙 X) = 0 := by rw [h, map_zero]
  exact one_ne_zero (h1.symm.trans h2)

/-- Over a nonzero ring a zero formal direct sum of shifted smoothings has no summand. -/
theorem isEmpty_of_isZero [Nontrivial R] {M : Mat_ (ShiftedDotted R k)} (h : Limits.IsZero M) :
    IsEmpty M.ι :=
  ⟨fun i => id_shiftedDotted_ne_zero (M.X i) (by
    have h1 : (𝟙 M : M ⟶ M) i i = 0 := by rw [h.eq_of_src (𝟙 M) 0]; rfl
    rwa [Mat_.id_apply_self] at h1)⟩

/-- Over a nonzero ring the complex of a smoothing has that smoothing, unshifted and in degree
`0`, as its only summand. -/
theorem diagramComplex_summands [Nontrivial R] (sh : ComplexShape ℤ) (O : Smoothing k) :
    ∃ x : Σ p, ((diagramComplex R sh O).X p).ι,
      x.1 = 0 ∧ ((diagramComplex R sh O).X x.1).X x.2 = ShiftedDotted.of R O 0 ∧ ∀ y, y = x := by
  have key : ∀ (M : Mat_ (ShiftedDotted R k)),
      M = (Mat_.embedding (ShiftedDotted R k)).obj (ShiftedDotted.of R O 0) →
        ∃ i : M.ι, M.X i = ShiftedDotted.of R O 0 ∧ ∀ j, j = i := by
    rintro M rfl
    exact ⟨PUnit.unit, rfl, fun _ => rfl⟩
  obtain ⟨i, hi, huniq⟩ := key _ (HomologicalComplex.single_obj_X_self sh 0
    ((Mat_.embedding (ShiftedDotted R k)).obj (ShiftedDotted.of R O 0)))
  refine ⟨⟨0, i⟩, rfl, hi, fun ⟨p, j⟩ => ?_⟩
  by_cases hp : p = 0
  · subst hp
    exact congrArg (Sigma.mk 0) (huniq j)
  · exact (isEmpty_of_isZero (HomologicalComplex.isZero_single_obj_X sh 0 _ p hp)).elim j

/-- A formal direct sum with a summand is not zero over a nonzero ring. -/
theorem not_isZero_of_summand [Nontrivial R] {M : Mat_ (ShiftedDotted R k)} (i : M.ι) :
    ¬ Limits.IsZero M :=
  fun h => (isEmpty_of_isZero h).elim i

end BarNatan

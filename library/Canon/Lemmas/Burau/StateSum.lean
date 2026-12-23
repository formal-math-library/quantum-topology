import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.MelvinMorton.Classical
import Canon.Lemmas.ColoredJones.StateSum
import Canon.RingTheory.PowerSeries.ExpExpansion

/-!
# The classical limit of the state sum is the Alexander polynomial

The matrix `MelvinMorton.wordMatrix` of the crossings of a braid word, taken in reversed
order, is the Burau matrix of the braid of the word, and the determinant of the classical
limit of the state sum is the Alexander determinant `Burau.alex`. Together with
`Burau.eval₂_alexander` this identifies the inverse of the top coefficients of the
Melvin–Morton expansion with the Alexander polynomial of `Canon.Burau.Alexander`.

## Main statements

* `Burau.wordMatrix_reverse_map_toCrossing`: the matrix of the reversed word is the Burau
  matrix.
* `Burau.det_one_sub_cutMatrix`: the determinant of the cut matrix is the Alexander
  determinant.
* `Burau.expExpansion_alexander`: the expansion of the Alexander polynomial at `t = e^{c h}`.
-/

open LaurentPolynomial

namespace Burau

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The matrix of the crossing of a letter of a braid word is the Burau matrix of the
generator or of its inverse. -/
theorem crossing_matrix_toCrossing (t : Rˣ) (p : Fin (m - 1) × Bool) :
    (ColoredJones.toCrossing p).matrix t =
      ((cond p.2 (gen t 1 p.1) (gen t 1 p.1)⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ) :
        Matrix (Fin m) (Fin m) R) := by
  obtain ⟨i, b⟩ := p
  cases b
  · rw [MelvinMorton.Crossing.matrix, if_neg (by simp [ColoredJones.toCrossing]), cond_false,
      gen_inv_val]
    refine Matrix.ext fun k l => ?_
    simp only [MelvinMorton.elemMatrix, ColoredJones.toCrossing, blockMat, blockInv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.cons_val_fin_one, inv_one, Units.val_one, mul_one]
    change (if k = hi i then (if l = hi i then _ else if l = lo i then _ else 0)
      else if k = lo i then (if l = hi i then 1 else 0) else if k = l then 1 else 0) = _
    by_cases hk1 : k = lo i <;> by_cases hk2 : k = hi i <;> by_cases hl1 : l = lo i <;>
      by_cases hl2 : l = hi i <;> simp_all [hi_ne_lo, lo_ne_hi]
  · rw [MelvinMorton.Crossing.matrix, if_pos (by simp [ColoredJones.toCrossing]), cond_true,
      gen_val]
    refine Matrix.ext fun k l => ?_
    simp only [MelvinMorton.elemMatrix, ColoredJones.toCrossing, blockMat, block,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.cons_val_fin_one, Units.val_one, mul_one]
    change (if k = lo i then (if l = lo i then _ else if l = hi i then _ else 0)
      else if k = hi i then (if l = lo i then 1 else 0) else if k = l then 1 else 0) = _
    by_cases hk1 : k = lo i <;> by_cases hk2 : k = hi i <;> by_cases hl1 : l = lo i <;>
      by_cases hl2 : l = hi i <;> simp_all [hi_ne_lo, lo_ne_hi]

/-- The matrix of a concatenation of words of crossings: the first word acts first. -/
theorem wordMatrix_append {ι : Type*} [DecidableEq ι] [Fintype ι] (t : Rˣ)
    (u w : List (MelvinMorton.Crossing ι)) :
    MelvinMorton.wordMatrix t (u ++ w) =
      MelvinMorton.wordMatrix t w * MelvinMorton.wordMatrix t u := by
  induction u with
  | nil => simp [MelvinMorton.wordMatrix]
  | cons c u ih => simp [MelvinMorton.wordMatrix, ih, Matrix.mul_assoc]

/-- The matrix at `Q = 1` of the crossings of a braid word, taken in reversed order, is the
Burau matrix with parameters `t` and `1` of the braid of the word. -/
theorem wordMatrix_reverse_map_toCrossing (t : Rˣ) (w : List (Fin (m - 1) × Bool)) :
    MelvinMorton.wordMatrix t (w.reverse.map ColoredJones.toCrossing) =
      (rep t 1 m (Braid.BraidGroup.mk m (FreeGroup.mk w)) : Matrix (Fin m) (Fin m) R) := by
  rw [rep_mk]
  induction w with
  | nil => simp [MelvinMorton.wordMatrix]
  | cons p w ih =>
    have h1 : MelvinMorton.wordMatrix t [ColoredJones.toCrossing p] =
        (ColoredJones.toCrossing p).matrix t := by
      simp [MelvinMorton.wordMatrix]
    rw [List.reverse_cons, List.map_append, wordMatrix_append, ih, List.map_singleton, h1,
      crossing_matrix_toCrossing, List.map_cons, List.prod_cons, Units.val_mul]

/-- The determinant of the classical limit of the state sum of a braid word, cut at the first
strand, is the Alexander determinant of the braid of the word. -/
theorem det_one_sub_cutMatrix (t : Rˣ) (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    (1 - MelvinMorton.cutMatrix t (w.reverse.map ColoredJones.toCrossing)
      (⟨0, hm⟩ : Fin m)).det = alex t 1 (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [MelvinMorton.cutMatrix, wordMatrix_reverse_map_toCrossing, alex]
  exact det_one_sub_diagonal_mul _

/-- The exponent sum of the braid of a word is the exponent sum of the word. -/
theorem toAdd_exponentSum_mk_eq_wordExponent (w : List (Fin (m - 1) × Bool)) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
      (Braid.BraidGroup.mk m (FreeGroup.mk w))) = ColoredJones.wordExponent w := by
  induction w with
  | nil =>
    have h : (FreeGroup.mk [] : FreeGroup (Fin (m - 1))) = 1 := rfl
    simp [h, ColoredJones.wordExponent]
  | cons x w ih =>
    have h : (FreeGroup.mk (x :: w) : FreeGroup (Fin (m - 1))) =
        FreeGroup.mk [x] * FreeGroup.mk w := rfl
    rw [h, map_mul, Braid.BraidGroup.toAdd_exponentSum_mul, ih]
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (m - 1))) =
          (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, Braid.BraidGroup.mk_of, Braid.BraidGroup.toAdd_exponentSum_σ_inv]
      simp [ColoredJones.wordExponent]
    · have h1 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (m - 1))) = FreeGroup.of i := rfl
      rw [h1, Braid.BraidGroup.mk_of, Braid.BraidGroup.toAdd_exponentSum_σ]
      simp [ColoredJones.wordExponent]

/-- The expansion at `t = e^{c h}` of the Alexander polynomial of the braid of a word: a power
of `e^{c h}` times the determinant of the classical limit of the state sum of the reversed
word. -/
theorem expExpansion_alexander (c : ℚ) (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    LaurentPolynomial.expExpansion c (alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) =
      ((PowerSeries.expUnitB c ^ (((m : ℤ) - 1 - ColoredJones.wordExponent w) / 2) :
        (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        (1 - MelvinMorton.cutMatrix (PowerSeries.expUnitB c)
          (w.reverse.map ColoredJones.toCrossing) (⟨0, hm⟩ : Fin m)).det := by
  rw [LaurentPolynomial.expExpansion, eval₂_alexander, det_one_sub_cutMatrix,
    toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm]

end Burau

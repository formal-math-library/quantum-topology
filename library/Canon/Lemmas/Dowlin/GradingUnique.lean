/-
Gradings of grid states that change alike across rectangles differ by a constant.
-/
import Canon.Lemmas.Dowlin.DesignedCrossingless
import Canon.Lemmas.Dowlin.TildeEndgame
import Canon.Lemmas.Dowlin.VertexDegree
import Canon.Lemmas.Grid.GradingCut

/-!
# The grading of a weighted grid is determined up to a constant

Any two integer functions on grid states with the same change across every empty rectangle differ
by a constant.  So a grading that drops by one, less the degree of the marks inside, across the
rectangles of the diagram of a knot is `M - A` up to a constant, and `Grid.markGrading` is twice
that.  A translation of the grading of the generators translates the homology of the pieces.

## Main results

* `Grid.exists_eq_add_of_tgt_sub_src`: uniqueness up to a constant.
* `Grid.Diagram.exists_markGrading_markDegree_eq`: half of `markGrading` is `M - A` up to a
  constant.
* `MonomialGenerators.nonempty_pieceHomology_of_degree_eq`: translated gradings.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- Integer functions on the states with the same change across every empty rectangle differ by a
constant. -/
theorem exists_eq_add_of_tgt_sub_src (f g : Equiv.Perm (Fin n) → ℤ)
    (h : ∀ r : EmptyRectB n, g r.tgt - g r.src = f r.tgt - f r.src) :
    ∃ C : ℤ, ∀ x, g x = f x + C :=
  ⟨g 1 - f 1, fun x => by
    have := eq_of_forall_emptyRect (fun y => g y - f y) (fun r => by linarith [h r]) x 1
    linarith⟩

namespace Diagram

variable (G : Diagram n)

/-- The degree of the marks inside a 2-chain. -/
theorem cellDegree_markDegree (C : Fin n × Fin n → ℤ) :
    cellDegree (fun p => (G.markDegree p : ℤ)) C = ∑ i, C (i, G.O i) + ∑ i, C (i, G.X i) := by
  simp only [cellDegree, markDegree, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, Fintype.sum_prod_type, sum_ite_eq,
    mem_univ, if_true]

/-- Every row holds two marks. -/
theorem sum_markDegree_row (j : Fin n) : ∑ i, G.markDegree (i, j) = 2 := by
  simp only [markDegree, sum_add_distrib, ← Equiv.eq_symm_apply, sum_ite_eq', mem_univ, if_true]

/-- Every column holds two marks. -/
theorem sum_markDegree_col (i : Fin n) : ∑ j, G.markDegree (i, j) = 2 := by
  simp [markDegree, sum_add_distrib]

variable {G} (hG : ∀ i j, G.comp i = G.comp j)
include hG

/-- For the diagram of a knot the grading of the degrees of its marks is twice `M - A` up to a
constant. -/
theorem exists_markGrading_markDegree_eq :
    ∃ C : ℤ, ∀ x, markGrading G.markDegree x = 2 * (G.maslov x - G.totalAlexander x) + C :=
  exists_eq_add_of_tgt_sub_src (fun x => 2 * (G.maslov x - G.totalAlexander x)) _ fun r => by
    linear_combination markGrading_tgt G.markDegree G.sum_markDegree_row G.sum_markDegree_col r +
      2 * G.cellDegree_markDegree r.rect.chain - 2 * maslov_sub_totalAlexander_tgt hG r

end Diagram

end Grid

namespace MonomialGenerators

variable {k σ ι Γ : Type*} [CommRing k] [DecidableEq ι] [AddCommGroup Γ]
  {deg deg' : σ × (ι → ℕ) → Γ}

omit [DecidableEq ι] in
/-- Translated gradings have translated pieces. -/
theorem piece_of_degree_eq (C : Γ) (h : ∀ p, deg' p = deg p + C) (Z : Finset ι) (a : Γ) :
    piece k deg' Z (a + C) = piece k deg Z a :=
  Submodule.ext fun c => by simp only [mem_piece, h, add_left_inj]

omit [DecidableEq ι] in
/-- Translated gradings have translated homology. -/
theorem nonempty_pieceHomology_of_degree_eq
    (d : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)) (δ C : Γ)
    (h : ∀ p, deg' p = deg p + C) (Z : Finset ι) (a : Γ) :
    Nonempty (pieceHomology d deg' δ Z (a + C) ≃ₗ[k] pieceHomology d deg δ Z a) := by
  dsimp only [pieceHomology]
  rw [show a + C - δ = a - δ + C by abel, piece_of_degree_eq C h, piece_of_degree_eq C h]
  exact ⟨LinearEquiv.refl _ _⟩

omit [DecidableEq ι] in
/-- A constant added to the grading of the states translates the homology. -/
theorem nonempty_pieceHomology_add_const [Fintype ι]
    (d : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)) (g : σ → ℤ) (δ C : ℤ)
    (Z : Finset ι) (a : ℤ) :
    Nonempty (pieceHomology d (fun p => g p.1 + C - ∑ i, (p.2 i : ℤ)) δ Z (a + C) ≃ₗ[k]
      pieceHomology d (fun p => g p.1 - ∑ i, (p.2 i : ℤ)) δ Z a) :=
  nonempty_pieceHomology_of_degree_eq d δ C (fun p => by ring) Z a

end MonomialGenerators

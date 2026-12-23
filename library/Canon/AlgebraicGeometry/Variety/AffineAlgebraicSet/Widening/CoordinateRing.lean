import Canon.AlgebraicGeometry.Variety.AffineAlgebraicSet
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic

namespace CoordinateRingWidening

open MvPolynomial

/-- Over an infinite field, a polynomial vanishing on the complement `{y | y i ≠ 0}` of a
coordinate hyperplane is zero: `xᵢ p` vanishes everywhere, so it is the zero polynomial.

See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-coordinate-ring. -/
theorem eq_zero_of_forall_ne_zero_eval_eq_zero {k σ : Type*} [Field k] [Infinite k] (i : σ)
    {p : MvPolynomial σ k} (hp : ∀ y : σ → k, y i ≠ 0 → eval y p = 0) : p = 0 := by
  have hXp : X i * p = 0 := MvPolynomial.funext fun y => by
    by_cases hy : y i = 0
    · simp [hy]
    · simp [hp y hy]
  rcases mul_eq_zero.1 hXp with h | h
  · exact absurd h (X_ne_zero i)
  · exact h

/-- Closedness dropped, fact (1): the coordinate ring of the punctured line
`X = {y | y₀ ≠ 0} ⊆ ℂ¹` is the polynomial ring `ℂ[x₀]`: the quotient map
`ℂ[x₀] → CoordinateRing ℂ X` is injective (a quotient by a fixed ideal cutting out some other
set, e.g. `{0}`, would not be).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-coordinate-ring. -/
theorem coordinateRing_punctured_line_mk_injective :
    Function.Injective
      (Ideal.Quotient.mk (vanishingIdeal ℂ {y : Fin 1 → ℂ | y 0 ≠ 0}) :
        MvPolynomial (Fin 1) ℂ → CoordinateRing ℂ {y : Fin 1 → ℂ | y 0 ≠ 0}) := by
  have : Infinite ℂ := Infinite.of_injective ((↑) : ℕ → ℂ) Nat.cast_injective
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  rw [Ideal.Quotient.eq_zero_iff_mem] at hp
  exact eq_zero_of_forall_ne_zero_eval_eq_zero 0 fun y hy => by simpa using hp y hy

/-- Closedness dropped, fact (2): the punctured line `{y | y₀ ≠ 0} ⊆ ℂ¹` is not a closed
algebraic set: a polynomial of an ideal cutting it out vanishes on it, hence is zero, so it
vanishes at `0` too.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-coordinate-ring. -/
theorem not_isAffineAlgebraicSet_punctured_line :
    ¬ IsAffineAlgebraicSet ℂ {y : Fin 1 → ℂ | y 0 ≠ 0} := by
  have : Infinite ℂ := Infinite.of_injective ((↑) : ℕ → ℂ) Nat.cast_injective
  rintro ⟨I, hI⟩
  have h0 : (0 : Fin 1 → ℂ) ∉ zeroLocus ℂ I := by rw [hI]; simp
  simp only [mem_zeroLocus_iff, not_forall] at h0
  obtain ⟨p, hp, hp0⟩ := h0
  refine hp0 ?_
  rw [eq_zero_of_forall_ne_zero_eval_eq_zero (p := p) 0 fun y hy => ?_]
  · simp
  · have hy' : y ∈ zeroLocus ℂ I := by rw [hI]; exact hy
    simpa using hy' p hp

/-- The printed case given back: `I(X)` for the punctured line is the vanishing ideal of its
Zariski closure, the whole line `ℂ¹`, a closed algebraic set; so `CoordinateRing ℂ X` is the
coordinate ring of `ℂ¹` in the print's sense.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-coordinate-ring. -/
theorem vanishingIdeal_punctured_line_eq_univ :
    vanishingIdeal ℂ {y : Fin 1 → ℂ | y 0 ≠ 0} =
        vanishingIdeal ℂ (Set.univ : Set (Fin 1 → ℂ)) ∧
      IsAffineAlgebraicSet ℂ (Set.univ : Set (Fin 1 → ℂ)) := by
  have : Infinite ℂ := Infinite.of_injective ((↑) : ℕ → ℂ) Nat.cast_injective
  refine ⟨le_antisymm (fun p hp => ?_) (vanishingIdeal_anti_mono (Set.subset_univ _)),
    ⊥, by simp⟩
  rw [eq_zero_of_forall_ne_zero_eval_eq_zero (p := p) 0 fun y hy => by simpa using hp y hy]
  exact Ideal.zero_mem _

end CoordinateRingWidening

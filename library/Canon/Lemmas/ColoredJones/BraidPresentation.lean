/-
Every link is presented by a braid word, and the normalised coloured Jones polynomial of the
word depends only on the link.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Braid words that present a link, and their coloured Jones polynomials

By Alexander's theorem every link in `ℝ³` is a closure of the braid of a word, and by Markov's
theorem two braid words with equivalent closures are related by Markov moves, under which the
normalised coloured Jones polynomial of a word is invariant.

## Main results

* `ColoredJones.exists_isClosure_mk`: every link is a closure of the braid of a word.
* `ColoredJones.one_le_of_isClosure`: a braid that presents a link with at least one component
  has at least one strand.
* `ColoredJones.normalized_eq_normalized_of_isClosure`: braid words with equivalent closures
  have the same normalised coloured Jones polynomials.
* `ColoredJones.isClosure_mk_nil_unknot`, `ColoredJones.isClosure_mk_cube_rightTrefoil`,
  `ColoredJones.isClosure_mk_inv_cube_leftTrefoil`: words that present the unknot and the two
  trefoils.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

variable {k : ℕ}

/-- Alexander's theorem with a word: every link in `ℝ³` is a closure of the braid of some braid
word. -/
theorem exists_isClosure_mk
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  obtain ⟨w, L₀, rfl, hL₀, hiso⟩ := hβ
  exact ⟨n, w, w, L₀, rfl, hL₀, hiso.trans h01.symm⟩

/-- A braid that has a link with at least one component as a closure has at least one strand. -/
theorem one_le_of_isClosure {m : ℕ} {β : Braid.BraidGroup m}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    (h : Braid.IsClosure β L) : 1 ≤ m := by
  obtain ⟨w, L₀, -, ⟨f, -⟩, -⟩ := h
  exact (f 0).pos

/-- Two braid words whose braids have equivalent links with at least one component as closures
have the same normalised coloured Jones polynomials: by Markov's theorem the braids are Markov
equivalent. -/
theorem normalized_eq_normalized_of_isClosure
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    {m m' : ℕ} {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L)
    (h' : Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) L')
    (hLL' : L.Equivalent L') (N : ℕ) : normalized N m w = normalized N m' w' :=
  normalized_eq_of_markovEquiv N w w'
    (Braid.markovEquiv_of_equivalent_closures (one_le_of_isClosure h) (one_le_of_isClosure h')
      h h' hLL')

/-- The round unknot is a closure of the braid of the empty word on one strand. -/
theorem isClosure_mk_nil_unknot :
    Braid.IsClosure (Braid.BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))
      Knot.unknot :=
  ⟨[], Knot.unknot, rfl, Braid.ClosedBraid.isClosedBraid_nil_unknot, Knot.Link.IsotopicB.refl _⟩

/-- The right-handed trefoil is a closure of the braid of the word `σ₀³` on two strands. -/
theorem isClosure_mk_cube_rightTrefoil :
    Braid.IsClosure
      (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]))
      Knot.rightTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [h1, map_pow, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_rightTrefoil

/-- The left-handed trefoil is a closure of the braid of the word `σ₀⁻³` on two strands. -/
theorem isClosure_mk_inv_cube_leftTrefoil :
    Braid.IsClosure
      (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)]))
      Knot.leftTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
      FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
  rw [h1, map_pow, map_inv, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_leftTrefoil

end ColoredJones

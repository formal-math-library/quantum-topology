import Canon.ChordDiagram.HorizontalChordAlgebra
import Canon.ChordDiagram.Horizontal.Sanity

/-!
# Tests for the algebra of horizontal chord diagrams on `n` strands

* The diagram without chords is the unit, stacking is the product, and the diagrams span the
  algebra.
* Deformations: two chords on neighbouring levels without a common strand pass each other.
* The horizontal four-term relation between diagrams with two chords.
* Few strands: the scalars for at most one strand, the polynomial algebra in the chord for two
  strands; on three strands the order of the levels matters, so the algebra is not commutative.
* The diagrams with one chord are distinct and not zero.
* The universal property of the presentation, and the algebra is `ChordDiagram.HorizontalAlgebra`
  with the diagrams going to the words in the generators.
-/

namespace ChordDiagram.HorizontalChordAlgebraSanity

open Polynomial HorizontalChordAlgebra

section Diagrams

variable (k : Type*) [CommRing k] {n : ℕ}

/-- Value. The diagram without chords is the unit `1_n`. -/
theorem diagram_nil : diagram k ([] : List (Chord n)) = 1 :=
  HorizontalAlgebra.Sanity.ofWord_nil_eq_one k

/-- Property. The diagram `v` stacked on top of the diagram `w` is the product of `v` and `w`,
in this order. -/
theorem diagram_append (v w : List (Chord n)) :
    diagram k (v ++ w) = diagram k v * diagram k w :=
  HorizontalAlgebra.Sanity.ofWord_append_eq_mul k v w

/-- Property. The classes of the diagrams span the algebra. -/
theorem span_range_diagram : Submodule.span k (Set.range (diagram k (n := n))) = ⊤ :=
  HorizontalAlgebra.Sanity.span_range_ofWord k

/-- Property. A deformation through horizontal diagrams: two chords on neighbouring levels that
have no strand in common can be moved past each other without changing the class. -/
theorem diagram_swap_of_disjoint (v w : List (Chord n)) (i j l m : Fin n) (hij : i ≠ j)
    (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    diagram k (v ++ Chord.mk i j hij :: Chord.mk l m hlm :: w) =
      diagram k (v ++ Chord.mk l m hlm :: Chord.mk i j hij :: w) :=
  HorizontalAlgebra.Sanity.ofWord_swap_of_disjoint k v w i j l m hij hlm hil him hjl hjm

/-- Property. The horizontal four-term relation: for distinct strands `i`, `j`, `l`, the chord
`ij` above the chord `il` plus the chord `ij` above the chord `jl` equals the sum of the same two
diagrams with their levels exchanged. -/
theorem diagram_fourTerm (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    diagram k [Chord.mk i j hij, Chord.mk i l hil] +
        diagram k [Chord.mk i j hij, Chord.mk j l hjl] =
      diagram k [Chord.mk i l hil, Chord.mk i j hij] +
        diagram k [Chord.mk j l hjl, Chord.mk i j hij] :=
  HorizontalAlgebra.Sanity.ofWord_fourTerm k i j l hij hil hjl

/-- Value. The diagrams with one chord are not zero, and two of them have the same class only if
their chords join the same two strands. -/
theorem diagram_singleton_ne_zero_and_eq_iff [Nontrivial k] (i j l m : Fin n) (h : i ≠ j)
    (h' : l ≠ m) :
    diagram k [Chord.mk i j h] ≠ 0 ∧
      (diagram k [Chord.mk i j h] = diagram k [Chord.mk l m h'] ↔
        (i = l ∧ j = m) ∨ (i = m ∧ j = l)) := by
  have h1 := HorizontalAlgebra.Sanity.chord_eq_chord_iff_of_nontrivial k i j l m h h'
  rw [← HorizontalAlgebra.Sanity.ofWord_singleton_eq_chord,
    ← HorizontalAlgebra.Sanity.ofWord_singleton_eq_chord] at h1
  exact h1

/-- Property. The universal property of the algebra: a symmetric family `f i j` in a `k`-algebra
that satisfies the horizontal four-term relation and the commutation of the pairs without a
common strand is the family of the images of the diagrams with one chord under exactly one
algebra map. -/
theorem existsUnique_algHom {B : Type*} [Semiring B] [Algebra k B] (f : Fin n → Fin n → B)
    (hsymm : ∀ i j, f i j = f j i)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → Commute (f i j) (f i l + f j l))
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      Commute (f i j) (f l m)) :
    ∃! φ : HorizontalChordAlgebra k n →ₐ[k] B,
      ∀ (i j : Fin n) (h : i ≠ j), φ (diagram k [Chord.mk i j h]) = f i j := by
  have h1 := HorizontalAlgebra.Sanity.existsUnique_algHom k f hsymm h4T hcomm
  simp only [← HorizontalAlgebra.Sanity.ofWord_singleton_eq_chord] at h1
  exact h1

/-- Property. The algebra is the algebra `A_h(n)` given by generators and relations, the class
of a diagram being the product of the generators of its chords, from the top to the bottom. -/
theorem exists_algEquiv_horizontalAlgebra :
    ∃ e : HorizontalChordAlgebra k n ≃ₐ[k] HorizontalAlgebra k n,
      ∀ w : List (Chord n), e (diagram k w) = HorizontalAlgebra.ofWord k w :=
  ⟨AlgEquiv.refl, fun _ => rfl⟩

end Diagrams

section FewStrands

variable (k : Type*) [CommRing k]

/-- Value. On at most one strand there are no chords, and the algebra is the ring of scalars. -/
theorem bijective_algebraMap_of_le_one (n : ℕ) (hn : n ≤ 1) :
    Function.Bijective (algebraMap k (HorizontalChordAlgebra k n)) :=
  HorizontalAlgebra.Sanity.bijective_algebraMap_of_le_one k n hn

/-- Example. On two strands the algebra is the polynomial algebra in the diagram with one
chord. -/
theorem exists_algEquiv_polynomial :
    ∃ e : HorizontalChordAlgebra k 2 ≃ₐ[k] k[X],
      e (diagram k [Chord.mk 0 1 (by decide)]) = X := by
  have h1 := HorizontalAlgebra.Sanity.exists_algEquiv_polynomial k
  rw [← HorizontalAlgebra.Sanity.ofWord_singleton_eq_chord] at h1
  exact h1

/-- Non-example. The order of the levels matters: on three strands the diagram with the chord
`01` above the chord `12` is not the diagram with the chord `12` above the chord `01`, so the
algebra is not commutative. -/
theorem diagram_pair_ne [Nontrivial k] :
    diagram k [Chord.mk (0 : Fin 3) 1 (by decide), Chord.mk 1 2 (by decide)] ≠
      diagram k [Chord.mk (1 : Fin 3) 2 (by decide), Chord.mk 0 1 (by decide)] :=
  HorizontalAlgebra.Sanity.ofWord_pair_ne k

end FewStrands

end ChordDiagram.HorizontalChordAlgebraSanity

/-
The generalized four-term relations among the chord diagrams on a circle.
-/
import Canon.ChordDiagram.Space

/-!
# The generalized four-term relations

In a four-term relation one foot of a chord `b` is moved across the two feet of another chord.
In a generalized four-term relation the foot is moved across two arcs of the circle instead,
which together hold both feet of every chord that has a foot on them: the sum of the two diagrams
with the foot just before an arc is the sum of the two diagrams with the foot just after an arc.
For one arc that holds both feet of each of its chords, the foot may be moved from one end of the
arc to the other.

Chord diagrams on one circle are `ChordDiagram.OnCircles 1`, given by Gauss codes, and the
relations are recorded, like the four-term relations in `ChordDiagram.fourTerm`, by the submodule
that they span in the free module on the diagrams.

## Main definitions

* `ChordDiagram.generalizedFourTerm R`: the submodule spanned by the generalized four-term
  combinations.
* `ChordDiagram.stretch l i j`: the letters of a word at the places from `i` to `j - 1`.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

/-- The stretch of the word `l` from place `i` to place `j`: the letters at the places
`i, i + 1, …, j - 1`, in their order. -/
def stretch (l : List ℕ) (i j : ℕ) : List ℕ :=
  (l.take j).drop i

/-- The generalized four-term relations among the chord diagrams on one oriented circle, over a
commutative ring `R`: the submodule of the free module on the diagrams spanned by the combinations
`D₁⁻ - D₁⁺ + D₂⁻ - D₂⁺` of the following kind. All the chords are fixed but for one foot `p` of a
chord `b`; the circle without `p` is read from some point as a word `w`, which names `b` once, at
its other foot, and every other chord twice. Two stretches of the word, from place `i₁` to place
`j₁` and from place `i₂` to place `j₂` with `i₁ ≤ j₁ ≤ i₂ ≤ j₂`, are two disjoint arcs `A₁` and
`A₂` of the circle, and every chord with a foot on one of the two arcs has both its feet on them.
The foot `p` stands just before `A₁` in `D₁⁻`, just after `A₁` in `D₁⁺`, just before `A₂` in `D₂⁻`
and just after `A₂` in `D₂⁺`, in the direction of the circle. Setting the combination to zero is
the identity `D₁⁻ + D₂⁻ = D₁⁺ + D₂⁺`. When `A₂` has no foot it reads `D₁⁻ = D₁⁺`: the foot `p`
moves across one arc that holds both feet of each of its chords.

Convention: an arc is a stretch of the Gauss word read from a point of the circle outside both arcs, and such a point exists in every configuration; either arc may hold no foot; the places before the arcs have sign plus and those after them sign minus; any commutative ring.
See more: cdm-vassiliev-book p.125 -/
def generalizedFourTerm (R : Type*) [CommRing R] : Submodule R (OnCircles 1 →₀ R) :=
  Submodule.span R
    {x | ∃ (w : Fin 1 → List ℕ) (b i₁ j₁ i₂ j₂ : ℕ)
      (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 j₁ b))
      (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 j₂ b)),
      i₁ ≤ j₁ ∧ j₁ ≤ i₂ ∧ i₂ ≤ j₂ ∧ j₂ ≤ (w 0).length ∧
        (∀ a ∈ stretch (w 0) i₁ j₁ ++ stretch (w 0) i₂ j₂,
          (stretch (w 0) i₁ j₁ ++ stretch (w 0) i₂ j₂).count a = 2) ∧
        x = single (OnCircles.mk _ h₁) 1 - single (OnCircles.mk _ h₂) 1
          + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1}

end ChordDiagram

end

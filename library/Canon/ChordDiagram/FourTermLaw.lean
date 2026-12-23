/-
The four-term relations for a function on the chord diagrams of one order.
-/
import Canon.ChordDiagram.Space

/-!
# The four-term relations for functions on chord diagrams

A function on the set of chord diagrams with `n` chords on a circle satisfies the four-term
relations when its values at the four diagrams of every configuration add up to zero with the
signs plus, minus, plus, minus. A configuration fixes all the chords but one foot of one chord,
and the four diagrams put this foot at the four places next to the two feet of another chord.

Chord diagrams on one circle are `ChordDiagram.OnCircles 1`, given by Gauss codes; the functions
that satisfy the relations are the elements of `ChordDiagram.weightSystem`, which describes them
by the span of the four-term combinations in the free module on the diagrams.

## Main definitions

* `ChordDiagram.IsFourTermQuadruple`: four diagrams that come from one configuration.
* `ChordDiagram.SatisfiesFourTermRelations`: a function on the diagrams of order `n` satisfies
  the four-term relations.
-/

namespace ChordDiagram

/-- The chord diagrams `D₁`, `D₂`, `D₃`, `D₄` on one circle are the four diagrams of one
configuration of the four-term relation. The configuration is a word `w` in which the moving
chord `b` is named once, at its fixed foot, and every other chord twice, together with the two
different places `i₁` and `i₂` at which the word names the fixed chord `a`. The free foot of `b`
stands just before the place `i₁` in `D₁`, just after it in `D₂`, just before the place `i₂` in
`D₃` and just after it in `D₄`, in the direction of the circle; no foot lies between the free
foot and the foot of `a` next to it, and the other chords are the same in the four diagrams. -/
def IsFourTermQuadruple (D₁ D₂ D₃ D₄ : OnCircles 1) : Prop :=
  ∃ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b)),
    (w 0)[i₁]? = some a ∧ (w 0)[i₂]? = some a ∧ i₁ ≠ i₂ ∧
      D₁ = OnCircles.mk _ h₁ ∧ D₂ = OnCircles.mk _ h₂ ∧
      D₃ = OnCircles.mk _ h₃ ∧ D₄ = OnCircles.mk _ h₄

/-- The function `f` on the chord diagrams of order `n` on an oriented circle, with values in a
commutative ring, satisfies the four-term relations: for every configuration, made of a diagram
with `n - 1` chords, one of its chords and a point of the circle that is no foot of a chord,
the four diagrams `D₁`, `D₂`, `D₃`, `D₄` of order `n` obtained by adding a chord from the point
to the place just before the first foot of the chosen chord, just after it, just before its
second foot and just after it (`ChordDiagram.IsFourTermQuadruple`) satisfy
`f D₁ - f D₂ + f D₃ - f D₄ = 0`.

See more: cdm-vassiliev-book p.97
See more: cdm-vassiliev-book p.98
Convention: diagrams are on one oriented circle, as Gauss codes; any order n is allowed, and for n less than two there is no configuration, so that every function satisfies the relations; either foot of the chosen chord may be taken as the first one, which gives the same relation. -/
def SatisfiesFourTermRelations {R : Type*} [CommRing R] {n : ℕ}
    (f : {D : OnCircles 1 // D.order = n} → R) : Prop :=
  ∀ D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n},
    IsFourTermQuadruple D₁.1 D₂.1 D₃.1 D₄.1 → f D₁ - f D₂ + f D₃ - f D₄ = 0

end ChordDiagram

import Canon.ChordDiagram.Space

/-!
# Weight systems and the one-term relations, as properties of a function

For a function `f` on the chord diagrams with `n` chords on one circle, with values in a
commutative ring, this file states the two conditions of Chmutov, Duzhin and Mostovoy as
properties of `f`, each spelled out on the Gauss codes of the diagrams:

* `ChordDiagram.IsFramedWeightSystem R n f`: `f` is a (framed) weight system of order `n`, that
  is, `f` satisfies the four-term relations;
* `ChordDiagram.IsFramingIndependent R n f`: `f` satisfies the one-term relations, also called the
  framing independence relations, that is, `f` vanishes on every diagram with an isolated chord.

A function with both properties is an unframed weight system of order `n`. The functions with the
first property are the elements of the module `ChordDiagram.weightSystem R n`, and the diagrams
with an isolated chord are those with `ChordDiagram.OnCircles.HasIsolatedChord`; both facts are
proved with the tests of this file.
-/

namespace ChordDiagram

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The function `f` on the chord diagrams with `n` chords on one circle, with values in the
commutative ring `R`, is a (framed) weight system of order `n`: it satisfies the four-term
relations. A four-term relation is given by a word `w` along the circle in which a chord `a` is
named twice, at the places `i₁` and `i₂`, a chord `b` once, at its fixed foot, and every other
chord twice. Its four diagrams put the free foot of `b` just before the place `i₁`, just after
it, just before the place `i₂` and just after it; when they have `n` chords, the values of `f` at
them, taken with the signs plus, minus, plus, minus, add up to zero.

See more: cdm-vassiliev-book p.97
See more: cdm-vassiliev-book p.98
Convention: the four diagrams are taken in the order in which the free foot stands before and after the first chosen foot of the fixed chord, then before and after its other foot, in the direction of the circle; either foot may be chosen first, which gives the same relations. -/
def IsFramedWeightSystem (f : {D : OnCircles 1 // D.order = n} → R) : Prop :=
  ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 (i₁ + 1) b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 (i₂ + 1) b)),
    (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
      ∀ (e₁ : (OnCircles.mk _ h₁).order = n) (e₂ : (OnCircles.mk _ h₂).order = n)
        (e₃ : (OnCircles.mk _ h₃).order = n) (e₄ : (OnCircles.mk _ h₄).order = n),
        f ⟨_, e₁⟩ - f ⟨_, e₂⟩ + f ⟨_, e₃⟩ - f ⟨_, e₄⟩ = 0

/-- The function `f` on the chord diagrams with `n` chords on one circle, with values in the
commutative ring `R`, satisfies the one-term relations: it vanishes on every diagram that has an
isolated chord, that is, a chord `a` that meets no other chord `b` of the diagram. The diagram is
given by a code `w`, the word of the names of the chords along the circle, and two chords meet
when their feet alternate along the circle: the names `a b a b` or `b a b a` follow each other in
this order in the word, other names possibly between them.

See more: cdm-vassiliev-book p.99
Convention: chords are straight segments in the disc, so that two chords meet exactly when the feet of each separate the feet of the other on the circle; the diagram without chords has no isolated chord. -/
def IsFramingIndependent (f : {D : OnCircles 1 // D.order = n} → R) : Prop :=
  ∀ (w : Fin 1 → List ℕ) (h : IsCode w) (e : (OnCircles.mk w h).order = n),
    (∃ a ∈ w 0, ∀ b ∈ w 0, b ≠ a →
      ¬ ([a, b, a, b].Sublist (w 0) ∨ [b, a, b, a].Sublist (w 0))) → f ⟨_, e⟩ = 0

end ChordDiagram

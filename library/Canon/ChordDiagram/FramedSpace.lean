/-
The space of chord diagrams of one order modulo the four-term relations.
-/
import Canon.ChordDiagram.Space

/-!
# The space of chord diagrams of order `n`

For a fixed number `n` of chords, the free module on the set of the chord diagrams of order `n`
on a circle is divided by the submodule spanned by the four-term combinations of diagrams of
order `n`. The quotient is the space `A_n^fr` of chord diagrams of order `n`.

The space `ChordDiagram.Space R 1` of the diagrams of all orders is the direct sum of these
spaces: `A_n^fr` is its part `ChordDiagram.Space.degree R 1 n` of degree `n`.

## Main definitions

* `ChordDiagram.framedFourTerm R n`: the submodule spanned by the four-term combinations of
  diagrams of order `n`.
* `ChordDiagram.FramedSpace R n`: the space of chord diagrams of order `n`.
* `ChordDiagram.FramedSpace.of`: the class of a diagram of order `n`.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

/-- The four-term combinations of chord diagrams of order `n` on a circle, over a commutative
ring `R`: the submodule of the free module on the set of these diagrams spanned by the sums
`D₁ - D₂ + D₃ - D₄` of four diagrams of order `n` that have a chord `a` and all chords but one
foot of a chord `b` in common, while the remaining foot of `b` stands just before the first foot
of `a` in `D₁`, just after it in `D₂`, just before the second foot of `a` in `D₃` and just after
it in `D₄`, in the direction of the circle. The common part is a word `w` that names `b` once
and every other chord twice, and `i₁`, `i₂` are the two places at which it names `a`. -/
def framedFourTerm (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R ({D : OnCircles 1 // D.order = n} →₀ R) :=
  Submodule.span R
    {x | ∃ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ) (D₁ D₂ D₃ D₄ : {D : OnCircles 1 // D.order = n})
      (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
      (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b)),
      (w 0)[i₁]? = some a ∧ (w 0)[i₂]? = some a ∧ i₁ ≠ i₂ ∧
        D₁.1 = OnCircles.mk _ h₁ ∧ D₂.1 = OnCircles.mk _ h₂ ∧
        D₃.1 = OnCircles.mk _ h₃ ∧ D₄.1 = OnCircles.mk _ h₄ ∧
        x = single D₁ 1 - single D₂ 1 + single D₃ 1 - single D₄ 1}

/-- The space of chord diagrams of order `n` modulo the four-term relations, over a commutative
ring `R`: the free module on the set of all chord diagrams with `n` chords on a circle, divided
by the submodule spanned by the four-term combinations `D₁ - D₂ + D₃ - D₄` of diagrams of order
`n`.

See more: cdm-vassiliev-book p.105
See more: cdm-vassiliev-book p.105
Convention: chord diagrams on one oriented circle are recorded by Gauss codes; the coefficients are any commutative ring, the real numbers in the source; in a four-term combination the free foot of the moving chord stands just before the first foot of the fixed chord, just after it, just before the second foot, and just after it, with signs plus, minus, plus, minus. -/
def FramedSpace (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  ({D : OnCircles 1 // D.order = n} →₀ R) ⧸ framedFourTerm R n
deriving AddCommGroup, Module R

/-- The class of a chord diagram of order `n` in the space of chord diagrams of order `n`. -/
def FramedSpace.of (R : Type*) [CommRing R] (n : ℕ) (D : {D : OnCircles 1 // D.order = n}) :
    FramedSpace R n :=
  Submodule.Quotient.mk (single D 1)

end ChordDiagram

end

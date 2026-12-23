/-
Spaces of chord diagrams on circles modulo the four-term and one-term relations.
-/
import Canon.ChordDiagram.Circles
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.List.Infix

/-!
# Spaces of chord diagrams

The free module on the chord diagrams on `k` circles is divided by the four-term relations, which
gives the space of (framed) chord diagrams, and further by the diagrams with an isolated chord,
which gives the space of unframed chord diagrams.

## Main definitions

* `ChordDiagram.fourTerm R k`: the submodule spanned by the four-term combinations.
* `ChordDiagram.OnCircles.HasIsolatedChord`: a diagram has an isolated chord.
* `ChordDiagram.oneTerm R k`: the submodule spanned by the diagrams with an isolated chord.
* `ChordDiagram.Space R k`, `ChordDiagram.ReducedSpace R k`: the quotient spaces.
* `ChordDiagram.Space.degree`, `ChordDiagram.ReducedSpace.degree`: their homogeneous parts.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-- The family of words obtained from `w` by putting the letter `b` into its `c`-th word, just
after place `i`. -/
abbrev insertAfter (w : Fin k → List ℕ) (c : Fin k) (i : ℕ) (b : ℕ) : Fin k → List ℕ :=
  insertAt w c (i + 1) b

/-- The four-term relations among chord diagrams on `k` circles, over a commutative ring `R`: the
submodule of the free module on the diagrams spanned by the combinations `D₁ - D₂ + D₃ - D₄` in
which a fixed chord `a` and all chords but one foot of a moving chord `b` are the same, and the
remaining foot of `b` stands just before the first foot of `a` in `D₁`, just after it in `D₂`, just
before the second foot of `a` in `D₃`, and just after it in `D₄`; before and after refer to the
orientations of the circles.

Convention: the free foot of the moving chord stands just before the first foot of the fixed chord, just after it, just before the second foot, and just after it, in the direction of the circles, with signs plus, minus, plus, minus; all orders together, k circles, any commutative ring.
See more: cdm-vassiliev-book p.98
See more: cdm-vassiliev-book p.105
See more: chmutov-duzhin-kontsevich-integral p.2 -/
def fourTerm (R : Type*) [CommRing R] (k : ℕ) : Submodule R (OnCircles k →₀ R) :=
  Submodule.span R
    {x | ∃ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
      (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b)),
      (w c₁)[i₁]? = some a ∧ (w c₂)[i₂]? = some a ∧ (c₁, i₁) ≠ (c₂, i₂) ∧
        x = single (OnCircles.mk _ h₁) 1 - single (OnCircles.mk _ h₂) 1
          + single (OnCircles.mk _ h₃) 1 - single (OnCircles.mk _ h₄) 1}

/-- A chord diagram has an isolated chord: a chord with both feet on one circle such that one of
the two arcs between the feet is closed, that is, every chord with a foot on this arc has both
feet on it. On one circle this says that no other chord crosses the chord; on several circles it
also excludes a chord that joins this arc to another circle. In a suitable code the word of that
circle reads `a u a v`, where `a` names the chord and every chord with a foot in the stretch `u`
has both feet in `u`. The stretches `u` and `v` are looked for among the beginnings and the ends
of the word, so that the property can be decided.

Convention: a chord is isolated when both its feet lie on one circle and every chord with a foot on one of the two arcs between them has both feet on that arc; for one circle this is the definition of Chmutov, Duzhin and Mostovoy, no other chord crosses it; neighbouring feet are the case of an empty arc.
See more: cdm-vassiliev-book p.99 -/
def OnCircles.HasIsolatedChord (D : OnCircles k) : Prop :=
  ∃ w ∈ D.1, ∃ c : Fin k, ∃ a ∈ w c, ∃ u ∈ (w c).tail.inits, ∃ v ∈ (w c).tails,
    w c = a :: (u ++ a :: v) ∧ ∀ x ∈ u, u.count x = 2

instance (D : OnCircles k) : Decidable D.HasIsolatedChord := by
  unfold OnCircles.HasIsolatedChord; infer_instance

/-- The one-term relations among chord diagrams on `k` circles, also called the framing
independence relations: the submodule of the free module on the diagrams spanned by the diagrams
that have an isolated chord. The space of unframed chord diagrams `ReducedSpace` is the quotient
by these relations together with the four-term relations. -/
def oneTerm (R : Type*) [CommRing R] (k : ℕ) : Submodule R (OnCircles k →₀ R) :=
  Submodule.span R {x | ∃ D : OnCircles k, D.HasIsolatedChord ∧ x = single D 1}

/-- The space of chord diagrams on `k` circles over `R`: the free module on the chord diagrams of
all orders modulo the four-term relations.

Convention: the space of all orders together, the direct sum of the spaces of order n, for chord diagrams on k numbered oriented circles, with coefficients in any commutative ring.
See more: le-murakami-universal-vk p.3
See more: chmutov-duzhin-kontsevich-integral p.2
See more: cdm-vassiliev-book p.105 -/
def Space (R : Type*) [CommRing R] (k : ℕ) : Type _ :=
  (OnCircles k →₀ R) ⧸ fourTerm R k
deriving AddCommGroup, Module R

/-- The space of unframed chord diagrams on `k` circles over `R`: the free module on the chord
diagrams of all orders modulo the four-term relations and the one-term relations, which set to
zero every diagram with an isolated chord in the sense of `OnCircles.HasIsolatedChord`. On one
circle these are the diagrams with a chord that no other chord crosses. Modulo the four-term
relations this is the quotient by the diagrams with a chord that joins two neighbouring points
(`ChordDiagram.SpaceSanity.ker_toReduced_eq_span_adjacent`).

Convention: all orders together, on k numbered oriented circles, over any commutative ring; the diagrams set to zero have a chord with both feet on one circle and one arc between them closed under chords; modulo four-term relations they span the same subspace as those with a chord joining neighbouring points.
See more: cdm-vassiliev-book p.109
See more: cdm-vassiliev-book p.105
See more: chmutov-duzhin-kontsevich-integral p.2 -/
def ReducedSpace (R : Type*) [CommRing R] (k : ℕ) : Type _ :=
  (OnCircles k →₀ R) ⧸ (fourTerm R k ⊔ oneTerm R k)
deriving AddCommGroup, Module R

variable (R : Type*) [CommRing R]

/-- The class of a chord diagram in the space of chord diagrams. -/
def Space.of (D : OnCircles k) : Space R k :=
  Submodule.Quotient.mk (single D 1)

/-- The class of a chord diagram in the space of unframed chord diagrams. -/
def ReducedSpace.of (D : OnCircles k) : ReducedSpace R k :=
  Submodule.Quotient.mk (single D 1)

/-- The part of degree `n` of the space of chord diagrams: the span of the classes of the diagrams
of order `n`.

Convention: the part of degree n is taken inside the space of all orders, as the span of the classes of the diagrams with n chords; the four-term relations are homogeneous, so it is the space of chord diagrams of order n.
See more: le-murakami-universal-vk p.3
See more: cdm-vassiliev-book p.105 -/
def Space.degree (k n : ℕ) : Submodule R (Space R k) :=
  Submodule.span R (Space.of R '' {D | D.order = n})

/-- The part of degree `n` of the space of unframed chord diagrams: the span of the classes of the
diagrams of order `n`.

Convention: the part of degree n is taken inside the space of all orders, as the span of the classes of the diagrams with n chords; the relations are homogeneous, so it is the space of unframed chord diagrams of order n.
See more: cdm-vassiliev-book p.105
See more: chmutov-duzhin-kontsevich-integral p.2 -/
def ReducedSpace.degree (k n : ℕ) : Submodule R (ReducedSpace R k) :=
  Submodule.span R (ReducedSpace.of R '' {D | D.order = n})

end ChordDiagram

end

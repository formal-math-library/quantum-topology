/-
The left pair of a ladybug configuration and the Khovanov functor to the Burnside category made
with it.
-/
import Canon.Khovanov.Basic
import Canon.Khovanov.Ladybug
import Canon.Burnside.Bicategory
import Canon.Burnside.Cube
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The left pair of a ladybug configuration

In a ladybug configuration the ends of the two surgery arcs cut the circle in four pieces, and
opposite pieces form two pairs, which Lipshitz and Sarkar call the right pair and the left pair.
Either pair matches the two circles that the surgery along one arc produces with the two circles
that the surgery along the other arc produces: matched circles contain the same piece of the
pair.  The construction of the Khovanov homotopy type chooses one of the two pairs once and for
all.  The right pair gives the ladybug matching `KhovanovB.LadybugMatched` and the Khovanov
functor `KhovanovB.IsBurnsideFunctor`; this file records the other choice.

* `KhovanovB.LadybugMatchedLeft D s a b Z₁ Z₂`: the matching that the left pair determines.
* `KhovanovB.IsBurnsideFunctorLeft D o J F`: the functor `F` on the cube of the oriented diagram
  `(D, o)` is a Khovanov functor made with the left pair, on the generators whose quantum
  grading lies in `J`.

At a crossing with the `0`-smoothing, leaving the surgery arc at one of its ends and turning left
leads out of the crossing through the dart that the smoothing joins to its clockwise neighbour;
for the `0`-smoothing these are the two darts of the overcrossing strand.
-/

namespace KhovanovB

open CategoryTheory

/-- **The ladybug matching made with the left pair**, at a ladybug configuration of the crossings
`a` and `b` in the state `s`, as a relation between a circle `Z₁` of the state with the smoothing
at `a` changed and a circle `Z₂` of the state with the smoothing at `b` changed: the two circles
are matched when one and the same arc of the left pair lies on both.  This is the bijection that
the construction of the ladybug matching gives when the left pair is used throughout in the
place of the right pair, the second of the two choices that Lipshitz and Sarkar set side by
side; they mark what is built from it with a star.

The ends of the two surgery arcs cut the circle through `a` and `b` in four arcs; the two that
are entered by leaving a surgery arc at an end and turning right form the right pair, and the
other two, entered by turning left, form the left pair.  An arc of the left pair leaves the
crossing `a` through a dart `(a, i)` that the smoothing of `s` joins to its clockwise neighbour
`(a, i - 1)`, and in either intermediate state the circle on which the arc lies is the circle
through that dart.

See more: lipshitz-sarkar-khovanov-homotopy-type p.41
See more: lipshitz-sarkar-khovanov-homotopy-type p.43
See more: lipshitz-sarkar-khovanov-homotopy-type p.55
Convention: the ladybug matching with the left pair in the place of the right pair, the choice that the source stars; the right pair is reached along an arc to Z by a right turn (proof of Lemma 5.8), the left pair by a left turn; off ladybug configurations the relation is read as it stands. -/
def LadybugMatchedLeft (D : Diagram.PD) (s : D.State) (a b : D.Crossing)
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    Prop :=
  ∃ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ∧
    Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
    Z₂ = D.dartCircle (Function.update s b true) (a, i)

instance instDecidableLadybugMatchedLeft (D : Diagram.PD) (s : D.State) (a b : D.Crossing)
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    Decidable (LadybugMatchedLeft D s a b Z₁ Z₂) := by
  unfold LadybugMatchedLeft
  infer_instance

/-- The functor `F`, lax and strictly unitary, from the cube `2^n` of an oriented diagram
`(D, o)` with `n` crossings to the Burnside category is a Khovanov functor made with the left
pair, for the set `J` of quantum gradings.  There are to be bijections `e s` from the sets `F s`
to the sets of Khovanov generators over the vertices `s` with quantum grading in `J`, a generator
over `s` being a labelling of the circles of the state `s` by `x₊` (`false`) and `x₋` (`true`),
such that the following holds.

* On an edge: if `s` has the `0`-smoothing at the crossing `c`, the correspondence that `F`
  gives to the arrow from `s + c` to `s` has one element with source `x` and target `y` when the
  generator of `x` has a nonzero coefficient in the Khovanov differential of the generator of
  `y`, and no such element otherwise.
* On a ladybug face: if the crossings `a` and `b` form a ladybug configuration at `s`, and the
  composition isomorphisms of `F` along the two ways around the face from `s + a + b` to `s`
  send a composable pair through `s + a` and a composable pair through `s + b` to one element,
  then the generators in the middle of the two pairs have equal labels on every circle of
  `s + a` and circle of `s + b` that the left pair matches.

The quantum grading of a generator over `s` is the number of its circles labelled `x₊`, minus
the number of its circles labelled `x₋`, plus the number of `1`-smoothings of `s`, plus the
number of positive crossings, minus twice the number of negative crossings.

The conditions are those of `KhovanovB.IsBurnsideFunctor` with the matching of the left pair in
the place of the ladybug matching: the data on vertices, edges and two-dimensional faces that
the Khovanov flow category made with the left pair gives to the functor that corresponds to it.
On a diagram without ladybug configurations the two notions agree.

See more: lipshitz-sarkar-khovanov-homotopy-type p.55
See more: lawson-lipshitz-sarkar-burnside p.32
See more: lawson-lipshitz-sarkar-burnside p.59
Convention: the functor of Example 4.21 of Lawson, Lipshitz and Sarkar for the starred Khovanov flow category, made with the left pair in the ladybug matching (a global choice, Remark 8.4); J all integers gives the functor, other J its part in those quantum gradings; named by vertex sets, edge and face maps. -/
def IsBurnsideFunctorLeft (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}) : Prop :=
  ∃ e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J},
    (∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if differentialCoeff D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0
          else 1) ∧
    ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatchedLeft D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂

end KhovanovB

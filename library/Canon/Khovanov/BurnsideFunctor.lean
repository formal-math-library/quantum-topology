/-
The Khovanov functor from the cube of resolutions of a link diagram to the Burnside category.
-/
import Canon.Khovanov.Basic
import Canon.Khovanov.Ladybug
import Canon.Burnside.Bicategory
import Canon.Burnside.Cube
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Khovanov functor to the Burnside category

Lawson, Lipshitz and Sarkar refine the cube of resolutions of a link diagram with `n` crossings
to a lax 2-functor, strictly unitary, which is defined on the cube `2^n` and takes its values in
the Burnside category.  A functor of this kind is determined up to natural isomorphism by what it
does on the vertices, on the edges and on the two-dimensional faces of the cube, and the Khovanov
functor is described in this way: the Khovanov generators over the vertices, the Khovanov
differential along the edges, and the ladybug matching on the faces.

* `KhovanovB.IsBurnsideFunctor D o J F`: the functor `F` from the cube of the oriented diagram
  `(D, o)` to the Burnside category has these values on the Khovanov generators whose quantum
  grading lies in `J`: for the set of all integers it is a Khovanov functor, and for a set with one
  element `j` its part in the quantum grading `j`.
-/

namespace KhovanovB

open CategoryTheory

/-- The functor `F`, lax and strictly unitary, which is defined on the cube `2^n` of an oriented
diagram `(D, o)` with `n` crossings and has values in the Burnside category, is a Khovanov functor
for the set `J` of quantum gradings.  This means that there are bijections `e s` from the sets
`F s` to the sets of Khovanov generators over the vertices `s` with quantum grading in `J`, a
generator over `s` being a labelling of the circles of the state `s` by `1 = x₊` (`false`) and
`x = x₋` (`true`), with the following two properties.

* Edges. Let `s` have the `0`-smoothing at the crossing `c`, and let `x` lie over the vertex
  `s + c` and `y` over `s`.  The correspondence that `F` gives to the edge from `s + c` to `s`
  has exactly one element with source `x` and target `y` if the generator of `x` occurs in the
  Khovanov differential of the generator of `y`, and none otherwise.
* Faces. Let the crossings `a` and `b` form a ladybug configuration at `s`.  If a pair of
  composable elements through the vertex `s + a` and a pair through the vertex `s + b` are sent to
  the same element by the two composition isomorphisms of `F` into the correspondence of the
  diagonal of the face, then the generators in the middle of the two pairs carry equal labels on
  every two circles that the ladybug matching matches.

The quantum grading of a generator over `s` is the number of circles labelled `1`, minus the
number of circles labelled `x`, plus the number of `1`-smoothings of `s`, plus the number of
positive crossings, minus twice the number of negative crossings.  The Khovanov differential
preserves it.  For the set `J` of all integers the generators are all Khovanov generators, and
the property is that of the functor `F_Kh` of the source; for `J = {j}` it is that of the part of
this functor in the quantum grading `j`, which the source writes `F^j_Kh`.

The source obtains its functor from the Khovanov flow category and records these values of it.
A functor on the cube is determined up to natural isomorphism by its sets at the vertices, its
correspondences along the edges and its maps on the two-dimensional faces (Lemma 4.5 of the
source), and on a face that is not a ladybug configuration the edges allow one map only.  So
two functors with the property agree in all the data that the lemma names:
the property describes the functor of the source by these data.

See more: lawson-lipshitz-sarkar-burnside p.32
See more: lawson-lipshitz-sarkar-burnside p.28
See more: lawson-lipshitz-sarkar-burnside p.65
Convention: F_Kh of the source for J all integers; for other J its part on the generators with quantum grading in J (F^j_Kh of its Proposition 9.1 for one j); named by the data that fix it up to isomorphism by its Lemma 4.5: vertex sets, edge correspondences, face maps. -/
def IsBurnsideFunctor (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ)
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
        ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂

end KhovanovB

/-
Tests for the square of saddle maps between the four smoothings of two crossings.
-/
import Canon.Khovanov.TangencySquare
import Canon.Lemmas.Khovanov.SquareCubeMap
import Canon.Diagram.Reidemeister
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Witnesses.Moves

/-!
# Tests for `KhovanovB.tangencyMaps`

The example is the tangency move that pushes one of two disjoint circles over the other: the
diagram `splitPair` with the two crossings `0` and `1`.  Its four double smoothings have one, two,
two and one circles, so the sides `ψ₁`, `ψ₂` of the square split a circle and the sides `ψ₃`,
`ψ₄` merge two circles; the tests give the values of the four maps and of the composite around
the square.  For the diagram `twoCrossingUnknot`, a circle pushed over itself, `ψ₁` merges and
`ψ₄` splits, and `ψ₂` splits one of two circles and keeps the label of the other.  For two
crossings of a trefoil the four diagrams keep the third crossing: there `ψ₁` merges a circle
without crossings into another circle, or `ψ₄` splits one off, over each smoothing of the third
crossing.

The general tests prove that the square commutes, that inside the chains of `D₁` its sides are
the maps of the edges of the cube that change the two crossings, that the sides are maps of cubes
(they respect the single smoothings of the other crossings and commute with the maps of the
edges of the smoothed cubes) and commute with the differentials, that they keep the height and
lower the degree by one, so that in each degree they are morphisms of the cochain complexes
`KhovanovB.unnormalizedComplex` of the four diagrams, from degree `j` to degree `j - 1`, and, for
the two crossings which a tangency move creates, that one of the four diagrams is another one
with a circle added.  For a diagram with two crossings only, the Khovanov complex is the total
complex of the square, with the differentials `ψ₁ + ψ₂` and `ψ₄ - ψ₃`, or `ψ₃ - ψ₄` for the other
order of the two crossings.
-/

namespace KhovanovB

namespace TangencySquareSanity

open Diagram Diagram.Example

/-! ### The four diagrams -/

/-- An example of the source's kind: the diagram `splitPair` comes from two disjoint circles by
a tangency move, which pushes one circle over the other and creates its two crossings. -/
theorem addsBigon_splitPair : PD.AddsBigon (unlink 2) splitPair := by decide

/-- Values: the four double smoothings of `splitPair` have no crossings, and one, two, two and
one circles. -/
theorem resolveTwo_splitPair :
    (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false false).numCrossings = 0 ∧
      (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false false).loops = 1 ∧
      (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true false).loops = 2 ∧
      (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false true).loops = 2 ∧
      (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true).loops = 1 := by
  decide

/-- Values: the four double smoothings of `twoCrossingUnknot`, a circle pushed over itself, have
two, one, three and two circles.  The first index is the smoothing of the crossing `0`: the
diagrams `D₁(∗10)` and `D₁(∗01)` are different. -/
theorem resolveTwo_twoCrossingUnknot :
    (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false false).loops = 2 ∧
      (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true false).loops = 1 ∧
      (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false true).loops = 3 ∧
      (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true).loops =
        2 := by
  decide

/-- The two crossings can be smoothed in either order. -/
theorem resolveTwo_comm (D : PD) {a b : D.Crossing} (hab : a ≠ b) (u v : Bool) :
    D.resolveTwo a b hab u v = D.resolveTwo b a hab.symm v u :=
  D.resolveTwo_comm hab u v

/-- The source's case.  For the two crossings which a tangency move creates, one of the two
diagrams with different smoothings at the two crossings is a diagram with equal smoothings
together with one more circle: the two sides of the face between the crossings close up. -/
theorem resolveTwo_of_addsBigon {D D₁ : PD} (h : PD.AddsBigon D D₁) :
    ∃ (a b : D₁.Crossing) (hab : a ≠ b) (u : Bool),
      D₁.resolveTwo a b hab u (!u) = (D₁.resolveTwo a b hab u u).addLoop := by
  obtain ⟨p, q, hpq, h1, h2, hov, -⟩ := h
  have hq : D₁.isOver q = !D₁.isOver p := by
    cases hp : D₁.isOver p <;> cases hq : D₁.isOver q <;> simp_all
  have key := D₁.resolveTwo_eq_addLoop_of_bigon hpq h1 h2
  rw [hq, Bool.not_not] at key
  exact ⟨p.1, q.1, hpq, D₁.isOver p, key⟩

/-! ### Values -/

set_option maxRecDepth 100000 in
/-- Value of `ψ₁` for `splitPair`: a split.  The chain `3 + 5 x` of the circle of `D₁(∗00)` goes
to `3 (1 ⊗ x + x ⊗ 1) + 5 (x ⊗ x)` on the two circles of `D₁(∗10)`. -/
theorem tangencyMaps_fst_false_splitPair :
    ∀ x : EnhancedState (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true false),
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 false).val
          (fun S =>
            if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
                false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) x =
        if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
            false).loopCircle x.state ⟨0, by decide⟩) = true
        then
          (if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
              false).loopCircle x.state ⟨1, by decide⟩) = true then 5 else 3)
        else
          (if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
              false).loopCircle x.state ⟨1, by decide⟩) = true then 3 else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value of `ψ₂` for `splitPair`: a split.  The chain `3 + 5 x` of the circle of `D₁(∗00)` goes
to `3 (1 ⊗ x + x ⊗ 1) + 5 (x ⊗ x)` on the two circles of `D₁(∗01)`. -/
theorem tangencyMaps_snd_false_splitPair :
    ∀ x : EnhancedState (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false true),
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 false).val
          (fun S =>
            if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
                false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) x =
        if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
            true).loopCircle x.state ⟨0, by decide⟩) = true
        then
          (if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
              true).loopCircle x.state ⟨1, by decide⟩) = true then 5 else 3)
        else
          (if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
              true).loopCircle x.state ⟨1, by decide⟩) = true then 3 else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value of `ψ₃` for `splitPair`: a merge, with the sign `+`.  The chain `(3 + 5 x) ⊗ (2 + 7 x)`
of the two circles of `D₁(∗01)` goes to the product `6 + 31 x` on the circle of `D₁(∗11)`. -/
theorem tangencyMaps_fst_true_splitPair :
    ∀ x : EnhancedState (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true),
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 true).val
          (fun S =>
            (if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
                true).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) *
            (if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
                true).loopCircle S.state ⟨1, by decide⟩) = true then 7 else 2)) x =
        if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
            true).loopCircle x.state ⟨0, by decide⟩) = true then 31 else 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value of `ψ₄` for `splitPair`: a merge.  The chain `(3 + 5 x) ⊗ (2 + 7 x)` of the two circles
of `D₁(∗10)` goes to the product `6 + 31 x` on the circle of `D₁(∗11)`. -/
theorem tangencyMaps_snd_true_splitPair :
    ∀ x : EnhancedState (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true),
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 true).val
          (fun S =>
            (if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
                false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) *
            (if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
                false).loopCircle S.state ⟨1, by decide⟩) = true then 7 else 2)) x =
        if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
            true).loopCircle x.state ⟨0, by decide⟩) = true then 31 else 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value: no signs.  Take the two crossings of `splitPair` in the other order, `a = 1` and
`b = 0`.  The side `ψ₃` merges the two circles of `D₁(∗01)`, in which the crossing `0` has the
`1`-smoothing, and the chain `(3 + 5 x) ⊗ (2 + 7 x)` goes to `6 + 31 x` with the sign `+`,
although the edges of the cube of `splitPair` that change the crossing `1` over the `1`-smoothing
of the crossing `0` have the sign `-` in the differential. -/
theorem tangencyMaps_fst_true_splitPair_reversed :
    ∀ x : EnhancedState
        (splitPair.resolveTwo (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm true true),
      ((tangencyMaps ℤ splitPair (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm).1 true).val
          (fun S =>
            (if S.label ((splitPair.resolveTwo (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm false
                true).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) *
            (if S.label ((splitPair.resolveTwo (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm false
                true).loopCircle S.state ⟨1, by decide⟩) = true then 7 else 2)) x =
        if x.label ((splitPair.resolveTwo (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm true
            true).loopCircle x.state ⟨0, by decide⟩) = true then 31 else 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value around the square for `splitPair`: a split followed by a merge.  The chain `3 + 5 x`
of `D₁(∗00)` goes to `6 x` in `D₁(∗11)` under `ψ₄ ∘ ψ₁`: the coproduct of `1` has the product
`2 x`, and the coproduct of `x` has the product `0`. -/
theorem tangencyMaps_snd_tangencyMaps_fst_splitPair :
    ∀ x : EnhancedState (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true),
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 true).val
        (((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 false).val
          (fun S =>
            if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
                false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3)) x =
        if x.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
            true).loopCircle x.state ⟨0, by decide⟩) = true then 6 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value of `ψ₁` for `twoCrossingUnknot`: a merge.  The chain `(3 + 5 x) ⊗ (2 + 7 x)` of the two
circles of `D₁(∗00)` goes to the product `6 + 31 x` on the circle of `D₁(∗10)`. -/
theorem tangencyMaps_fst_false_twoCrossingUnknot :
    ∀ x : EnhancedState
        (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true false),
      ((tangencyMaps ℤ twoCrossingUnknot (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 false).val
          (fun S =>
            (if S.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
                false false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) *
            (if S.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
                false false).loopCircle S.state ⟨1, by decide⟩) = true then 7 else 2)) x =
        if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
            false).loopCircle x.state ⟨0, by decide⟩) = true then 31 else 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value of `ψ₂` for `twoCrossingUnknot`: a split beside another circle.  Of the two circles of
`D₁(∗00)` the second splits in two: the chain `(1 + x) ⊗ (2 + 7 x)` goes to
`(1 + x) ⊗ (2 (1 ⊗ x + x ⊗ 1) + 7 (x ⊗ x))`. -/
theorem tangencyMaps_snd_false_twoCrossingUnknot :
    ∀ x : EnhancedState
        (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false true),
      ((tangencyMaps ℤ twoCrossingUnknot (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 false).val
          (fun S =>
            if S.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
                false false).loopCircle S.state ⟨1, by decide⟩) = true then 7 else 2) x =
        if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
            true).loopCircle x.state ⟨1, by decide⟩) = true
        then
          (if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
              false true).loopCircle x.state ⟨2, by decide⟩) = true then 7 else 2)
        else
          (if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
              false true).loopCircle x.state ⟨2, by decide⟩) = true then 2 else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value of `ψ₂` for `twoCrossingUnknot`: the circle beside the split keeps its label.  The
first of the two circles of `D₁(∗00)` is also a circle of `D₁(∗01)`: the chain
`(3 + 5 x) ⊗ (1 + x)` goes to `(3 + 5 x) ⊗ (1 ⊗ x + x ⊗ 1 + x ⊗ x)`. -/
theorem tangencyMaps_snd_false_twoCrossingUnknot_kept :
    ∀ x : EnhancedState
        (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false true),
      ((tangencyMaps ℤ twoCrossingUnknot (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 false).val
          (fun S =>
            if S.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
                false false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) x =
        if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
              true).loopCircle x.state ⟨1, by decide⟩) = false ∧
            x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
              true).loopCircle x.state ⟨2, by decide⟩) = false
        then 0
        else if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
            false true).loopCircle x.state ⟨0, by decide⟩) = true then 5 else 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value of `ψ₄` for `twoCrossingUnknot`: a split.  The chain `3 + 5 x` of the circle of
`D₁(∗10)` goes to `3 (1 ⊗ x + x ⊗ 1) + 5 (x ⊗ x)` on the two circles of `D₁(∗11)`. -/
theorem tangencyMaps_snd_true_twoCrossingUnknot :
    ∀ x : EnhancedState
        (twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true),
      ((tangencyMaps ℤ twoCrossingUnknot (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 true).val
          (fun S =>
            if S.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
                false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) x =
        if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
            true).loopCircle x.state ⟨0, by decide⟩) = true
        then
          (if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
              true).loopCircle x.state ⟨1, by decide⟩) = true then 5 else 3)
        else
          (if x.label ((twoCrossingUnknot.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true
              true).loopCircle x.state ⟨1, by decide⟩) = true then 3 else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value over a third crossing: the unit.  For two crossings of the left-handed trefoil the
diagram `D₁(∗00)` has a circle without crossings, and `ψ₁` merges it into another circle.  The
chain of all enhanced states in which this circle carries `1` goes to the chain of all enhanced
states of `D₁(∗10)`: for each smoothing of the third crossing and each labelling of the other
circles, merging a circle labelled `1` changes nothing. -/
theorem tangencyMaps_fst_false_trefoilLeft :
    ∀ x : EnhancedState
        (trefoilLeft.resolveTwo (0 : Fin 3) (1 : Fin 3) Fin.zero_ne_one true false),
      ((tangencyMaps ℤ trefoilLeft (0 : Fin 3) (1 : Fin 3) Fin.zero_ne_one).1 false).val
          (fun S =>
            if S.label ((trefoilLeft.resolveTwo (0 : Fin 3) (1 : Fin 3) Fin.zero_ne_one false
                false).loopCircle S.state ⟨0, by decide⟩) = false then 1 else 0) x = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value over a third crossing: the coproduct.  For two crossings of the right-handed trefoil
the diagram `D₁(∗11)` has a circle without crossings, which `ψ₄` splits off from another one.  The
sum of all enhanced states of `D₁(∗10)` goes to a chain with the coefficient `1` at every
enhanced state in which the new circle carries `x`, for each smoothing of the third crossing
and each labelling of the other circles: these come from `1 ⊗ x` in the coproduct of `1` and
from the coproduct `x ⊗ x` of `x`. -/
theorem tangencyMaps_snd_true_trefoilRight :
    ∀ x : EnhancedState
        (trefoilRight.resolveTwo (0 : Fin 3) (1 : Fin 3) Fin.zero_ne_one true true),
      x.label ((trefoilRight.resolveTwo (0 : Fin 3) (1 : Fin 3) Fin.zero_ne_one true
          true).loopCircle x.state ⟨0, by decide⟩) = true →
        ((tangencyMaps ℤ trefoilRight (0 : Fin 3) (1 : Fin 3) Fin.zero_ne_one).2 true).val
          (fun _ => 1) x = 1 := by
  decide +kernel

/-! ### The square -/

/-- The square commutes: from the chains of `D₁(∗00)` to the chains of `D₁(∗11)`, the composite
`ψ₄ ∘ ψ₁` through `D₁(∗10)` is the composite `ψ₃ ∘ ψ₂` through `D₁(∗01)`. -/
theorem tangencyMaps_snd_comp_tangencyMaps_fst {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) :
    ((tangencyMaps R D₁ a b hab).2 true).val ∘ₗ
        ((tangencyMaps R D₁ a b hab).1 false).val =
      ((tangencyMaps R D₁ a b hab).1 true).val ∘ₗ
        ((tangencyMaps R D₁ a b hab).2 false).val :=
  LinearMap.ext fun y => tangencyMaps_snd_tangencyMaps_fst R hab y

/-- Inside the chains of `D₁`, the sides `ψ₁` and `ψ₃` are the maps of the edges of the cube of
smoothings of `D₁` that change the crossing `a`, on the chains over the enhanced states with the
`0`-smoothing at `a` and the smoothing `v` at `b`: the square comes from the cube of `D₁`, split
by the smoothings at `a` and `b`. -/
theorem resolveIncl_tangencyMaps_fst {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (v : Bool) (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    resolveIncl R D₁ a true (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) v
        (((tangencyMaps R D₁ a b hab).1 v).val y)) =
      edgeMap R D₁ a (resolveIncl R D₁ a false
        (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y)) :=
  KhovanovB.resolveIncl_tangencyMaps_fst R hab v y

/-- Inside the chains of `D₁`, the sides `ψ₂` and `ψ₄` are the maps of the edges of the cube of
smoothings of `D₁` that change the crossing `b`, on the chains over the enhanced states with the
smoothing `u` at `a` and the `0`-smoothing at `b`. -/
theorem resolveIncl_tangencyMaps_snd {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (u : Bool) (y : EnhancedState (D₁.resolveTwo a b hab u false) → R) :
    resolveIncl R D₁ a u (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) true
        (((tangencyMaps R D₁ a b hab).2 u).val y)) =
      edgeMap R D₁ b (resolveIncl R D₁ a u
        (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) false y)) :=
  KhovanovB.resolveIncl_tangencyMaps_snd R hab u y

/-- Nothing is cut off in the definition of `ψ₁` and `ψ₃`: the saddle map at the crossing `a` of
`D₁` carries a chain over the enhanced states with the smoothing `v` at `b` to a chain over the
enhanced states with the smoothing `v` at `b`, and this chain is the value of the side of the
square. -/
theorem saddleMap_resolveIncl {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (v : Bool) (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    saddleMap R D₁ a (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v y) =
      resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) v
        (((tangencyMaps R D₁ a b hab).1 v).val y) :=
  KhovanovB.saddleMap_resolveIncl R hab v y

/-! ### The complex of a diagram with two crossings -/

/-- The source's complex, first part.  Let `a` and `b` be the only crossings of `D₁`.  Then the
Khovanov complex of `D₁` is the total complex of the square, the chains of the four diagrams
being taken as chains of `D₁`: on the chains of `D₁(∗00)` the differential of `D₁` is
`ψ₁ + ψ₂`. -/
theorem differential_of_two_crossings_zero_zero {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab false false) → R) :
    differential R D₁ (resolveIncl R D₁ a false
        (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) false y)) =
      resolveIncl R D₁ a true (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm)
          false (((tangencyMaps R D₁ a b hab).1 false).val y)) +
        resolveIncl R D₁ a false (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm)
          true (((tangencyMaps R D₁ a b hab).2 false).val y)) :=
  differential_resolveIncl_false_false R hab h2 y

/-- The source's complex, second part.  Let `a` and `b` be the only crossings of `D₁`.  On the
chains of `D₁(∗10)` the differential of `D₁` is `ψ₄` if `b` comes before `a`, as in the
differential `ψ₄ - ψ₃` of the source, and `-ψ₄` if `a` comes before `b`: the sign is on the
edges that change the later crossing, over the `1`-smoothing of the earlier one. -/
theorem differential_of_two_crossings_one_zero {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab true false) → R) :
    differential R D₁ (resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) false y)) =
      (if a < b then (-1 : R) else 1) • resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) true
          (((tangencyMaps R D₁ a b hab).2 true).val y)) :=
  differential_resolveIncl_true_false R hab h2 y

/-- The source's complex, third part.  Let `a` and `b` be the only crossings of `D₁`.  On the
chains of `D₁(∗01)` the differential of `D₁` is `-ψ₃` if `b` comes before `a`, as in the
differential `ψ₄ - ψ₃` of the source, and `ψ₃` if `a` comes before `b`. -/
theorem differential_of_two_crossings_zero_one {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab false true) → R) :
    differential R D₁ (resolveIncl R D₁ a false
        (resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) true y)) =
      (if b < a then (-1 : R) else 1) • resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) true
          (((tangencyMaps R D₁ a b hab).1 true).val y)) :=
  differential_resolveIncl_false_true R hab h2 y

/-- The source's complex, last part.  Let `a` and `b` be the only crossings of `D₁`.  On the
chains of `D₁(∗11)` the differential of `D₁` vanishes. -/
theorem differential_of_two_crossings_one_one {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (h2 : ∀ c : D₁.Crossing, c = a ∨ c = b)
    (y : EnhancedState (D₁.resolveTwo a b hab true true) → R) :
    differential R D₁ (resolveIncl R D₁ a true
        (resolveIncl R (D₁.resolve a true) (PD.unskip a b hab.symm) true y)) = 0 :=
  differential_resolveIncl_true_true R hab h2 y

/-- The example: for `splitPair` with `a = 1` and `b = 0`, the differential of the diagram on the
chains of `D₁(∗01)`, where two circles merge, is `-ψ₃`. -/
theorem differential_splitPair (y : EnhancedState
    (splitPair.resolveTwo (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm false true) → ℤ) :
    differential ℤ splitPair (resolveIncl ℤ splitPair (1 : Fin 2) false
        (resolveIncl ℤ (splitPair.resolve (1 : Fin 2) false)
          (PD.unskip (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one) true y)) =
      -resolveIncl ℤ splitPair (1 : Fin 2) true
        (resolveIncl ℤ (splitPair.resolve (1 : Fin 2) true)
          (PD.unskip (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one) true
          (((tangencyMaps ℤ splitPair (1 : Fin 2) (0 : Fin 2) Fin.zero_ne_one.symm).1
            true).val y)) :=
  (differential_of_two_crossings_zero_one splitPair (1 : Fin 2) (0 : Fin 2)
    Fin.zero_ne_one.symm (show ∀ c : Fin 2, c = 1 ∨ c = 0 by decide) y).trans
    ((congrArg (fun c : ℤ => c • _) (if_pos (show (0 : Fin 2) < 1 by decide))).trans
      (neg_one_smul ℤ _))

/-! ### Maps of cubes and of complexes -/

/-- The sides `ψ₁` and `ψ₃` are maps of cubes: they commute with the maps of the edges of the
cubes of smoothings of `D₁(∗0v)` and `D₁(∗1v)` that change any crossing. -/
theorem tangencyMaps_fst_comp_edgeMap {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (v : Bool) (k : (D₁.resolveTwo a b hab false v).Crossing) :
    ((tangencyMaps R D₁ a b hab).1 v).val ∘ₗ
        edgeMap R (D₁.resolveTwo a b hab false v) k =
      edgeMap R (D₁.resolveTwo a b hab true v) k ∘ₗ
        ((tangencyMaps R D₁ a b hab).1 v).val :=
  LinearMap.ext fun y => tangencyMaps_fst_edgeMap R hab v k y

/-- The sides `ψ₂` and `ψ₄` are maps of cubes: they commute with the maps of the edges of the
cubes of smoothings of `D₁(∗u0)` and `D₁(∗u1)` that change any crossing. -/
theorem tangencyMaps_snd_comp_edgeMap {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (u : Bool) (k : (D₁.resolveTwo a b hab u false).Crossing) :
    ((tangencyMaps R D₁ a b hab).2 u).val ∘ₗ
        edgeMap R (D₁.resolveTwo a b hab u false) k =
      edgeMap R (D₁.resolveTwo a b hab u true) k ∘ₗ
        ((tangencyMaps R D₁ a b hab).2 u).val :=
  LinearMap.ext fun y => tangencyMaps_snd_edgeMap R hab u k y

/-- The sides `ψ₁` and `ψ₃` are sums of maps between the modules of the single states of the
two cubes, as maps of cubes are: they commute with the multiplication of the coefficients by any
function of the state. -/
theorem tangencyMaps_fst_mul_state {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (v : Bool) (g : (Fin (D₁.numCrossings - 1 - 1) → Bool) → R)
    (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) :
    ((tangencyMaps R D₁ a b hab).1 v).val (fun x => g x.state * y x) =
      fun x₁ => g x₁.state * ((tangencyMaps R D₁ a b hab).1 v).val y x₁ :=
  KhovanovB.tangencyMaps_fst_mul_state R hab v g y

/-- The sides `ψ₂` and `ψ₄` are sums of maps between the modules of the single states of the
two cubes: they commute with the multiplication of the coefficients by any function of the
state. -/
theorem tangencyMaps_snd_mul_state {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (u : Bool) (g : (Fin (D₁.numCrossings - 1 - 1) → Bool) → R)
    (y : EnhancedState (D₁.resolveTwo a b hab u false) → R) :
    ((tangencyMaps R D₁ a b hab).2 u).val (fun x => g x.state * y x) =
      fun x₁ => g x₁.state * ((tangencyMaps R D₁ a b hab).2 u).val y x₁ :=
  KhovanovB.tangencyMaps_snd_mul_state R hab u g y

/-- The sides `ψ₁` and `ψ₃` come from maps `φ₁` and `φ₃` of cubes, one map for each smoothing of
the other crossings: a chain over the enhanced states with one state `s` goes to a chain over
the enhanced states with the same state `s`. -/
theorem tangencyMaps_fst_apply_of_state_ne {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (v : Bool) (s : Fin (D₁.numCrossings - 1 - 1) → Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab false v) → R) (hy : ∀ x, y x ≠ 0 → x.state = s)
    (x' : EnhancedState (D₁.resolveTwo a b hab true v)) (hx' : x'.state ≠ s) :
    ((tangencyMaps R D₁ a b hab).1 v).val y x' = 0 := by
  have hy' : (fun x => (if x.state = s then (1 : R) else 0) * y x) = y := by
    funext x
    by_cases h : x.state = s
    · exact (congrArg (· * y x) (if_pos h)).trans (one_mul _)
    · exact (congrArg (· * y x) (if_neg h)).trans
        ((zero_mul _).trans (by_contra fun h0 => h (hy x (Ne.symm h0))))
  have key := congrFun
    (tangencyMaps_fst_mul_state D₁ a b hab v (fun t => if t = s then 1 else 0) y) x'
  exact (congrArg (fun z => ((tangencyMaps R D₁ a b hab).1 v).val z x') hy'.symm).trans
    (key.trans ((congrArg (· * _) (if_neg hx')).trans (zero_mul _)))

/-- The sides `ψ₂` and `ψ₄` come from maps `φ₂` and `φ₄` of cubes, one map for each smoothing of
the other crossings: a chain over the enhanced states with one state `s` goes to a chain over
the enhanced states with the same state `s`. -/
theorem tangencyMaps_snd_apply_of_state_ne {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (u : Bool) (s : Fin (D₁.numCrossings - 1 - 1) → Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab u false) → R) (hy : ∀ x, y x ≠ 0 → x.state = s)
    (x' : EnhancedState (D₁.resolveTwo a b hab u true)) (hx' : x'.state ≠ s) :
    ((tangencyMaps R D₁ a b hab).2 u).val y x' = 0 := by
  have hy' : (fun x => (if x.state = s then (1 : R) else 0) * y x) = y := by
    funext x
    by_cases h : x.state = s
    · exact (congrArg (· * y x) (if_pos h)).trans (one_mul _)
    · exact (congrArg (· * y x) (if_neg h)).trans
        ((zero_mul _).trans (by_contra fun h0 => h (hy x (Ne.symm h0))))
  have key := congrFun
    (tangencyMaps_snd_mul_state D₁ a b hab u (fun t => if t = s then 1 else 0) y) x'
  exact (congrArg (fun z => ((tangencyMaps R D₁ a b hab).2 u).val z x') hy'.symm).trans
    (key.trans ((congrArg (· * _) (if_neg hx')).trans (zero_mul _)))

/-- The sides `ψ₁` and `ψ₃` are maps of complexes: they commute with the Khovanov differentials
of `D₁(∗0v)` and `D₁(∗1v)`. -/
theorem differential_comp_tangencyMaps_fst {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (v : Bool) :
    differential R (D₁.resolveTwo a b hab true v) ∘ₗ
        ((tangencyMaps R D₁ a b hab).1 v).val =
      ((tangencyMaps R D₁ a b hab).1 v).val ∘ₗ
        differential R (D₁.resolveTwo a b hab false v) :=
  LinearMap.ext fun y => differential_tangencyMaps_fst R hab v y

/-- The sides `ψ₂` and `ψ₄` are maps of complexes: they commute with the Khovanov differentials
of `D₁(∗u0)` and `D₁(∗u1)`. -/
theorem differential_comp_tangencyMaps_snd {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (u : Bool) :
    differential R (D₁.resolveTwo a b hab u true) ∘ₗ
        ((tangencyMaps R D₁ a b hab).2 u).val =
      ((tangencyMaps R D₁ a b hab).2 u).val ∘ₗ
        differential R (D₁.resolveTwo a b hab u false) :=
  LinearMap.ext fun y => differential_tangencyMaps_snd R hab u y

/-- The shift `{-1}` of the source: the sides `ψ₁` and `ψ₃` keep the height and lower the degree
by one. -/
theorem tangencyMaps_fst_mem_bracketPiece {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (v : Bool) {y : EnhancedState (D₁.resolveTwo a b hab false v) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D₁.resolveTwo a b hab false v) i j) :
    ((tangencyMaps R D₁ a b hab).1 v).val y ∈
      bracketPiece R (D₁.resolveTwo a b hab true v) i (j - 1) :=
  KhovanovB.tangencyMaps_fst_mem_bracketPiece R hab v hy

/-- The shift `{-1}` of the source: the sides `ψ₂` and `ψ₄` keep the height and lower the degree
by one. -/
theorem tangencyMaps_snd_mem_bracketPiece {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (u : Bool) {y : EnhancedState (D₁.resolveTwo a b hab u false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D₁.resolveTwo a b hab u false) i j) :
    ((tangencyMaps R D₁ a b hab).2 u).val y ∈
      bracketPiece R (D₁.resolveTwo a b hab u true) i (j - 1) :=
  KhovanovB.tangencyMaps_snd_mem_bracketPiece R hab u hy

/-- The shift cannot be left out for `ψ₁` and `ψ₃`: no chain of degree `j` goes to a chain of
degree `j` other than zero. -/
theorem tangencyMaps_fst_eq_zero_of_mem_bracketPiece {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (v : Bool)
    {y : EnhancedState (D₁.resolveTwo a b hab false v) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D₁.resolveTwo a b hab false v) i j)
    (h : ((tangencyMaps R D₁ a b hab).1 v).val y ∈
      bracketPiece R (D₁.resolveTwo a b hab true v) i j) :
    ((tangencyMaps R D₁ a b hab).1 v).val y = 0 := by
  funext x
  by_contra hx
  have h1 := (tangencyMaps_fst_mem_bracketPiece D₁ a b hab v hy x hx).2
  have h2 := (h x hx).2
  omega

/-- The shift cannot be left out for `ψ₂` and `ψ₄`: no chain of degree `j` goes to a chain of
degree `j` other than zero. -/
theorem tangencyMaps_snd_eq_zero_of_mem_bracketPiece {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (u : Bool)
    {y : EnhancedState (D₁.resolveTwo a b hab u false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D₁.resolveTwo a b hab u false) i j)
    (h : ((tangencyMaps R D₁ a b hab).2 u).val y ∈
      bracketPiece R (D₁.resolveTwo a b hab u true) i j) :
    ((tangencyMaps R D₁ a b hab).2 u).val y = 0 := by
  funext x
  by_contra hx
  have h1 := (tangencyMaps_snd_mem_bracketPiece D₁ a b hab u hy x hx).2
  have h2 := (h x hx).2
  omega

/-- The source's `ψ₁ : C(D₁(∗00)) → C(D₁(∗10)){-1}` and `ψ₃`, as morphisms of cochain complexes.
In each degree `j` the side that changes `a` restricts to a morphism from the part of degree `j`
of the Khovanov complex of `D₁(∗0v)` to the part of degree `j - 1` of the Khovanov complex of
`D₁(∗1v)`, with the same values on the chains of each height. -/
theorem exists_hom_tangencyMaps_fst {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (v : Bool) (j : ℤ) :
    ∃ φ : unnormalizedComplex R (D₁.resolveTwo a b hab false v) j ⟶
        unnormalizedComplex R (D₁.resolveTwo a b hab true v) (j - 1),
      ∀ (i : ℤ) (y : bracketPiece R (D₁.resolveTwo a b hab false v) i j),
        (bracketPiece R (D₁.resolveTwo a b hab true v) i (j - 1)).subtype ((φ.f i).hom y) =
          ((tangencyMaps R D₁ a b hab).1 v).val y :=
  ((tangencyMaps R D₁ a b hab).1 v).exists_hom j

/-- The source's `ψ₂ : C(D₁(∗00)) → C(D₁(∗01)){-1}` and `ψ₄`, as morphisms of cochain complexes.
In each degree `j` the side that changes `b` restricts to a morphism from the part of degree `j`
of the Khovanov complex of `D₁(∗u0)` to the part of degree `j - 1` of the Khovanov complex of
`D₁(∗u1)`, with the same values on the chains of each height. -/
theorem exists_hom_tangencyMaps_snd {R : Type*} [CommRing R] (D₁ : PD) (a b : D₁.Crossing)
    (hab : a ≠ b) (u : Bool) (j : ℤ) :
    ∃ φ : unnormalizedComplex R (D₁.resolveTwo a b hab u false) j ⟶
        unnormalizedComplex R (D₁.resolveTwo a b hab u true) (j - 1),
      ∀ (i : ℤ) (y : bracketPiece R (D₁.resolveTwo a b hab u false) i j),
        (bracketPiece R (D₁.resolveTwo a b hab u true) i (j - 1)).subtype ((φ.f i).hom y) =
          ((tangencyMaps R D₁ a b hab).2 u).val y :=
  ((tangencyMaps R D₁ a b hab).2 u).exists_hom j

/-- The shifts of the source for the four diagrams.  Inside the complex of `D₁`, a chain of
`D₁(∗uv)` has its height and its degree raised by the number of `1`-smoothings among `u` and
`v`: by one for `D₁(∗10)` and `D₁(∗01)`, the shifts `[-1]{-1}`, and by two for `D₁(∗11)`, the
shifts `[-2]{-2}`. -/
theorem resolveIncl_resolveIncl_mem_bracketPiece_iff {R : Type*} [CommRing R] (D₁ : PD)
    (a b : D₁.Crossing) (hab : a ≠ b) (u v : Bool)
    (y : EnhancedState (D₁.resolveTwo a b hab u v) → R) (i j : ℤ) :
    resolveIncl R D₁ a u (resolveIncl R (D₁.resolve a u) (PD.unskip a b hab.symm) v y) ∈
        bracketPiece R D₁ (i + ((if u = true then 1 else 0) + if v = true then 1 else 0))
          (j + ((if u = true then 1 else 0) + if v = true then 1 else 0)) ↔
      y ∈ bracketPiece R (D₁.resolveTwo a b hab u v) i j :=
  KhovanovB.resolveIncl_resolveIncl_mem_bracketPiece_iff R hab u v y i j

/-! ### What fails -/

set_option maxRecDepth 100000 in
/-- What fails.  The side `ψ₃` of the square of `splitPair` is not injective: it merges two
circles, and the chain `x ⊗ x` goes to zero. -/
theorem not_injective_tangencyMaps_fst_splitPair :
    ¬ Function.Injective
      (((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 true).val) := by
  intro h
  have h0 : ∀ x : EnhancedState
      (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true),
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 true).val
        (fun S =>
          if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
                true).loopCircle S.state ⟨0, by decide⟩) = true ∧
              S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
                true).loopCircle S.state ⟨1, by decide⟩) = true
            then 1 else 0) x = 0 := by
    decide +kernel
  have h1 := h ((funext h0).trans
    (map_zero
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 true).val).symm)
  have h2 := congrFun h1 ⟨fun k => k.elim0, fun _ => true⟩
  rw [if_pos ⟨rfl, rfl⟩] at h2
  exact one_ne_zero h2

/-- What fails.  The square does not anticommute: for `splitPair` the composite `ψ₄ ∘ ψ₁` is not
the negative of the composite `ψ₃ ∘ ψ₂`.  The signs that make the squares of the cube of `D₁`
anticommute belong to the differential of `D₁`, not to the maps `ψ`. -/
theorem tangencyMaps_not_anticomm :
    ¬ ∀ y : EnhancedState
        (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false false) → ℤ,
      ((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 true).val
          (((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 false).val y) =
        -((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).1 true).val
          (((tangencyMaps ℤ splitPair (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one).2 false).val y) := by
  intro h
  have hv := (tangencyMaps_snd_tangencyMaps_fst_splitPair ⟨fun k => k.elim0, fun _ => true⟩).trans
    (if_pos rfl)
  have e2 := congrFun (h (fun S =>
    if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
      false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3))
    ⟨fun k => k.elim0, fun _ => true⟩
  have e3 := tangencyMaps_snd_tangencyMaps_fst ℤ (D₁ := splitPair) (a := (0 : Fin 2))
    (b := (1 : Fin 2)) Fin.zero_ne_one (fun S =>
      if S.label ((splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one false
        false).loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3)
  have e4 := e2.trans (congrArg
    (fun f : EnhancedState
        (splitPair.resolveTwo (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one true true) → ℤ =>
      -(f ⟨fun k => k.elim0, fun _ => true⟩)) e3.symm)
  exact absurd (hv.symm.trans (e4.trans (congrArg Neg.neg hv))) (by decide)

end TangencySquareSanity

end KhovanovB

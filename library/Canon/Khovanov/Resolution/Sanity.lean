/-
Tests for the inclusion of the chains of a smoothed diagram.
-/
import Canon.Khovanov.Resolution
import Canon.Khovanov.SplitOff
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for `KhovanovB.resolveIncl`

The Khovanov bracket of a diagram with a crossing `c` is the flattening of a map from the bracket
of the diagram with `c` replaced by its 0-smoothing to the bracket of the diagram with `c`
replaced by its 1-smoothing, shifted by one in height and in degree.  `KhovanovB.resolveIncl` is
the inclusion of the chains of either smoothed diagram into the chains of the diagram.

The tests give its values on the diagrams of the unknot with one crossing (where both smoothings
close up circles without crossings, one of them two at once), of the Hopf link (for both
crossings, so that the crossings before and after the smoothed one are seen) and of the trefoil
(for the middle crossing), with and without a further component without crossings.  The general
tests say that the two inclusions are injective with complementary ranges, the chains supported
on the states with the given smoothing at `c`; that they shift the bigrading by `(0, 0)` and
`(1, 1)`; and that the differential of the diagram induces the differentials of the two smoothed
diagrams, the 1-smoothing giving a subcomplex for every crossing, with the differential of the
smoothed diagram when `c` is the last crossing.  The last tests say that the numbering of the
components without crossings is harmless: renumbering them is an automorphism of the complex of
the smoothed diagram, and the inclusion for the other order of two circles closed up at once is
the inclusion after their exchange.
-/

namespace KhovanovB

namespace ResolutionSanity

open Diagram Diagram.Example

/-- The coefficients of the image of a basis vector: `r` at the enhanced state with the smoothing
`e` at `c` whose restriction is the given enhanced state, `0` elsewhere. -/
theorem resolveIncl_single_apply {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) (e : Bool)
    (x : EnhancedState (D.resolve c e)) (r : R) (S : EnhancedState D) :
    resolveIncl R D c e (Pi.single x r) S =
      if S.state c = e ∧ S.restrict c e = x then r else 0 := by
  show (if S.state c = e then (Pi.single x r : _ → R) (S.restrict c e) else 0) = _
  by_cases h : S.state c = e
  · by_cases h' : S.restrict c e = x
    · rw [if_pos h, if_pos ⟨h, h'⟩, h', Pi.single_eq_same]
    · rw [if_pos h, if_neg (fun hh => h' hh.2), Pi.single_eq_of_ne h']
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

/-! ### Values -/

set_option maxRecDepth 100000 in
/-- Value.  The 0-smoothing of the crossing of the unknot diagram with one crossing consists of
two circles without crossings.  The basis vector of a labelling of the two circles goes to the
basis vector of the enhanced state over the state `0` whose circle through the dart `0` carries
the label of the first circle and whose circle through the dart `2` carries the label of the
second one. -/
theorem resolveIncl_kink_false :
    ∀ (x : EnhancedState (kink.resolve (0 : Fin 1) false)) (S : EnhancedState kink),
      resolveIncl ℤ kink (0 : Fin 1) false (Pi.single x 1) S =
        if S.state (0 : Fin 1) = false ∧
            S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) =
              x.label ((kink.resolve (0 : Fin 1) false).loopCircle x.state ⟨0, by decide⟩) ∧
            S.label (kink.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) =
              x.label ((kink.resolve (0 : Fin 1) false).loopCircle x.state ⟨1, by decide⟩)
        then 1 else 0 := by
  intro x S
  refine (resolveIncl_single_apply kink (0 : Fin 1) false x 1 S).trans ?_
  revert x S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  The 1-smoothing of the crossing of the unknot diagram with one crossing is a single
circle without crossings.  The basis vector of a label of this circle goes to the basis vector of
the enhanced state over the state `1` whose only circle carries that label. -/
theorem resolveIncl_kink_true :
    ∀ (x : EnhancedState (kink.resolve (0 : Fin 1) true)) (S : EnhancedState kink),
      resolveIncl ℤ kink (0 : Fin 1) true (Pi.single x 1) S =
        if S.state (0 : Fin 1) = true ∧
            S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) =
              x.label ((kink.resolve (0 : Fin 1) true).loopCircle x.state ⟨0, by decide⟩)
        then 1 else 0 := by
  intro x S
  refine (resolveIncl_single_apply kink (0 : Fin 1) true x 1 S).trans ?_
  revert x S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  Smoothing the first crossing of the Hopf link diagram, either way, leaves a diagram
with one crossing, the second crossing of the Hopf link.  The basis vector of an enhanced state
of the smoothed diagram goes to the basis vector of the enhanced state of the Hopf link diagram
with the given smoothing at the first crossing, the same smoothing at the second crossing, and
the same labels on the circles through the darts of the second crossing. -/
theorem resolveIncl_hopf_first :
    ∀ (e : Bool) (x : EnhancedState (hopf.resolve (0 : Fin 2) e)) (S : EnhancedState hopf),
      resolveIncl ℤ hopf (0 : Fin 2) e (Pi.single x 1) S =
        if S.state (0 : Fin 2) = e ∧ S.state (1 : Fin 2) = x.state (0 : Fin 1) ∧
            ∀ i : ZMod 4, S.label (hopf.dartCircle S.state ((1 : Fin 2), i)) =
              x.label ((hopf.resolve (0 : Fin 2) e).dartCircle x.state ((0 : Fin 1), i))
        then 1 else 0 := by
  intro e x S
  refine (resolveIncl_single_apply hopf (0 : Fin 2) e x 1 S).trans ?_
  revert e x S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  The same for the second crossing of the Hopf link diagram: the crossing that is left
is the first crossing of the Hopf link. -/
theorem resolveIncl_hopf_last :
    ∀ (e : Bool) (x : EnhancedState (hopf.resolve (1 : Fin 2) e)) (S : EnhancedState hopf),
      resolveIncl ℤ hopf (1 : Fin 2) e (Pi.single x 1) S =
        if S.state (1 : Fin 2) = e ∧ S.state (0 : Fin 2) = x.state (0 : Fin 1) ∧
            ∀ i : ZMod 4, S.label (hopf.dartCircle S.state ((0 : Fin 2), i)) =
              x.label ((hopf.resolve (1 : Fin 2) e).dartCircle x.state ((0 : Fin 1), i))
        then 1 else 0 := by
  intro e x S
  refine (resolveIncl_single_apply hopf (1 : Fin 2) e x 1 S).trans ?_
  revert e x S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  With a further component without crossings: that component stays the first component
without crossings and keeps its label, and the two circles that the 0-smoothing of the crossing
closes up come after it, the one through the dart `0` first. -/
theorem resolveIncl_kink_addLoop :
    ∀ (x : EnhancedState (kink.addLoop.resolve (0 : Fin 1) false))
      (S : EnhancedState kink.addLoop),
      resolveIncl ℤ kink.addLoop (0 : Fin 1) false (Pi.single x 1) S =
        if S.state (0 : Fin 1) = false ∧
            S.label (kink.addLoop.loopCircle S.state (0 : Fin 1)) =
              x.label ((kink.addLoop.resolve (0 : Fin 1) false).loopCircle x.state
                ⟨0, by decide⟩) ∧
            S.label (kink.addLoop.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) =
              x.label ((kink.addLoop.resolve (0 : Fin 1) false).loopCircle x.state
                ⟨1, by decide⟩) ∧
            S.label (kink.addLoop.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) =
              x.label ((kink.addLoop.resolve (0 : Fin 1) false).loopCircle x.state
                ⟨2, by decide⟩)
        then 1 else 0 := by
  intro x S
  refine (resolveIncl_single_apply kink.addLoop (0 : Fin 1) false x 1 S).trans ?_
  revert x S
  decide +kernel

/-- The arcs of the diagram `kinkTurned`: one arc joins the darts `1` and `2`, the other the
darts `3` and `0`. -/
def kinkTurnedEdge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (0, 0) => (0, 3)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 1)
  | (0, 3) => (0, 0)

instance : Fact (Diagram.IsPlanarPairing kinkTurnedEdge) := ⟨by decide⟩

/-- The diagram of the unknot with one crossing, its darts numbered from a dart of the
overcrossing strand: the diagram `kink` turned by a quarter of a turn. -/
def kinkTurned : PD :=
  ⟨1, kinkTurnedEdge, by decide, by decide, PD.overOfOdd fun _ => false, PD.overOfOdd_rot _, 0⟩

set_option maxRecDepth 100000 in
/-- Value.  On the turned diagram the 0-smoothing joins the dart `0` with the dart `3` and the
dart `2` with the dart `1`, and closes up two circles again: the first is the circle through the
darts `0` and `3`, the second the circle through the darts `2` and `1`, which does not pass
through the dart `3`. -/
theorem resolveIncl_kinkTurned_false :
    ∀ (x : EnhancedState (kinkTurned.resolve (0 : Fin 1) false)) (S : EnhancedState kinkTurned),
      resolveIncl ℤ kinkTurned (0 : Fin 1) false (Pi.single x 1) S =
        if S.state (0 : Fin 1) = false ∧
            S.label (kinkTurned.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) =
              x.label ((kinkTurned.resolve (0 : Fin 1) false).loopCircle x.state
                ⟨0, by decide⟩) ∧
            S.label (kinkTurned.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) =
              x.label ((kinkTurned.resolve (0 : Fin 1) false).loopCircle x.state
                ⟨1, by decide⟩) ∧
            kinkTurned.dartCircle S.state ((0 : Fin 1), (3 : ZMod 4)) =
              kinkTurned.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4)) ∧
            kinkTurned.dartCircle S.state ((0 : Fin 1), (1 : ZMod 4)) =
              kinkTurned.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))
        then 1 else 0 := by
  intro x S
  refine (resolveIncl_single_apply kinkTurned (0 : Fin 1) false x 1 S).trans ?_
  revert x S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  The 0-smoothing of the first crossing of the unknot diagram with two crossings closes
up exactly one circle without crossings, through the darts `2` and `3` of that crossing; the arc
at the dart `0` does not close up.  The new component carries the label of the circle through the
dart `2`, and the circles through the darts of the other crossing keep their labels. -/
theorem resolveIncl_twoCrossingUnknot_first_false :
    ∀ (x : EnhancedState (twoCrossingUnknot.resolve (0 : Fin 2) false))
      (S : EnhancedState twoCrossingUnknot),
      resolveIncl ℤ twoCrossingUnknot (0 : Fin 2) false (Pi.single x 1) S =
        if S.state (0 : Fin 2) = false ∧ S.state (1 : Fin 2) = x.state (0 : Fin 1) ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((0 : Fin 2), (2 : ZMod 4))) =
              x.label ((twoCrossingUnknot.resolve (0 : Fin 2) false).loopCircle x.state
                ⟨0, by decide⟩) ∧
            ∀ i : ZMod 4, S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), i)) =
              x.label ((twoCrossingUnknot.resolve (0 : Fin 2) false).dartCircle x.state
                ((0 : Fin 1), i))
        then 1 else 0 := by
  intro x S
  refine (resolveIncl_single_apply twoCrossingUnknot (0 : Fin 2) false x 1 S).trans ?_
  revert x S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  The 1-smoothing of the second crossing of the same diagram closes up exactly one
circle without crossings, through the darts `0` and `3` of that crossing; the arc at the dart `2`
does not close up.  The new component carries the label of the circle through the dart `0`. -/
theorem resolveIncl_twoCrossingUnknot_last_true :
    ∀ (x : EnhancedState (twoCrossingUnknot.resolve (1 : Fin 2) true))
      (S : EnhancedState twoCrossingUnknot),
      resolveIncl ℤ twoCrossingUnknot (1 : Fin 2) true (Pi.single x 1) S =
        if S.state (1 : Fin 2) = true ∧ S.state (0 : Fin 2) = x.state (0 : Fin 1) ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), (0 : ZMod 4))) =
              x.label ((twoCrossingUnknot.resolve (1 : Fin 2) true).loopCircle x.state
                ⟨0, by decide⟩) ∧
            ∀ i : ZMod 4, S.label (twoCrossingUnknot.dartCircle S.state ((0 : Fin 2), i)) =
              x.label ((twoCrossingUnknot.resolve (1 : Fin 2) true).dartCircle x.state
                ((0 : Fin 1), i))
        then 1 else 0 := by
  intro x S
  refine (resolveIncl_single_apply twoCrossingUnknot (1 : Fin 2) true x 1 S).trans ?_
  revert x S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value (three crossings, the middle one).  Smoothing the second crossing of the left-handed
trefoil diagram, either way, leaves a diagram with two crossings, the first and the third
crossing of the trefoil, in this order.  The basis vector of an enhanced state of the smoothed
diagram goes to the basis vector of the enhanced state of the trefoil diagram with the given
smoothing at the second crossing, the same smoothings at the first and the third crossing, and
the same labels on the circles through the darts of these two crossings. -/
theorem resolveIncl_trefoilLeft_middle :
    ∀ (e : Bool) (x : EnhancedState (trefoilLeft.resolve (1 : Fin 3) e))
      (S : EnhancedState trefoilLeft),
      resolveIncl ℤ trefoilLeft (1 : Fin 3) e (Pi.single x 1) S =
        if S.state (1 : Fin 3) = e ∧ S.state (0 : Fin 3) = x.state (0 : Fin 2) ∧
            S.state (2 : Fin 3) = x.state (1 : Fin 2) ∧
            (∀ i : ZMod 4, S.label (trefoilLeft.dartCircle S.state ((0 : Fin 3), i)) =
              x.label ((trefoilLeft.resolve (1 : Fin 3) e).dartCircle x.state ((0 : Fin 2), i))) ∧
            ∀ i : ZMod 4, S.label (trefoilLeft.dartCircle S.state ((2 : Fin 3), i)) =
              x.label ((trefoilLeft.resolve (1 : Fin 3) e).dartCircle x.state ((1 : Fin 2), i))
        then 1 else 0 := by
  intro e x S
  refine (resolveIncl_single_apply trefoilLeft (1 : Fin 3) e x 1 S).trans ?_
  revert e x S
  decide +kernel

/-! ### The two smoothings split the chains -/

/-- A basis vector goes to a basis vector, of an enhanced state with the smoothing `e` at `c`. -/
theorem resolveIncl_single_eq {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) (e : Bool)
    (x : EnhancedState (D.resolve c e)) (r : R) :
    ∃ S : EnhancedState D, S.state c = e ∧ resolveIncl R D c e (Pi.single x r) = Pi.single S r :=
  ⟨x.lift, x.lift_state_self, resolveIncl_single R x r⟩

/-- The inclusion is injective. -/
theorem injective_resolveIncl (R : Type*) [CommRing R] (D : PD) (c : D.Crossing) (e : Bool) :
    Function.Injective (resolveIncl R D c e) :=
  resolveIncl_injective R

/-- The range of the inclusion: the chains that vanish at the enhanced states with the other
smoothing at `c`. -/
theorem mem_range_resolveIncl_iff {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) (e : Bool)
    (f : EnhancedState D → R) :
    f ∈ LinearMap.range (resolveIncl R D c e) ↔ ∀ S, f S ≠ 0 → S.state c = e :=
  mem_range_resolveIncl R

/-- The chains of a diagram are the direct sum of the chains of the two smoothings of a
crossing. -/
theorem isCompl_range_resolveIncl (R : Type*) [CommRing R] (D : PD) (c : D.Crossing) :
    IsCompl (LinearMap.range (resolveIncl R D c false))
      (LinearMap.range (resolveIncl R D c true)) := by
  refine ⟨Submodule.disjoint_def.2 fun f h0 h1 => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun f => ?_⟩
  · funext S
    by_contra hS
    have e0 := (mem_range_resolveIncl R).1 h0 S hS
    have e1 := (mem_range_resolveIncl R).1 h1 S hS
    rw [e0] at e1
    exact Bool.false_ne_true e1
  · refine ⟨fun S => if S.state c = false then f S else 0,
      fun S => if S.state c = true then f S else 0, ?_, ?_, ?_⟩
    · refine (mem_range_resolveIncl R).2 fun S hS => ?_
      by_contra h
      exact hS (if_neg h)
    · refine (mem_range_resolveIncl R).2 fun S hS => ?_
      by_contra h
      exact hS (if_neg h)
    · funext S
      show (if S.state c = false then f S else 0) + (if S.state c = true then f S else 0) = f S
      cases S.state c <;> simp

/-- Fails.  The basis vector of an enhanced state with the other smoothing at `c` is not in the
range, so the inclusion is not surjective as soon as there is such an enhanced state. -/
theorem single_notMem_range_resolveIncl (D : PD) (c : D.Crossing) (e : Bool)
    (S : EnhancedState D) (hS : S.state c ≠ e) :
    (Pi.single S 1 : EnhancedState D → ℤ) ∉ LinearMap.range (resolveIncl ℤ D c e) := fun h =>
  hS ((mem_range_resolveIncl ℤ).1 h S (by rw [Pi.single_eq_same]; exact one_ne_zero))

/-- The rank of the range of the inclusion is the number of enhanced states of the smoothed
diagram. -/
theorem finrank_range_resolveIncl (D : PD) (c : D.Crossing) (e : Bool) :
    Module.finrank ℤ (LinearMap.range (resolveIncl ℤ D c e)) =
      Fintype.card (EnhancedState (D.resolve c e)) := by
  rw [← (LinearEquiv.ofInjective _ (resolveIncl_injective ℤ)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

set_option maxRecDepth 100000 in
/-- Value.  The chains of the unknot diagram with one crossing have rank `6`; those of its
0-smoothing, two circles, contribute rank `4` and those of its 1-smoothing, one circle, rank
`2`. -/
theorem finrank_range_resolveIncl_kink :
    Module.finrank ℤ (LinearMap.range (resolveIncl ℤ kink (0 : Fin 1) false)) = 4 ∧
      Module.finrank ℤ (LinearMap.range (resolveIncl ℤ kink (0 : Fin 1) true)) = 2 ∧
      Module.finrank ℤ (EnhancedState kink → ℤ) = 6 := by
  refine ⟨(finrank_range_resolveIncl kink (0 : Fin 1) false).trans ?_,
    (finrank_range_resolveIncl kink (0 : Fin 1) true).trans ?_,
    (Module.finrank_fintype_fun_eq_card ℤ).trans ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### The bigrading -/

/-- The chains of the 0-smoothing keep their height and degree. -/
theorem resolveIncl_false_mem_bracketPiece_iff {R : Type*} [CommRing R] (D : PD)
    (c : D.Crossing) (y : EnhancedState (D.resolve c false) → R) (i j : ℤ) :
    resolveIncl R D c false y ∈ bracketPiece R D i j ↔
      y ∈ bracketPiece R (D.resolve c false) i j := by
  have h := resolveIncl_mem_bracketPiece_iff R (D := D) (c := c) (e := false) y i j
  rwa [if_neg Bool.false_ne_true, add_zero, add_zero] at h

/-- The chains of the 1-smoothing are shifted by one in height and by one in degree. -/
theorem resolveIncl_true_mem_bracketPiece_iff {R : Type*} [CommRing R] (D : PD)
    (c : D.Crossing) (y : EnhancedState (D.resolve c true) → R) (i j : ℤ) :
    resolveIncl R D c true y ∈ bracketPiece R D (i + 1) (j + 1) ↔
      y ∈ bracketPiece R (D.resolve c true) i j := by
  have h := resolveIncl_mem_bracketPiece_iff R (D := D) (c := c) (e := true) y i j
  rwa [if_pos rfl] at h

/-! ### The differential -/

/-- For a planar diagram, the differential of a chain of the 0-smoothing of a crossing is its
differential in the smoothed diagram plus a chain of the 1-smoothing: the chains of the
0-smoothing are a quotient complex, with the differential of the smoothed diagram. -/
theorem differential_resolveIncl_false_sub_mem {R : Type*} [CommRing R] (D : PD)
    (hD : D.IsPlanar) (c : D.Crossing) (y : EnhancedState (D.resolve c false) → R) :
    differential R D (resolveIncl R D c false y) -
        resolveIncl R D c false (differential R (D.resolve c false) y) ∈
      LinearMap.range (resolveIncl R D c true) := by
  refine (mem_range_resolveIncl R).2 fun T hT => ?_
  by_contra h
  have hT' : T.state c = false := by
    cases hc : T.state c
    · rfl
    · exact absurd hc h
  refine hT ?_
  rw [Pi.sub_apply, differential_resolveIncl_apply R (isMergeSplit_of_isPlanar hD) 1
    (fun k => if_neg fun hh => Bool.false_ne_true hh.1) y hT', Int.cast_one, one_mul, sub_self]

/-- Every diagram is planar, so in every diagram the differential of a chain of the 0-smoothing of
a crossing is its differential in the smoothed diagram plus a chain of the 1-smoothing. -/
theorem differential_resolveIncl_false_sub_mem_diagram {R : Type*} [CommRing R] (D : PD)
    (c : D.Crossing) (y : EnhancedState (D.resolve c false) → R) :
    differential R D (resolveIncl R D c false y) -
        resolveIncl R D c false (differential R (D.resolve c false) y) ∈
      LinearMap.range (resolveIncl R D c true) :=
  ResolutionSanity.differential_resolveIncl_false_sub_mem D D.isPlanar c y

/-- For a planar diagram, the chains of the 1-smoothing of the last crossing are a subcomplex,
with the differential of the smoothed diagram. -/
theorem differential_resolveIncl_true_last {R : Type*} [CommRing R] (D : PD) (hD : D.IsPlanar)
    (c : D.Crossing) (hc : ∀ k, k ≤ c) (y : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c true y) =
      resolveIncl R D c true (differential R (D.resolve c true) y) :=
  differential_resolveIncl_true_of_last R (isMergeSplit_of_isPlanar hD) hc y

/-- Every diagram is planar, so in every diagram the chains of the 1-smoothing of the last crossing
are a subcomplex, with the differential of the smoothed diagram. -/
theorem differential_resolveIncl_true_last_diagram {R : Type*} [CommRing R] (D : PD)
    (c : D.Crossing) (hc : ∀ k, k ≤ c) (y : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c true y) =
      resolveIncl R D c true (differential R (D.resolve c true) y) :=
  ResolutionSanity.differential_resolveIncl_true_last D D.isPlanar c hc y

/-- For a planar diagram, the chains of the 1-smoothing of the first crossing are a subcomplex
on which the differential is minus the differential of the smoothed diagram: every other
crossing comes after a crossing with the 1-smoothing. -/
theorem differential_resolveIncl_true_first {R : Type*} [CommRing R] (D : PD) (hD : D.IsPlanar)
    (c : D.Crossing) (hc : ∀ k, c ≤ k) (y : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c true y) =
      -resolveIncl R D c true (differential R (D.resolve c true) y) := by
  funext T
  by_cases hT : T.state c = true
  · rw [differential_resolveIncl_apply_of_first R (isMergeSplit_of_isPlanar hD) hc y hT,
      if_pos rfl, neg_one_mul, Pi.neg_apply]
  · have hT' : T.state c = false := by
      cases h : T.state c
      · rfl
      · exact absurd h hT
    rw [differential_resolveIncl_true_apply R y hT', Pi.neg_apply, resolveIncl_apply, if_neg hT,
      neg_zero]

/-- Every diagram is planar, so in every diagram the chains of the 1-smoothing of the first
crossing are a subcomplex on which the differential is minus that of the smoothed diagram. -/
theorem differential_resolveIncl_true_first_diagram {R : Type*} [CommRing R] (D : PD)
    (c : D.Crossing) (hc : ∀ k, c ≤ k) (y : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c true y) =
      -resolveIncl R D c true (differential R (D.resolve c true) y) :=
  ResolutionSanity.differential_resolveIncl_true_first D D.isPlanar c hc y

/-- For every crossing, first, last or in between, and with no hypothesis on the diagram, the
chains of the 1-smoothing are a subcomplex: the differential of a chain of the 1-smoothing is a
chain of the 1-smoothing. -/
theorem differential_resolveIncl_true_mem_range {R : Type*} [CommRing R] (D : PD)
    (c : D.Crossing) (y : EnhancedState (D.resolve c true) → R) :
    differential R D (resolveIncl R D c true y) ∈ LinearMap.range (resolveIncl R D c true) := by
  refine (mem_range_resolveIncl R).2 fun T hT => ?_
  by_contra h
  have hT' : T.state c = false := by
    cases hc : T.state c
    · rfl
    · exact absurd hc h
  exact hT (differential_resolveIncl_true_apply R y hT')

/-! ### Two crossings, and the circle that a crossing splits off -/

/-- Smoothing two crossings one after the other gives the chains over the states with the two
given smoothings. -/
theorem mem_range_resolveIncl_comp_iff {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (e : Bool) (k : (D.resolve c e).Crossing) (e' : Bool) (f : EnhancedState D → R) :
    f ∈ LinearMap.range (resolveIncl R D c e ∘ₗ resolveIncl R (D.resolve c e) k e') ↔
      ∀ S, f S ≠ 0 → S.state c = e ∧ S.state (PD.skip c k) = e' :=
  mem_range_resolveIncl_comp

/-- The map `KhovanovB.splitOff` at a crossing `c` takes its values in the chains of the
0-smoothing of `c`. -/
theorem splitOff_mem_range_resolveIncl {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (w : D.Dart) (ℓ : Bool) (f : EnhancedState D → R) :
    splitOff R D c w ℓ f ∈ LinearMap.range (resolveIncl R D c false) := by
  refine (mem_range_resolveIncl R).2 fun S hS => ?_
  have hS' : ∑ T, f T * (if IsSplitOff D c w ℓ T S then (1 : R) else 0) ≠ 0 := hS
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
  have h : IsSplitOff D c w ℓ T S := by
    by_contra h
    exact hT (by rw [if_neg h, mul_zero])
  rw [h.2.1, Function.update_self]

/-! ### The numbering of the circles without crossings

The components without crossings of a diagram are numbered, and a smoothing that closes up two
circles at once has to say which of them comes first.  Renumbering these components is an
automorphism of the Khovanov complex, and the inclusion for the other order of the two new
circles is the inclusion after their exchange. -/

/-- The enhanced state with the labels of the components without crossings permuted by `σ`: the
`l`-th of them gets the label that the `σ l`-th one had.  The state and the labels of the circles
through crossings are kept. -/
def permLoops {E : PD} (σ : Equiv.Perm (Fin E.loops)) (x : EnhancedState E) : EnhancedState E where
  state := x.state
  label := fun C => x.label (Sum.map id σ C)

/-- Permuting the labels by `σ` and then by its inverse gives the enhanced state back. -/
theorem permLoops_symm_permLoops {E : PD} (σ : Equiv.Perm (Fin E.loops)) (x : EnhancedState E) :
    permLoops σ.symm (permLoops σ x) = x := by
  obtain ⟨s, ℓ⟩ := x
  unfold permLoops
  congr 1
  funext C
  rcases C with d | l
  · rfl
  · show ℓ (Sum.inr (σ (σ.symm l))) = ℓ (Sum.inr l)
    rw [Equiv.apply_symm_apply]

/-- Permuting the labels of the components without crossings is a bijection of the enhanced
states of a diagram. -/
theorem bijective_permLoops (E : PD) (σ : Equiv.Perm (Fin E.loops)) :
    Function.Bijective (permLoops σ : EnhancedState E → EnhancedState E) := by
  refine Function.bijective_iff_has_inverse.2 ⟨permLoops σ.symm, permLoops_symm_permLoops σ,
    fun x => ?_⟩
  simpa using permLoops_symm_permLoops σ.symm x

/-- The automorphism of the chains of a diagram that renumbers the components without crossings
by `σ`: the value of the image of a chain at an enhanced state is the value of the chain at the
enhanced state with the labels of these components permuted by `σ`. -/
def permLoopsChain (R : Type*) [CommRing R] {E : PD} (σ : Equiv.Perm (Fin E.loops)) :
    (EnhancedState E → R) ≃ₗ[R] (EnhancedState E → R) :=
  LinearEquiv.funCongrLeft R R
    ⟨permLoops σ, permLoops σ.symm, permLoops_symm_permLoops σ, fun x => by
      simpa using permLoops_symm_permLoops σ.symm x⟩

/-- Value.  The renumbering sends basis vectors to basis vectors: the basis vector of the
enhanced state with permuted labels goes to the basis vector of the enhanced state. -/
theorem permLoopsChain_single {R : Type*} [CommRing R] {E : PD} (σ : Equiv.Perm (Fin E.loops))
    (x : EnhancedState E) (r : R) :
    permLoopsChain R σ (Pi.single (permLoops σ x) r) = Pi.single x r := by
  funext z
  show (Pi.single (permLoops σ x) r : EnhancedState E → R) (permLoops σ z) = _
  by_cases h : z = x
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,
      Pi.single_eq_of_ne fun hh => h ((bijective_permLoops E σ).1 hh)]

/-- The matrix of the map of an edge of the cube does not see the numbering of the components
without crossings. -/
theorem edgeIncidence_permLoops {E : PD} (σ : Equiv.Perm (Fin E.loops)) (c : E.Crossing)
    (x y : EnhancedState E) :
    edgeIncidence mulCoeff comulCoeff E c (permLoops σ x) (permLoops σ y) =
      edgeIncidence mulCoeff comulCoeff E c x y := by
  have hl : (∀ l : Fin E.loops, y.label (E.loopCircle y.state (σ l)) =
      x.label (E.loopCircle x.state (σ l))) ↔
      ∀ l : Fin E.loops, y.label (E.loopCircle y.state l) = x.label (E.loopCircle x.state l) :=
    ⟨fun h l => by simpa using h (σ.symm l), fun h l => h (σ l)⟩
  unfold edgeIncidence
  exact if_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl hl))) rfl rfl

/-- Property (the numbering of the components without crossings is harmless).  Renumbering the
components without crossings commutes with the Khovanov differential, for every diagram and
every permutation: it is an automorphism of the complex. -/
theorem differential_permLoopsChain (R : Type*) [CommRing R] (E : PD)
    (σ : Equiv.Perm (Fin E.loops)) (f : EnhancedState E → R) :
    differential R E (permLoopsChain R σ f) = permLoopsChain R σ (differential R E f) := by
  funext y
  show ∑ x, f (permLoops σ x) * ((∑ c : E.Crossing,
      edgeSign x.state c * edgeIncidence mulCoeff comulCoeff E c x y : ℤ) : R) =
    ∑ x, f x * ((∑ c : E.Crossing,
      edgeSign x.state c * edgeIncidence mulCoeff comulCoeff E c x (permLoops σ y) : ℤ) : R)
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (bijective_permLoops E σ)) (fun x => f x *
    ((∑ c : E.Crossing,
      edgeSign x.state c * edgeIncidence mulCoeff comulCoeff E c x (permLoops σ y) : ℤ) : R))]
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ = f (permLoops σ x) * ((∑ c : E.Crossing, edgeSign x.state c *
    edgeIncidence mulCoeff comulCoeff E c (permLoops σ x) (permLoops σ y) : ℤ) : R)
  simp only [edgeIncidence_permLoops]

/-- The degree of an enhanced state does not see the numbering of the components without
crossings. -/
theorem qDegree_permLoops {E : PD} (σ : Equiv.Perm (Fin E.loops)) (x : EnhancedState E) :
    (permLoops σ x).qDegree = x.qDegree := by
  have hc : ∀ b : Bool,
      (Finset.univ.filter fun C : E.Circle x.state => x.label (Sum.map id σ C) = b).card =
        (Finset.univ.filter fun C : E.Circle x.state => x.label C = b).card := fun b =>
    Finset.card_equiv (show E.Circle x.state ≃ E.Circle x.state from
      Equiv.sumCongr (Equiv.refl _) σ) fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  show ((Finset.univ.filter fun C : E.Circle x.state => x.label (Sum.map id σ C) = false).card : ℤ)
    - ((Finset.univ.filter fun C : E.Circle x.state => x.label (Sum.map id σ C) = true).card : ℤ)
    + x.height = _
  rw [hc false, hc true]
  rfl

/-- Property.  Renumbering the components without crossings preserves the height and the degree:
a chain lies in the piece of height `i` and degree `j` exactly when its image does. -/
theorem permLoopsChain_mem_bracketPiece_iff (R : Type*) [CommRing R] (E : PD)
    (σ : Equiv.Perm (Fin E.loops)) (i j : ℤ) (f : EnhancedState E → R) :
    permLoopsChain R σ f ∈ bracketPiece R E i j ↔ f ∈ bracketPiece R E i j := by
  constructor
  · intro h x hx
    have := h (permLoops σ.symm x) (by
      show f (permLoops σ (permLoops σ.symm x)) ≠ 0
      have hx' : permLoops σ (permLoops σ.symm x) = x := by
        simpa using permLoops_symm_permLoops σ.symm x
      rwa [hx'])
    rw [qDegree_permLoops] at this
    exact this
  · intro h x hx
    have := h (permLoops σ x) hx
    rw [qDegree_permLoops] at this
    exact this

/-- Property (the numbering of the components without crossings is harmless).  Renumbering the
components without crossings of the smoothed diagram commutes with its differential and preserves
the height and the degree, so it is an automorphism of the complex of the smoothed diagram; and
the inclusion after the renumbering is the inclusion built with the renumbered restriction.  So
the inclusions for two numberings correspond under an automorphism of that complex. -/
theorem resolveIncl_permLoopsChain (R : Type*) [CommRing R] (D : PD) (c : D.Crossing) (e : Bool)
    (σ : Equiv.Perm (Fin (D.resolve c e).loops)) :
    (∀ y : EnhancedState (D.resolve c e) → R,
      differential R (D.resolve c e) (permLoopsChain R σ y) =
        permLoopsChain R σ (differential R (D.resolve c e) y)) ∧
    (∀ (y : EnhancedState (D.resolve c e) → R) (i j : ℤ),
      permLoopsChain R σ y ∈ bracketPiece R (D.resolve c e) i j ↔
        y ∈ bracketPiece R (D.resolve c e) i j) ∧
    ∀ (y : EnhancedState (D.resolve c e) → R) (S : EnhancedState D),
      resolveIncl R D c e (permLoopsChain R σ y) S =
        if S.state c = e then y (permLoops σ (S.restrict c e)) else 0 :=
  ⟨differential_permLoopsChain R _ σ,
    fun y i j => permLoopsChain_mem_bracketPiece_iff R _ σ i j y, fun _ _ => rfl⟩

/-- Property.  The inclusion of the chains of a smoothed diagram has the same range for every
numbering of the components without crossings of the smoothed diagram. -/
theorem range_resolveIncl_comp_permLoopsChain (R : Type*) [CommRing R] (D : PD) (c : D.Crossing)
    (e : Bool) (σ : Equiv.Perm (Fin (D.resolve c e).loops)) :
    LinearMap.range ((resolveIncl R D c e).comp (permLoopsChain R σ).toLinearMap) =
      LinearMap.range (resolveIncl R D c e) :=
  LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

set_option maxRecDepth 100000 in
/-- Value (the other order of the two new circles).  On the unknot diagram with one crossing,
whose 0-smoothing closes up two circles at once, the inclusion after the exchange of the two
circles sends the basis vector of a labelling to the basis vector of the enhanced state whose
circle through the dart `2` carries the label of the first circle and whose circle through the
dart `0` carries the label of the second one: it is the inclusion for the other order. -/
theorem resolveIncl_permLoopsChain_kink_false :
    ∀ (x : EnhancedState (kink.resolve (0 : Fin 1) false)) (S : EnhancedState kink),
      resolveIncl ℤ kink (0 : Fin 1) false
          (permLoopsChain ℤ (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩) (Pi.single x 1)) S =
        if S.state (0 : Fin 1) = false ∧
            S.label (kink.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) =
              x.label ((kink.resolve (0 : Fin 1) false).loopCircle x.state ⟨0, by decide⟩) ∧
            S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) =
              x.label ((kink.resolve (0 : Fin 1) false).loopCircle x.state ⟨1, by decide⟩)
        then 1 else 0 := by
  intro x S
  have hx : permLoopsChain ℤ (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩) (Pi.single x 1) =
      Pi.single (permLoops (Equiv.swap (⟨0, by decide⟩ : Fin (kink.resolve (0 : Fin 1) false).loops)
        ⟨1, by decide⟩) x) 1 := by
    have h := permLoopsChain_single (R := ℤ) (Equiv.swap (⟨0, by decide⟩ :
      Fin (kink.resolve (0 : Fin 1) false).loops) ⟨1, by decide⟩)
      (permLoops (Equiv.swap (⟨0, by decide⟩ : Fin (kink.resolve (0 : Fin 1) false).loops)
        ⟨1, by decide⟩) x) 1
    rw [← h]
    congr 2
    simpa using (permLoops_symm_permLoops (Equiv.swap (⟨0, by decide⟩ :
      Fin (kink.resolve (0 : Fin 1) false).loops) ⟨1, by decide⟩) x).symm
  rw [hx, resolveIncl_kink_false]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h2, h1⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h2, h1⟩

end ResolutionSanity

end KhovanovB

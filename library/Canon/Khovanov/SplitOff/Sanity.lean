/-
Tests for the map that labels a circle split off by a crossing.
-/
import Canon.Khovanov.SplitOff
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Resolve
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram

/-!
# Tests for `KhovanovB.splitOff`

The example is the diagram `Diagram.Example.twoCrossingUnknot` of the unknot with two crossings,
one strand passing over the other at both.  Its crossings `0` and `1` are the corners of a face
with two sides, through the darts `(0, 0)`, `(0, 1)`, `(1, 1)`, `(1, 2)`.  In the state with the
0-smoothing at the crossing `0` and the 1-smoothing at the crossing `1` these four darts form a
small circle, and there are two more circles, through the darts `(0, 2)` and `(1, 0)`; in the
state with the 1-smoothing at both crossings the small circle is merged with the circle through
`(0, 2)`.  So changing the crossing `0` from the 1-smoothing to the 0-smoothing splits off the
circle through the dart `(1, 1)`.

The tests give the values of `KhovanovB.splitOff` on this diagram for both labels, with and
without a further component that has no crossings, check that every enhanced state with the small
circle is hit exactly once, that labelling the small circle by `1` is a right inverse of the
Khovanov differential on the chains over the state `(1, 1)` while labelling it by `x` is not,
that the degrees change as they should, that chains over states with the 0-smoothing at the
crossing are sent to zero, and that on every diagram a basis vector goes to a basis vector or to
zero.  Nothing is split off where the circle named does not arise: the map
is zero at the crossing `1`, whose 0-smoothing merges two circles, and at the crossing `0` for
the dart `(1, 0)`, whose circle in the state `(0, 1)` is not the one split off.  Then comes the
contraction identity for every planar diagram with a face with two sides at its first two
crossings, and from it the right inverse once more, for the diagram with a further component
that has no crossings.
-/

namespace KhovanovB

namespace SplitOffSanity

open Diagram Diagram.Example

/-- The coefficients of the image of a basis vector: `1` at the enhanced states obtained by
splitting off the circle, `0` elsewhere. -/
theorem splitOff_single {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) (w : D.Dart)
    (ℓ : Bool) (T S : EnhancedState D) (r : R) :
    splitOff R D c w ℓ (Pi.single T r) S = if IsSplitOff D c w ℓ T S then r else 0 := by
  unfold splitOff
  rw [Matrix.vecMulLinear_apply, Matrix.single_vecMul]
  simp

/-- The coefficients of the image of a chain. -/
theorem splitOff_apply {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) (w : D.Dart)
    (ℓ : Bool) (f : EnhancedState D → R) (S : EnhancedState D) :
    splitOff R D c w ℓ f S = ∑ T, f T * if IsSplitOff D c w ℓ T S then 1 else 0 :=
  rfl

/-- An enhanced state is determined by its state and by the labels of the circles through the
darts and of the components without crossings. -/
theorem enhancedState_ext {D : PD} {S T : EnhancedState D} (h : S.state = T.state)
    (hd : ∀ d, S.label (D.dartCircle S.state d) = T.label (D.dartCircle T.state d))
    (hl : ∀ l, S.label (D.loopCircle S.state l) = T.label (D.loopCircle T.state l)) : S = T := by
  obtain ⟨s, f⟩ := S
  obtain ⟨t, g⟩ := T
  obtain rfl : s = t := h
  congr 1
  funext C
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact hd d
  · exact hl l

set_option maxRecDepth 100000 in
/-- Value.  On the unknot diagram with two crossings, `y ↦ y ⊗ 1`: the basis vector of an
enhanced state `T` over the state `(1, 1)` goes to the basis vector of the enhanced state over
the state `(0, 1)` whose small circle, through the dart `(1, 1)`, is labelled `1`, and whose two
other circles, through the darts `(0, 2)` and `(1, 0)`, are labelled as the circles of `T`
through these darts. -/
theorem splitOff_twoCrossingUnknot_one :
    ∀ T S : EnhancedState twoCrossingUnknot, T.state (0 : Fin 2) = true → T.state (1 : Fin 2) = true →
      splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) false
          (Pi.single T 1) S =
        if S.state (0 : Fin 2) = false ∧ S.state (1 : Fin 2) = true ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), (1 : ZMod 4))) = false ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((0 : Fin 2), (2 : ZMod 4))) =
              T.label (twoCrossingUnknot.dartCircle T.state ((0 : Fin 2), (2 : ZMod 4))) ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), (0 : ZMod 4))) =
              T.label (twoCrossingUnknot.dartCircle T.state ((1 : Fin 2), (0 : ZMod 4)))
        then 1 else 0 := by
  intro T S h0 h1
  refine (splitOff_single _ _ _ _ T S 1).trans ?_
  revert T S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  On the same diagram, `y ↦ y ⊗ x`: as before, with the small circle labelled `x`. -/
theorem splitOff_twoCrossingUnknot_x :
    ∀ T S : EnhancedState twoCrossingUnknot, T.state (0 : Fin 2) = true → T.state (1 : Fin 2) = true →
      splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) true
          (Pi.single T 1) S =
        if S.state (0 : Fin 2) = false ∧ S.state (1 : Fin 2) = true ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), (1 : ZMod 4))) = true ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((0 : Fin 2), (2 : ZMod 4))) =
              T.label (twoCrossingUnknot.dartCircle T.state ((0 : Fin 2), (2 : ZMod 4))) ∧
            S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), (0 : ZMod 4))) =
              T.label (twoCrossingUnknot.dartCircle T.state ((1 : Fin 2), (0 : ZMod 4)))
        then 1 else 0 := by
  intro T S h0 h1
  refine (splitOff_single _ _ _ _ T S 1).trans ?_
  revert T S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value.  The same diagram together with a circle without crossings: the added circle keeps
its label. -/
theorem splitOff_twoCrossingUnknot_loop :
    ∀ T S : EnhancedState twoCrossingUnknot.addLoop, T.state (0 : Fin 2) = true → T.state (1 : Fin 2) = true →
      splitOff ℤ twoCrossingUnknot.addLoop (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4))
          false (Pi.single T 1) S =
        if S.state (0 : Fin 2) = false ∧ S.state (1 : Fin 2) = true ∧
            S.label (twoCrossingUnknot.addLoop.dartCircle S.state
              ((1 : Fin 2), (1 : ZMod 4))) = false ∧
            S.label (twoCrossingUnknot.addLoop.dartCircle S.state
                ((0 : Fin 2), (2 : ZMod 4))) =
              T.label (twoCrossingUnknot.addLoop.dartCircle T.state
                ((0 : Fin 2), (2 : ZMod 4))) ∧
            S.label (twoCrossingUnknot.addLoop.dartCircle S.state
                ((1 : Fin 2), (0 : ZMod 4))) =
              T.label (twoCrossingUnknot.addLoop.dartCircle T.state
                ((1 : Fin 2), (0 : ZMod 4))) ∧
            S.label (twoCrossingUnknot.addLoop.loopCircle S.state (0 : Fin 1)) =
              T.label (twoCrossingUnknot.addLoop.loopCircle T.state (0 : Fin 1))
        then 1 else 0 := by
  intro T S h0 h1
  refine (splitOff_single _ _ _ _ T S 1).trans ?_
  revert T S
  decide +kernel

/-- Property.  The image of a chain is supported on the enhanced states with the 0-smoothing at
the crossing in which the circle through the chosen dart carries the chosen label. -/
theorem splitOff_apply_ne_zero {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) (w : D.Dart)
    (ℓ : Bool) (f : EnhancedState D → R) (S : EnhancedState D)
    (h : splitOff R D c w ℓ f S ≠ 0) :
    S.state c = false ∧ S.label (D.dartCircle S.state w) = ℓ := by
  rw [splitOff_apply] at h
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hTS : IsSplitOff D c w ℓ T S := by
    by_contra hno
    exact hT (by rw [if_neg hno, mul_zero])
  refine ⟨?_, hTS.2.2.2.1⟩
  rw [hTS.2.1, Function.update_self]

/-- Non-example.  A chain over states with the 0-smoothing at the crossing has no circle to
split off: it is sent to zero. -/
theorem splitOff_eq_zero_of_state {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (w : D.Dart) (ℓ : Bool) (f : EnhancedState D → R) (hf : ∀ T, f T ≠ 0 → T.state c = false) :
    splitOff R D c w ℓ f = 0 := by
  funext S
  rw [splitOff_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : f T = 0
  · rw [hT, zero_mul]
  · rw [if_neg, mul_zero]
    intro hTS
    have h1 := hf T hT
    rw [hTS.1] at h1
    exact Bool.noConfusion h1

/-- At most one enhanced state is obtained from a given enhanced state by splitting off the
circle and labelling it. -/
theorem isSplitOff_unique {D : PD} {c : D.Crossing} {w : D.Dart} {ℓ : Bool}
    {T S S' : EnhancedState D} (h : IsSplitOff D c w ℓ T S) (h' : IsSplitOff D c w ℓ T S') :
    S = S' := by
  have hs : S.state = S'.state := h.2.1.trans h'.2.1.symm
  refine enhancedState_ext hs (fun d => ?_) (fun l => ?_)
  · by_cases hd : D.dartCircle S.state d = D.dartCircle S.state w
    · have hd' : D.dartCircle S'.state d = D.dartCircle S'.state w := hs ▸ hd
      rw [hd, hd', h.2.2.2.1, h'.2.2.2.1]
    · have hd' : D.dartCircle S'.state d ≠ D.dartCircle S'.state w := hs ▸ hd
      rw [h.2.2.2.2.1 d hd, h'.2.2.2.2.1 d hd']
  · rw [h.2.2.2.2.2 l, h'.2.2.2.2.2 l]

/-- Property.  For every diagram, the map sends the basis vector of an enhanced state to zero or
to the basis vector of one enhanced state: `y ⊗ 1` and `y ⊗ x` are basis vectors when `y` is
one, and no sum of several. -/
theorem splitOff_single_eq_zero_or_single {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (w : D.Dart) (ℓ : Bool) (T : EnhancedState D) :
    splitOff R D c w ℓ (Pi.single T 1) = 0 ∨
      ∃ S, splitOff R D c w ℓ (Pi.single T 1) = Pi.single S 1 := by
  by_cases h : ∃ S, IsSplitOff D c w ℓ T S
  · obtain ⟨S, hS⟩ := h
    refine Or.inr ⟨S, ?_⟩
    funext S'
    rw [splitOff_single]
    by_cases hS' : IsSplitOff D c w ℓ T S'
    · rw [if_pos hS', isSplitOff_unique hS' hS, Pi.single_eq_same]
    · rw [if_neg hS', Pi.single_eq_of_ne]
      rintro rfl
      exact hS' hS
  · refine Or.inl ?_
    funext S
    rw [splitOff_single, if_neg fun hS => h ⟨S, hS⟩]
    rfl

set_option maxRecDepth 100000 in
/-- Non-example.  On the unknot diagram with two crossings, changing the crossing `1` from the
1-smoothing to the 0-smoothing merges two circles, in the state `(1, 1)` as in the state
`(0, 1)`: no circle is split off there, and the map at the crossing `1` sends every basis vector
to zero, whatever the dart and the label. -/
theorem splitOff_twoCrossingUnknot_merge :
    ∀ (w : Fin 2 × ZMod 4) (ℓ : Bool) (T S : EnhancedState twoCrossingUnknot),
      splitOff ℤ twoCrossingUnknot (1 : Fin 2) w ℓ (Pi.single T 1) S = 0 := by
  intro w ℓ T S
  refine (splitOff_single _ _ _ _ T S 1).trans ?_
  revert w ℓ T S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Non-example.  On the same diagram, the circle through the dart `(1, 0)` in the state `(0, 1)`
does not pass through the crossing `0`: changing the crossing `0` from the 1-smoothing to the
0-smoothing splits off the small circle and not this one, and the map at the crossing `0` for
the dart `(1, 0)` sends the basis vector of an enhanced state over the state `(1, 1)` to zero. -/
theorem splitOff_twoCrossingUnknot_other :
    ∀ (ℓ : Bool) (T S : EnhancedState twoCrossingUnknot), T.state (0 : Fin 2) = true →
      T.state (1 : Fin 2) = true →
      splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (0 : ZMod 4)) ℓ
        (Pi.single T 1) S = 0 := by
  intro ℓ T S h0 h1
  refine (splitOff_single _ _ _ _ T S 1).trans ?_
  revert ℓ T S
  decide +kernel

set_option maxRecDepth 100000 in
/-- The coefficient of `S` in the differential of `T ⊗ 1`, for the unknot diagram with two
crossings and `T` over the state `(1, 1)`, is `1` if `S` is `T` and `0` otherwise. -/
theorem incidence_splitOff_twoCrossingUnknot :
    ∀ T S : EnhancedState twoCrossingUnknot, T.state (0 : Fin 2) = true →
      T.state (1 : Fin 2) = true →
      (∑ U, (@ite ℤ (IsSplitOff twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) false T U)
          (instDecidableIsSplitOff _ _ _ _ _ _) 1 0) * incidence twoCrossingUnknot U S) =
        if S.state = T.state ∧ ∀ d, S.label (twoCrossingUnknot.dartCircle S.state d) =
            T.label (twoCrossingUnknot.dartCircle T.state d) then 1 else 0 := by
  decide +kernel

/-- Property.  On the unknot diagram with two crossings, labelling the small circle by `1` is a
right inverse of the Khovanov differential on the chains over the state `(1, 1)`: the
differential of `y ⊗ 1` is `y`.  This is what makes the chains `z + y ⊗ 1` an acyclic subcomplex
in the invariance proof for the second Reidemeister move. -/
theorem differential_splitOff_twoCrossingUnknot (y : EnhancedState twoCrossingUnknot → ℤ)
    (hy : ∀ T, y T ≠ 0 → T.state (0 : Fin 2) = true ∧ T.state (1 : Fin 2) = true) :
    differential ℤ twoCrossingUnknot
        (splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) false y) = y := by
  funext S
  have h1 : differential ℤ twoCrossingUnknot
        (splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) false y) S =
      ∑ U, (∑ T, y T * (@ite ℤ (IsSplitOff twoCrossingUnknot (0 : Fin 2)
          ((1 : Fin 2), (1 : ZMod 4)) false T U) (instDecidableIsSplitOff _ _ _ _ _ _) 1 0)) *
        incidence twoCrossingUnknot U S := rfl
  rw [h1]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single S]
  · by_cases hS : y S = 0
    · rw [hS, zero_mul]
    · rw [incidence_splitOff_twoCrossingUnknot S S (hy S hS).1 (hy S hS).2,
        if_pos ⟨rfl, fun _ => rfl⟩, mul_one]
  · intro T _ hTS
    by_cases hT : y T = 0
    · rw [hT, zero_mul]
    · rw [incidence_splitOff_twoCrossingUnknot T S (hy T hT).1 (hy T hT).2, if_neg, mul_zero]
      rintro ⟨h2, h3⟩
      exact hTS (enhancedState_ext h2 h3 (fun l => l.elim0)).symm
  · intro h
    exact absurd (Finset.mem_univ S) h

set_option maxRecDepth 100000 in
/-- Non-example.  Labelling the small circle by `x` is not a right inverse of the differential:
for the enhanced state over `(1, 1)` with both circles labelled `1`, the differential of
`y ⊗ x` is not `y`. -/
theorem differential_splitOff_x_ne :
    differential ℤ twoCrossingUnknot
        (splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) true
          (Pi.single ⟨fun _ => true, fun _ => false⟩ 1)) ≠
      Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  intro h
  have h1 := congrFun h ⟨fun _ => true, fun _ => false⟩
  rw [Pi.single_eq_same] at h1
  have h2 : (∑ U, (@ite ℤ (IsSplitOff twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) true
          ⟨fun _ => true, fun _ => false⟩ U) (instDecidableIsSplitOff _ _ _ _ _ _) 1 0) *
        incidence twoCrossingUnknot U ⟨fun _ => true, fun _ => false⟩) = 1 := by
    have h3 : (∑ U, splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) true
          (Pi.single ⟨fun _ => true, fun _ => false⟩ 1) U *
        incidence twoCrossingUnknot U ⟨fun _ => true, fun _ => false⟩) = 1 := h1
    refine Eq.trans (Finset.sum_congr rfl fun U _ => ?_) h3
    exact congrArg (fun r : ℤ => r * incidence twoCrossingUnknot U ⟨fun _ => true, fun _ => false⟩)
      (splitOff_single twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) true
        ⟨fun _ => true, fun _ => false⟩ U (1 : ℤ)).symm
  revert h2
  decide +kernel

set_option maxRecDepth 100000 in
/-- Property.  On the unknot diagram with two crossings, every enhanced state over the state
`(0, 1)` is `T ⊗ 1` or `T ⊗ x` for exactly one enhanced state `T`: the chains over `(0, 1)` are
the chains over `(1, 1)` tensored with the algebra of the small circle. -/
theorem sum_splitOff_twoCrossingUnknot :
    ∀ S : EnhancedState twoCrossingUnknot, S.state (0 : Fin 2) = false →
      S.state (1 : Fin 2) = true →
      ∑ T, (splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) false
            (Pi.single T 1) S +
          splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) true
            (Pi.single T 1) S) = 1 := by
  intro S h0 h1
  refine (Finset.sum_congr rfl fun T _ => congrArg₂ (· + ·) (splitOff_single _ _ _ _ T S 1)
    (splitOff_single _ _ _ _ T S 1)).trans ?_
  revert S
  decide +kernel

set_option maxRecDepth 100000 in
/-- On the unknot diagram with two crossings, splitting off the small circle lowers the height
by one; it keeps the degree if the circle is labelled `1` and lowers it by two if the circle is
labelled `x`. -/
theorem degree_of_isSplitOff_twoCrossingUnknot :
    ∀ (ℓ : Bool) (T S : EnhancedState twoCrossingUnknot), T.state (0 : Fin 2) = true →
      T.state (1 : Fin 2) = true →
      @IsSplitOff twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) ℓ T S →
      S.height = T.height - 1 ∧ S.qDegree = T.qDegree - if ℓ then 2 else 0 := by
  intro ℓ T S h0 h1 h
  have key : ∀ (ℓ : Bool) (T S : EnhancedState twoCrossingUnknot), T.state (0 : Fin 2) = true →
      T.state (1 : Fin 2) = true →
      (@ite ℤ (IsSplitOff twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) ℓ T S)
        (instDecidableIsSplitOff _ _ _ _ _ _) 1 0) = 1 →
      S.height = T.height - 1 ∧ S.qDegree = T.qDegree - if ℓ then 2 else 0 := by
    decide +kernel
  exact key ℓ T S h0 h1 (if_pos h)

/-- Property.  On the unknot diagram with two crossings, `y ↦ y ⊗ 1` sends the chains of height
`i` and degree `j` over the state `(1, 1)` to chains of height `i - 1` and degree `j`, and
`y ↦ y ⊗ x` sends them to chains of height `i - 1` and degree `j - 2`. -/
theorem splitOff_mem_bracketPiece_twoCrossingUnknot (i j : ℤ)
    (y : EnhancedState twoCrossingUnknot → ℤ) (hy : y ∈ bracketPiece ℤ twoCrossingUnknot i j)
    (hy' : ∀ T, y T ≠ 0 → T.state (0 : Fin 2) = true ∧ T.state (1 : Fin 2) = true) :
    splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) false y ∈
        bracketPiece ℤ twoCrossingUnknot (i - 1) j ∧
      splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) true y ∈
        bracketPiece ℤ twoCrossingUnknot (i - 1) (j - 2) := by
  have key : ∀ (ℓ : Bool) (S : EnhancedState twoCrossingUnknot),
      splitOff ℤ twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) ℓ y S ≠ 0 →
      S.height = i - 1 ∧ S.qDegree = j - if ℓ then 2 else 0 := by
    intro ℓ S hS
    have hS' : (∑ T, y T * (@ite ℤ (IsSplitOff twoCrossingUnknot (0 : Fin 2)
        ((1 : Fin 2), (1 : ZMod 4)) ℓ T S) (instDecidableIsSplitOff _ _ _ _ _ _) 1 0)) ≠ 0 := hS
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
    have hyT : y T ≠ 0 := fun h0 => hT (by rw [h0, zero_mul])
    have hTS : IsSplitOff twoCrossingUnknot (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) ℓ T S := by
      by_contra hno
      exact hT (by rw [if_neg hno, mul_zero])
    have h1 := degree_of_isSplitOff_twoCrossingUnknot ℓ T S (hy' T hyT).1 (hy' T hyT).2 hTS
    have h2 := hy T hyT
    rw [h2.1, h2.2] at h1
    exact h1
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩
  · have := key false S hS
    simpa using this
  · have := key true S hS
    simpa using this

/-- Property.  For every planar diagram with a face with two sides whose corners `b` and `a` are
the first two crossings, the strand through `a` passing over at both: on the chains over the
states with the 1-smoothing at both corners, labelling by `1` the small circle that the
0-smoothing of `b` splits off is a contraction, `d (y ⊗ 1) = y - (d y) ⊗ 1`.  This is the
identity behind the acyclic subcomplex of the second Reidemeister move. -/
theorem differential_splitOff_bigon {R : Type*} [CommRing R] (D : PD) (hD : D.IsPlanar)
    (a b : D.Dart) (hab : D.edge (D.rot a) = b) (hba : D.edge (D.rot b) = a)
    (hoa : D.isOver a = true) (hob : D.isOver b = false) (hb : (b.1 : ℕ) = 0)
    (ha : (a.1 : ℕ) = 1) (y : EnhancedState D → R)
    (hy : ∀ S, y S ≠ 0 → S.state a.1 = true ∧ S.state b.1 = true) :
    differential R D (splitOff R D b.1 a false y) =
      y - splitOff R D b.1 a false (differential R D y) := by
  have hne : a.1 ≠ b.1 := fun h => by
    have := congrArg Fin.val h
    omega
  obtain ⟨hp, hd, ht, -⟩ := structure_equations_differential (R := R) hD hab hba hoa hob hb ha
  obtain ⟨z, rfl⟩ := mem_range_sigmaChains_conj_part.2 hy
  have h1 := splitOff_conj_part (R := R) hab hba hoa hob hne z
  have h2 := ReidemeisterII.IsCubeDifferential.d_p11 hp hd z
  have h3 := splitOff_conj_part (R := R) hab hba hoa hob hne
    (differential R D ((sigmaChains R D).conj (ReidemeisterII.part R a.1 b.1 true true) z))
  rw [h1, ht.d_t, h2, h3]

/-- Property.  Every diagram is planar, so the contraction identity `d (y ⊗ 1) = y - (d y) ⊗ 1`
holds in every diagram with a face with two sides at its first two crossings. -/
theorem differential_splitOff_bigon_diagram {R : Type*} [CommRing R] (D : PD)
    (a b : D.Dart) (hab : D.edge (D.rot a) = b) (hba : D.edge (D.rot b) = a)
    (hoa : D.isOver a = true) (hob : D.isOver b = false) (hb : (b.1 : ℕ) = 0)
    (ha : (a.1 : ℕ) = 1) (y : EnhancedState D → R)
    (hy : ∀ S, y S ≠ 0 → S.state a.1 = true ∧ S.state b.1 = true) :
    differential R D (splitOff R D b.1 a false y) =
      y - splitOff R D b.1 a false (differential R D y) :=
  SplitOffSanity.differential_splitOff_bigon D D.isPlanar a b hab hba hoa hob hb ha y hy

/-- Property.  The unknot diagram with two crossings together with a circle without crossings:
the differential of `y ⊗ 1` is again `y` for the chains `y` over the state `(1, 1)`, whatever the
labels of the further circle.  This holds because `y ↦ y ⊗ 1` keeps the labels of the components
without crossings. -/
theorem differential_splitOff_twoCrossingUnknot_addLoop
    (y : EnhancedState twoCrossingUnknot.addLoop → ℤ)
    (hy : ∀ T, y T ≠ 0 → T.state (0 : Fin 2) = true ∧ T.state (1 : Fin 2) = true) :
    differential ℤ twoCrossingUnknot.addLoop
        (splitOff ℤ twoCrossingUnknot.addLoop (0 : Fin 2) ((1 : Fin 2), (1 : ZMod 4)) false y) =
      y := by
  have hd : differential ℤ twoCrossingUnknot.addLoop y = 0 := by
    funext S
    have h1 : differential ℤ twoCrossingUnknot.addLoop y S =
        ∑ U, y U * incidence twoCrossingUnknot.addLoop U S := rfl
    rw [h1]
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : y U = 0
    · rw [hU, zero_mul]
    · have h := hy U hU
      have h0 : incidence twoCrossingUnknot.addLoop U S = 0 := by
        unfold incidence cubeIncidence
        refine Finset.sum_eq_zero fun c _ => ?_
        have hc : U.state c = true := by
          have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
          rcases h2 c with rfl | rfl
          · exact h.1
          · exact h.2
        unfold edgeIncidence
        rw [if_neg, mul_zero]
        rintro ⟨h', -⟩
        rw [hc] at h'
        exact Bool.noConfusion h'
      rw [h0, mul_zero]
  have h := differential_splitOff_bigon (R := ℤ) twoCrossingUnknot.addLoop (by decide)
    (((1 : Fin 2), 1) : twoCrossingUnknot.addLoop.Dart)
    (((0 : Fin 2), 0) : twoCrossingUnknot.addLoop.Dart) (by decide) (by decide) (by decide)
    (by decide) rfl rfl y (fun S hS => ⟨(hy S hS).2, (hy S hS).1⟩)
  exact h.trans (by rw [hd, map_zero, sub_zero])

/-! ### A circle through one crossing -/

set_option maxRecDepth 100000 in
/-- Value (the dart lies at the crossing itself).  On the unknot diagram with one crossing the
0-smoothing splits the circle into two, and the dart `(0, 0)` names one of them: the basis vector
of an enhanced state `T` over the state `1` goes to the basis vector of the enhanced state over
the state `0` whose circle through the dart `(0, 0)` is labelled `ℓ` and whose other circle,
through the dart `(0, 2)`, carries the label of the circle of `T`. -/
theorem splitOff_kink :
    ∀ (ℓ : Bool) (T S : EnhancedState kink), T.state (0 : Fin 1) = true →
      splitOff ℤ kink (0 : Fin 1) ((0 : Fin 1), (0 : ZMod 4)) ℓ (Pi.single T 1) S =
        if S.state (0 : Fin 1) = false ∧
            S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = ℓ ∧
            S.label (kink.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) =
              T.label (kink.dartCircle T.state ((0 : Fin 1), (0 : ZMod 4)))
        then 1 else 0 := by
  intro ℓ T S h0
  refine (splitOff_single _ _ _ _ T S 1).trans ?_
  revert ℓ T S
  decide +kernel

end SplitOffSanity

end KhovanovB

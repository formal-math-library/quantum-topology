/-
Tests for the linking numbers of an oriented link diagram.
-/
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Cable
import Canon.Diagram.Linking
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Witnesses.ThreeComponent
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.CableLinking
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.ReshetikhinTuraev.LinkingMatrix
import Mathlib.LinearAlgebra.Matrix.Symmetric

namespace Diagram

namespace PD

namespace LinkingSanity

open Example

open scoped Manifold

/-! ### Oriented diagrams used below -/

/-- An orientation of the Hopf diagram with its second crossing changed. -/
def unlinkedOrientation : (hopf.crossingChange (1 : Fin 2)).Orientation :=
  ⟨outOf fun c => if c.1 = 0 then 1 else 3, by decide, by decide, fun i => i.elim0⟩

/-- An orientation of the standard diagram of the Whitehead link. -/
def whiteheadOrientation : whitehead.Orientation :=
  ⟨outOf fun c => if c.1 < 3 then 2 else 1, by decide, by decide, fun i => i.elim0⟩

/-! ### Values -/

/-- In the standard Hopf diagram each component passes over the other exactly once. -/
theorem overComponent_hopf :
    hopf.overComponent (0 : Fin 2) = hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) ∧
      hopf.underComponent (0 : Fin 2) = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ∧
      hopf.overComponent (1 : Fin 2) = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ∧
      hopf.underComponent (1 : Fin 2) = hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by
  decide

/-- The two components of the Hopf link have linking number `1` when both crossings are positive,
whichever of the two is taken first. -/
theorem linking_hopf :
    hopf.linking hopfOrientation (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))
        (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) = 1 ∧
      hopf.linking hopfOrientation (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))
        (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 1 := by
  decide

/-- Reversing one component of the Hopf link turns the linking number into `-1`. -/
theorem linking_hopf_neg :
    hopf.linking hopfOrientationNeg (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))
        (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) = -1 ∧
      hopf.linking hopfOrientationNeg (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))
        (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = -1 := by
  decide

/-- Neither component of the standard Hopf diagram crosses itself: its self-linking numbers in
the blackboard framing vanish. -/
theorem linking_hopf_self (a : hopf.Component) : hopf.linking hopfOrientation a a = 0 := by
  revert a; decide

/-- When one circle lies over the other at both crossings the two are not linked: the signs of
the two crossings cancel, and the circle underneath passes over the other nowhere. -/
theorem linking_unlinked (a b : (hopf.crossingChange (1 : Fin 2)).Component) :
    (hopf.crossingChange (1 : Fin 2)).linking unlinkedOrientation a b = 0 := by
  revert a b; decide

/-- The two components of the Whitehead link have linking number `0`: each passes over the other
at one positive and at one negative crossing. -/
theorem linking_whitehead :
    whitehead.linking whiteheadOrientation (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4))) = 0 ∧
      whitehead.linking whiteheadOrientation (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4))) = 0 := by
  decide

/-- In the standard diagram of the Whitehead link one component crosses itself once, at a
negative crossing, and the other component does not cross itself: the self-linking numbers in the
blackboard framing are `-1` and `0`. -/
theorem linking_whitehead_self :
    whitehead.linking whiteheadOrientation (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4))) = -1 ∧
      whitehead.linking whiteheadOrientation (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4))) = 0 := by
  decide

/-- The self-linking number of the unknot diagram with one positive crossing is `1`, and with one
negative crossing `-1`. -/
theorem linking_kink :
    kink.linking kinkOrientation (kink.componentOf ((0 : Fin 1), (0 : ZMod 4)))
        (kink.componentOf ((0 : Fin 1), (0 : ZMod 4))) = 1 ∧
      kinkNeg.linking kinkNegOrientation (kinkNeg.componentOf ((0 : Fin 1), (0 : ZMod 4)))
        (kinkNeg.componentOf ((0 : Fin 1), (0 : ZMod 4))) = -1 := by
  decide

/-- The self-linking number of the standard diagram of the left-handed trefoil is `-3`, that of
the right-handed trefoil is `3`, and that of the standard diagram of the figure-eight knot
is `0`. -/
theorem linking_knots :
    trefoilLeft.linking trefoilLeftOrientation
        (trefoilLeft.componentOf ((0 : Fin 3), (0 : ZMod 4)))
        (trefoilLeft.componentOf ((0 : Fin 3), (0 : ZMod 4))) = -3 ∧
      trefoilRight.linking trefoilRightOrientation
        (trefoilRight.componentOf ((0 : Fin 3), (0 : ZMod 4)))
        (trefoilRight.componentOf ((0 : Fin 3), (0 : ZMod 4))) = 3 ∧
      figureEight.linking figureEightOrientation
        (figureEight.componentOf ((0 : Fin 4), (0 : ZMod 4)))
        (figureEight.componentOf ((0 : Fin 4), (0 : ZMod 4))) = 0 := by
  decide

/-- The linking matrix of the standard Hopf diagram with two positive crossings has zero
diagonal and both other entries `1`. -/
theorem linkingMatrix_hopf :
    (∀ a, hopf.linkingMatrix hopfOrientation a a = 0) ∧
      hopf.linkingMatrix hopfOrientation (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))
        (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) = 1 ∧
      hopf.linkingMatrix hopfOrientation (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))
        (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 1 := by
  decide

/-- The linking matrix of the unknot diagram with one positive crossing is the matrix `(1)`, and
that of the standard diagram of the left-handed trefoil is `(-3)`: the diagonal holds the
framing. -/
theorem linkingMatrix_knots :
    (∀ a, kink.linkingMatrix kinkOrientation a a = 1) ∧
      ∀ a, trefoilLeft.linkingMatrix trefoilLeftOrientation a a = -3 := by
  decide

/-- The linking matrix of the standard diagram of the Whitehead link has the entries `-1` and `0`
on the diagonal and `0` elsewhere. -/
theorem linkingMatrix_whitehead :
    whitehead.linkingMatrix whiteheadOrientation
        (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4))) = -1 ∧
      whitehead.linkingMatrix whiteheadOrientation
        (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4))) = 0 ∧
      whitehead.linkingMatrix whiteheadOrientation
        (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4))) = 0 ∧
      whitehead.linkingMatrix whiteheadOrientation
        (whitehead.componentOf ((0 : Fin 5), (1 : ZMod 4)))
        (whitehead.componentOf ((0 : Fin 5), (0 : ZMod 4))) = 0 := by
  decide

/-- In the diagram `threeComponent` the first two components have linking number `2`, all four
crossings between them being positive; the first and the third have linking number `0`, the
third passing over the first at one positive and one negative crossing; and the second and the
third, which do not meet, have linking number `0`. -/
theorem linking_threeComponent :
    threeComponent.linking threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4))) = 2 ∧
      threeComponent.linking threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4))) = 0 ∧
      threeComponent.linking threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4)))
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4))) = 0 := by
  decide +kernel

/-- The linking matrix of the diagram `threeComponent`, whose components have the writhes `6`,
`0` and `-1`, is the symmetric matrix with rows `6 2 0`, `2 0 0` and `0 0 -1`: the first row. -/
theorem linkingMatrix_threeComponent_first :
    threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4))) = 6 ∧
      threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4))) = 2 ∧
      threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4))) = 0 := by
  decide +kernel

/-- The second row, `2 0 0`, of the linking matrix of the diagram `threeComponent`. -/
theorem linkingMatrix_threeComponent_second :
    threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4)))
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4))) = 2 ∧
      threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4)))
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4))) = 0 ∧
      threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4)))
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4))) = 0 := by
  decide +kernel

/-- The third row, `0 0 -1`, of the linking matrix of the diagram `threeComponent`. -/
theorem linkingMatrix_threeComponent_third :
    threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((0 : Fin 15), (0 : ZMod 4))) = 0 ∧
      threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((0 : Fin 15), (1 : ZMod 4))) = 0 ∧
      threeComponent.linkingMatrix threeComponentOrientation
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4)))
        (threeComponent.componentOf ((14 : Fin 15), (0 : ZMod 4))) = -1 := by
  decide +kernel

/-- The diagonal entry is the framing that the diagram gives to the component, not an invariant
of the knot: three diagrams of the unknot, the round circle, the one with a negative curl and the
one with two crossings, have the matrices `(0)`, `(-1)` and `(0)`. -/
theorem linkingMatrix_unknots :
    (∀ a, (unlink 1).linkingMatrix (unlinkOrientation 1 fun _ => true) a a = 0) ∧
      (∀ a, kinkNeg.linkingMatrix kinkNegOrientation a a = -1) ∧
      ∀ a, twoCrossingUnknot.linkingMatrix twoCrossingUnknotOrientation a a = 0 := by
  decide

/-! ### The two strands at a crossing -/

/-- The over strand at a crossing consists of the two darts labelled as overcrossing. -/
theorem componentOf_of_isOver (D : PD) (d : D.Dart) (h : D.isOver d = true) :
    D.componentOf d = D.overComponent d.1 := by
  obtain ⟨c, i⟩ := d
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h02 : D.componentOf (c, 2) = D.componentOf (c, 0) := D.componentOf_opp (c, 0)
  have h13 : D.componentOf (c, 3) = D.componentOf (c, 1) := D.componentOf_opp (c, 1)
  rw [isOver_eq] at h
  unfold overComponent
  cases hb : D.oddOver c <;> rw [hb] at h <;> rcases h4 i with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd h (by decide)
    | exact h02
    | exact h13
    | rfl

/-- The under strand at a crossing consists of the two darts labelled as undercrossing. -/
theorem componentOf_of_not_isOver (D : PD) (d : D.Dart) (h : D.isOver d = false) :
    D.componentOf d = D.underComponent d.1 := by
  obtain ⟨c, i⟩ := d
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h02 : D.componentOf (c, 2) = D.componentOf (c, 0) := D.componentOf_opp (c, 0)
  have h13 : D.componentOf (c, 3) = D.componentOf (c, 1) := D.componentOf_opp (c, 1)
  rw [isOver_eq] at h
  unfold underComponent
  cases hb : D.oddOver c <;> rw [hb] at h <;> rcases h4 i with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd h (by decide)
    | exact h02
    | exact h13
    | rfl

/-- In the mirror image the strand that passed under at a crossing passes over. -/
theorem overComponent_mirror (D : PD) (c : D.Crossing) :
    D.mirror.overComponent c = D.underComponent c := by
  have h : D.mirror.oddOver c = !D.oddOver c := rfl
  unfold overComponent underComponent
  rw [h]
  cases D.oddOver c <;> rfl

/-- In the mirror image the strand that passed over at a crossing passes under. -/
theorem underComponent_mirror (D : PD) (c : D.Crossing) :
    D.mirror.underComponent c = D.overComponent c := by
  have h : D.mirror.oddOver c = !D.oddOver c := rfl
  unfold overComponent underComponent
  rw [h]
  cases D.oddOver c <;> rfl

/-! ### General properties of the linking numbers -/

/-- Each crossing is counted in exactly one linking number: the linking numbers of all ordered
pairs of components, self-linking numbers included, add up to the writhe. -/
theorem sum_linking (D : PD) (o : D.Orientation) : ∑ a, ∑ b, D.linking o a b = D.writhe o := by
  unfold linking writhe
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [ite_and]

/-- For a diagram with one component the self-linking number in the blackboard framing is the
writhe of the diagram. -/
theorem linking_self_eq_writhe (D : PD) (o : D.Orientation) (h : Fintype.card D.Component = 1)
    (a : D.Component) : D.linking o a a = D.writhe o := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
  have hu : (Finset.univ : Finset D.Component) = {a} := by
    ext y
    simp [hx y, hx a]
  rw [← sum_linking, hu, Finset.sum_singleton, Finset.sum_singleton]

/-- The linking number as a sum over all crossings. -/
theorem linking_eq_sum (D : PD) (o : D.Orientation) (a b : D.Component) :
    D.linking o a b =
      ∑ c, if D.overComponent c = a ∧ D.underComponent c = b then D.sign o c else 0 := by
  unfold linking
  rw [Finset.sum_filter]

/-- The crossings counted in the linking number of `a` and `b` are those at which a dart labelled
as overcrossing lies on `a` and a dart labelled as undercrossing lies on `b`. -/
theorem linking_eq_sum_isOver (D : PD) (o : D.Orientation) (a b : D.Component) :
    D.linking o a b =
      ∑ c : D.Crossing,
        if (∃ i : ZMod 4, D.isOver (c, i) = true ∧ D.componentOf (c, i) = a) ∧
            ∃ i : ZMod 4, D.isOver (c, i) = false ∧ D.componentOf (c, i) = b
          then D.sign o c else 0 := by
  rw [linking_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hb : ∀ x y : Bool, y = !x → x = !y := by decide
  have h0 : D.isOver (c, 0) = !D.isOver (c, 1) := hb _ _ (by simpa using D.isOver_rot c 0)
  have hov : ∃ i : ZMod 4, D.isOver (c, i) = true ∧ D.componentOf (c, i) = D.overComponent c := by
    unfold overComponent oddOver
    cases h : D.isOver (c, 1)
    · exact ⟨0, by rw [h0, h]; rfl, rfl⟩
    · exact ⟨1, h, rfl⟩
  have hun : ∃ i : ZMod 4, D.isOver (c, i) = false ∧
      D.componentOf (c, i) = D.underComponent c := by
    unfold underComponent oddOver
    cases h : D.isOver (c, 1)
    · exact ⟨1, h, rfl⟩
    · exact ⟨0, by rw [h0, h]; rfl, rfl⟩
  have hiff : (D.overComponent c = a ∧ D.underComponent c = b) ↔
      ((∃ i : ZMod 4, D.isOver (c, i) = true ∧ D.componentOf (c, i) = a) ∧
        ∃ i : ZMod 4, D.isOver (c, i) = false ∧ D.componentOf (c, i) = b) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨hov, hun⟩
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
      exact ⟨(componentOf_of_isOver D (c, i) hi).symm,
        (componentOf_of_not_isOver D (c, j) hj).symm⟩
  exact if_congr hiff rfl rfl

/-- The linking numbers of the mirror image: the roles of the two components are exchanged and
the sign changes. -/
theorem linking_mirror (D : PD) (o : D.Orientation) (a b : D.Component) :
    D.mirror.linking ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ a b = -D.linking o b a := by
  refine (linking_eq_sum D.mirror _ a b).trans ?_
  rw [linking_eq_sum D o b a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hiff : (D.mirror.overComponent c = a ∧ D.mirror.underComponent c = b) ↔
      (D.overComponent c = b ∧ D.underComponent c = a) :=
    ⟨fun h => ⟨(underComponent_mirror D c).symm.trans h.2,
      (overComponent_mirror D c).symm.trans h.1⟩,
    fun h => ⟨(overComponent_mirror D c).trans h.2, (underComponent_mirror D c).trans h.1⟩⟩
  split_ifs with h1 h2 h2
  · exact D.mirror_sign o _ rfl c
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · exact neg_zero.symm

/-- For two different components, the two linking numbers add up to the sum of the local writhes
of all crossings between them. -/
theorem linking_add_linking (D : PD) (o : D.Orientation) {a b : D.Component} (h : a ≠ b) :
    D.linking o a b + D.linking o b a =
      ∑ c ∈ Finset.univ.filter fun c => (D.overComponent c = a ∧ D.underComponent c = b) ∨
        (D.overComponent c = b ∧ D.underComponent c = a), D.sign o c := by
  unfold linking
  rw [Finset.filter_or, Finset.sum_union]
  rw [Finset.disjoint_filter]
  rintro c - ⟨h1, -⟩ ⟨h2, -⟩
  exact h (h1.symm.trans h2)

/-! ### Crossing changes -/

/-- A crossing change exchanges the two strands at the changed crossing and keeps the strands at
the other crossings. -/
theorem overComponent_crossingChange (D : PD) (c c' : D.Crossing) :
    (D.crossingChange c).overComponent c' =
        (if c' = c then D.underComponent c' else D.overComponent c') ∧
      (D.crossingChange c).underComponent c' =
        (if c' = c then D.overComponent c' else D.underComponent c') := by
  have h : (D.crossingChange c).oddOver c' = if c' = c then !D.oddOver c' else D.oddOver c' := rfl
  unfold overComponent underComponent
  rw [h]
  by_cases hc : c' = c
  · rw [if_pos hc, if_pos hc, if_pos hc]
    cases D.oddOver c' <;> exact ⟨rfl, rfl⟩
  · rw [if_neg hc, if_neg hc, if_neg hc]
    exact ⟨rfl, rfl⟩

/-- The effect of a crossing change on the linking numbers: the changed crossing, of local writhe
`w`, leaves the count of the pair (over component, under component) and enters the count of the
opposite pair with the local writhe `-w`. -/
theorem linking_crossingChange (D : PD) (o : D.Orientation) (c : D.Crossing)
    (a b : D.Component) :
    (D.crossingChange c).linking (o.crossingChange c) a b =
      D.linking o a b -
        (if D.overComponent c = a ∧ D.underComponent c = b then D.sign o c else 0) -
        (if D.overComponent c = b ∧ D.underComponent c = a then D.sign o c else 0) := by
  have hsum : ∀ (f g : D.Crossing → ℤ) (K : ℤ), (∀ c', c' ≠ c → f c' = g c') → f c = g c - K →
      ∑ c', f c' = ∑ c', g c' - K := by
    intro f g K h1 h2
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ c),
      ← Finset.add_sum_erase _ g (Finset.mem_univ c), h2,
      Finset.sum_congr rfl fun c' hc' => h1 c' (Finset.ne_of_mem_erase hc')]
    ring
  have hite : ∀ {P Q : Prop} (dP : Decidable P) (dQ : Decidable Q) (x y : ℤ), (P ↔ Q) → x = y →
      @ite ℤ P dP x 0 = @ite ℤ Q dQ y 0 := by
    intro P Q dP dQ x y h hxy
    subst hxy
    by_cases hP : P
    · rw [if_pos hP, if_pos (h.1 hP)]
    · rw [if_neg hP, if_neg fun hQ => hP (h.2 hQ)]
  refine (linking_eq_sum (D.crossingChange c) _ a b).trans ?_
  rw [linking_eq_sum D o a b, sub_sub]
  refine hsum _ _ _ (fun c' hc => ?_) ?_
  · have ho : (D.crossingChange c).overComponent c' = D.overComponent c' := by
      rw [(overComponent_crossingChange D c c').1, if_neg hc]
    have hu : (D.crossingChange c).underComponent c' = D.underComponent c' := by
      rw [(overComponent_crossingChange D c c').2, if_neg hc]
    exact hite _ _ _ _ ⟨fun h => ⟨ho.symm.trans h.1, hu.symm.trans h.2⟩,
      fun h => ⟨ho.trans h.1, hu.trans h.2⟩⟩ (sign_crossingChange_of_ne D o hc)
  · have ho : (D.crossingChange c).overComponent c = D.underComponent c := by
      rw [(overComponent_crossingChange D c c).1, if_pos rfl]
    have hu : (D.crossingChange c).underComponent c = D.overComponent c := by
      rw [(overComponent_crossingChange D c c).2, if_pos rfl]
    refine (hite _ (instDecidableAnd (p := D.overComponent c = b) (q := D.underComponent c = a))
      _ _ ⟨fun h => ⟨hu.symm.trans h.2, ho.symm.trans h.1⟩,
        fun h => ⟨ho.trans h.2, hu.trans h.1⟩⟩ (sign_crossingChange_self D o c)).trans ?_
    split_ifs <;> ring

/-- Changing a crossing between two different components lowers their linking number by the local
writhe of the crossing, whichever of the two is taken as the one passing over. -/
theorem linking_crossingChange_of_ne (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.overComponent c ≠ D.underComponent c) :
    (D.crossingChange c).linking (o.crossingChange c) (D.overComponent c) (D.underComponent c) =
        D.linking o (D.overComponent c) (D.underComponent c) - D.sign o c ∧
      (D.crossingChange c).linking (o.crossingChange c) (D.underComponent c) (D.overComponent c) =
        D.linking o (D.underComponent c) (D.overComponent c) - D.sign o c := by
  constructor
  · rw [linking_crossingChange, if_pos ⟨rfl, rfl⟩, if_neg fun h' => h h'.2.symm, sub_zero]
  · rw [linking_crossingChange, if_neg fun h' => h h'.1, if_pos ⟨rfl, rfl⟩, sub_zero]

/-- Changing a crossing of a component with itself lowers its entry on the diagonal of the linking
matrix, the blackboard framing, by twice the local writhe of the crossing. -/
theorem linkingMatrix_crossingChange_self (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.overComponent c = D.underComponent c) :
    (D.crossingChange c).linkingMatrix (o.crossingChange c) (D.overComponent c)
        (D.overComponent c) =
      D.linkingMatrix o (D.overComponent c) (D.overComponent c) - 2 * D.sign o c := by
  refine (linking_crossingChange D o c _ _).trans ?_
  rw [if_pos ⟨rfl, h.symm⟩]
  exact (sub_sub _ _ _).trans (congrArg _ (two_mul _).symm)

/-! ### Symmetry -/

/-- The linking number of two components does not depend on their order: the crossings at which
the first passes over the second have the same signed count as the crossings at which the second
passes over the first.  The proof uses that the diagram lies in the plane, which is part of the
code. -/
theorem linking_symm (D : PD) (o : D.Orientation) (a b : D.Component) :
    D.linking o a b = D.linking o b a := by
  unfold linking overComponent underComponent
  exact D.isPlanar.sum_sign_comm o (fun d => D.componentOf d = a) (fun d => D.componentOf d = b)
    (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])
    (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])

/-- The linking number of two different components is half the sum of the local writhes of all
the crossings between them. -/
theorem two_mul_linking (D : PD) (o : D.Orientation) {a b : D.Component} (h : a ≠ b) :
    2 * D.linking o a b =
      ∑ c ∈ Finset.univ.filter fun c => (D.overComponent c = a ∧ D.underComponent c = b) ∨
        (D.overComponent c = b ∧ D.underComponent c = a), D.sign o c := by
  rw [← linking_add_linking D o h, ← linking_symm D o a b, two_mul]

/-- The linking matrix of a diagram is symmetric. -/
theorem linkingMatrix_isSymm (D : PD) (o : D.Orientation) : (D.linkingMatrix o).IsSymm :=
  Matrix.IsSymm.ext fun a b => linking_symm D o a b

/-- The entries of the linking matrix are the linking numbers of two components and, on the
diagonal, the self-linking numbers in the blackboard framing. -/
theorem linkingMatrix_eq_linking (D : PD) (o : D.Orientation) (a b : D.Component) :
    D.linkingMatrix o a b = D.linking o a b :=
  linking_symm D o b a

/-! ### Diagrams of links in space -/

/-- The two strands at a crossing are the strands through its darts `0` and `1`, in some order. -/
theorem over_under_iff (P : PD) (c : P.Crossing) (a b : P.Component) :
    ((P.overComponent c = a ∧ P.underComponent c = b) ∨
        (P.overComponent c = b ∧ P.underComponent c = a)) ↔
      ((P.componentOf (c, 0) = a ∧ P.componentOf (c, 1) = b) ∨
        (P.componentOf (c, 0) = b ∧ P.componentOf (c, 1) = a)) := by
  unfold overComponent underComponent
  cases P.oddOver c
  · exact Iff.rfl
  · exact Or.comm.trans (or_congr and_comm and_comm)

/-- **The linking number read off a diagram is the linking number of the link.** Let the code
`P` be placed on the plane diagram `D`, the vertical projection of the link `L` in `ℝ³`.  If two
darts sit on two different curves of `D`, the linking number of their components in the code is
the Gauss linking number of the two corresponding components of `L`. -/
theorem linking_eq_linkingNumber_of_isMarking {k : ℕ} {P : PD} {o : P.Orientation}
    {D : PlaneDiagram k} {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsProjectionOf L)
    {d d' : P.Dart} (h : comp d ≠ comp d') :
    P.linking o (P.componentOf d) (P.componentOf d') = L.linkingNumber (comp d) (comp d') := by
  classical
  have hcomp : ∀ x y : P.Dart, P.componentOf x = P.componentOf y ↔ comp x = comp y := fun x y =>
    ⟨fun hc => hm.comp_eq_of_rel (Quotient.exact (Sum.inl_injective hc)),
      fun hc => congrArg Sum.inl (Quotient.sound (hm.rel_of_comp_eq hc))⟩
  rw [← hm.sum_sign_over_eq hD h]
  unfold linking overComponent underComponent
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [hcomp, hcomp]

/-- A component without crossings has linking number zero with every component. -/
theorem linking_loopComponent (D : PD) (o : D.Orientation) (l : Fin D.loops) (a : D.Component) :
    D.linking o (D.loopComponent l) a = 0 ∧ D.linking o a (D.loopComponent l) = 0 := by
  unfold linking
  constructor
  · refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_filter] at hc
    exact absurd hc.2.1 (D.componentOf_ne_loopComponent _ l)
  · refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_filter] at hc
    exact absurd hc.2.2 (D.componentOf_ne_loopComponent _ l)

/-- **The linking numbers of a diagram of a link are the linking numbers of the link.** If an
oriented code is a diagram of a link in `ℝ³`, its components correspond to the components of the
link in such a way that the linking number of two different components, read off the code, is the
Gauss linking number of the two components of the link. -/
theorem exists_equiv_linking_eq_linkingNumber {k : ℕ} {P : PD} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : P.IsDiagramOf o L) :
    ∃ e : P.Component ≃ Fin k, ∀ a b, a ≠ b → P.linking o a b = L.linkingNumber (e a) (e b) := by
  obtain ⟨D, ⟨comp, par, hm⟩, L', hiso, hD⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  -- the components without crossings go to curves without crossings
  have hloop : ∀ l t, D (e (P.loopComponent l)) t ∉ D.crossings := by
    intro l t ht
    obtain ⟨d, hd⟩ := hm.exists_comp_eq ht
    exact P.componentOf_ne_loopComponent d l (e.injective ((he d).trans hd))
  refine ⟨e, fun a b hab => ?_⟩
  have hne : e a ≠ e b := fun hc => hab (e.injective hc)
  rw [hiso.linkingNumber_eq]
  -- a curve without crossings has linking number zero with every other curve
  have hzero : ∀ i j : Fin k, i ≠ j →
      ((∀ t, D i t ∉ D.crossings) ∨ ∀ t, D j t ∉ D.crossings) → L'.linkingNumber i j = 0 := by
    intro i j hij hno
    have h2 := hD.two_mul_linkingNumber_eq hij
    have hempty : D.crossings ∩ (Set.range (D i) ∩ Set.range (D j)) = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, ⟨s, rfl⟩, ⟨t, ht⟩⟩
      rcases hno with hno | hno
      · exact hno s hp
      · exact hno t (ht ▸ hp)
    rw [hempty, finsum_mem_empty] at h2
    omega
  rcases P.exists_eq_componentOf_or_loopComponent a with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · rcases P.exists_eq_componentOf_or_loopComponent b with ⟨d', rfl⟩ | ⟨l', rfl⟩
    · rw [he, he] at hne ⊢
      exact linking_eq_linkingNumber_of_isMarking hm hD hne
    · rw [(linking_loopComponent P o l' _).2, hzero _ _ hne (Or.inr (hloop l'))]
  · rw [(linking_loopComponent P o l _).1, hzero _ _ hne (Or.inl (hloop l))]

/-- The same in the 3-sphere: if an oriented code is a diagram of a link in the 3-sphere, its
components correspond to the components of the link in such a way that the linking number of two
different components, read off the code, is their linking number in the 3-sphere. -/
theorem exists_equiv_linking_eq_sphereLinkingNumber {k : ℕ} {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) :
    ∃ e : P.Component ≃ Fin k, ∀ a b, a ≠ b →
      P.linking o a b = K.sphereLinkingNumber (e a) (e b) := by
  obtain ⟨L, hK, hL⟩ := h
  obtain ⟨e, he⟩ := exists_equiv_linking_eq_linkingNumber hL
  refine ⟨e, fun a b hab => ?_⟩
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hK]
  exact he a b hab

/-- **The linking matrix of a diagram is the linking matrix of the link with the blackboard
framing.** If an oriented code is a diagram of a link in the 3-sphere, its components correspond
to the components of the link in such a way that the linking matrix of the code is the linking
matrix of the link whose components are framed by their writhes in the code. -/
theorem exists_equiv_linkingMatrix_eq {k : ℕ} {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) :
    ∃ e : P.Component ≃ Fin k, ∀ a b, P.linkingMatrix o a b =
      K.linkingMatrix (fun i => P.linking o (e.symm i) (e.symm i)) (e a) (e b) := by
  obtain ⟨L, hK, hL⟩ := h
  obtain ⟨e, he⟩ := exists_equiv_linking_eq_linkingNumber hL
  refine ⟨e, fun a b => ?_⟩
  change P.linking o b a = if e a = e b then P.linking o (e.symm (e a)) (e.symm (e a))
    else K.sphereLinkingNumber (e a) (e b)
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, e.symm_apply_apply]
  · rw [if_neg fun hc => hab (e.injective hc),
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hK, Knot.Link.linkingNumber_symm]
    exact he b a (Ne.symm hab)

/-- Every diagram of the Hopf link `Knot.hopfLink` has linking number `-1` between its two
components, whichever diagram is taken. -/
theorem linking_of_isDiagramOf_hopfLink {P : PD} {o : P.Orientation}
    (h : P.IsDiagramOf o Knot.hopfLink) {a b : P.Component} (hab : a ≠ b) :
    P.linking o a b = -1 := by
  obtain ⟨e, he⟩ := exists_equiv_linking_eq_linkingNumber h
  rw [he a b hab, Knot.Link.linkingNumber_hopfLink fun hc => hab (e.injective hc)]

/-- In every diagram of an unlink, two different components have linking number `0`. -/
theorem linking_of_isDiagramOf_unlink {n : ℕ} {P : PD} {o : P.Orientation}
    (h : P.IsDiagramOf o (Knot.unlink n)) {a b : P.Component} (hab : a ≠ b) :
    P.linking o a b = 0 := by
  obtain ⟨e, he⟩ := exists_equiv_linking_eq_linkingNumber h
  rw [he a b hab, Knot.Link.linkingNumber_unlink]

/-! ### Closed braids -/

/-- On the closed braid diagrams of the words `σ₀`, `σ₀²`, `σ₀⁻²`, `σ₀³` and `σ₀⁴` on two strands,
with the strands directed down the braid, the linking matrix of the diagram is the linking matrix
read off the braid word: the component of the closure through the position `a` is the component
of the diagram through the dart above the first crossing at that position. -/
theorem linkingMatrix_closureDiagram_two :
    ∀ w ∈ ([[(0, true)], [(0, true), (0, true)], [(0, false), (0, false)],
        [(0, true), (0, true), (0, true)], [(0, true), (0, true), (0, true), (0, true)]] :
        List (List (Fin (2 - 1) × Bool))),
      ∀ (h : 0 < w.length) (a b : Fin 2),
        (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w)
            ((Braid.closureDiagram w).componentOf (⟨0, h⟩, Braid.dartAt w ⟨0, h⟩ a false))
            ((Braid.closureDiagram w).componentOf (⟨0, h⟩, Braid.dartAt w ⟨0, h⟩ b false)) =
          ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w a)
            (ReshetikhinTuraev.Component.mk w b) := by
  decide

/-- The same on three strands, for the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` of the Borromean rings and
for the word `σ₀ σ₁ σ₁`, whose closure has a component with a crossing with itself. -/
theorem linkingMatrix_closureDiagram_three :
    ∀ w ∈ ([[(0, true), (1, false), (0, true), (1, false), (0, true), (1, false)],
        [(0, true), (1, true), (1, true)]] : List (List (Fin (3 - 1) × Bool))),
      ∀ (h : 1 < w.length) (a b : Fin 3),
        (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w)
            ((Braid.closureDiagram w).componentOf
              (if a = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩,
                Braid.dartAt w (if a = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩)
                  a false))
            ((Braid.closureDiagram w).componentOf
              (if b = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩,
                Braid.dartAt w (if b = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩)
                  b false)) =
          ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w a)
            (ReshetikhinTuraev.Component.mk w b) := by
  decide

/-- The linking matrix of the closed braid diagram of `σ₀ σ₁ σ₁` on three strands: the component
through the first two positions has one positive crossing with itself and framing `1`, and its
linking number with the third strand is `1`. -/
theorem linkingMatrix_closureDiagram_values :
    (Braid.closureDiagram ([(0, true), (1, true), (1, true)] :
        List (Fin (3 - 1) × Bool))).linkingMatrix (Braid.closureOrientation _)
        (componentOf _ ((0 : Fin 3), (2 : ZMod 4))) (componentOf _ ((0 : Fin 3), (2 : ZMod 4))) =
        1 ∧
      (Braid.closureDiagram ([(0, true), (1, true), (1, true)] :
        List (Fin (3 - 1) × Bool))).linkingMatrix (Braid.closureOrientation _)
        (componentOf _ ((0 : Fin 3), (2 : ZMod 4))) (componentOf _ ((1 : Fin 3), (1 : ZMod 4))) =
        1 := by
  decide

/-- In the closed braid diagram of `σ₀ σ₁ σ₁` on three strands the third strand, which meets the
other component at two crossings and itself at none, is a component of framing `0`. -/
theorem linkingMatrix_closureDiagram_third :
    (Braid.closureDiagram ([(0, true), (1, true), (1, true)] :
        List (Fin (3 - 1) × Bool))).linkingMatrix (Braid.closureOrientation _)
        (componentOf _ ((1 : Fin 3), (1 : ZMod 4))) (componentOf _ ((1 : Fin 3), (1 : ZMod 4))) =
        0 := by
  decide

/-! ### Parallel copies -/

/-- The search for the next crossing kept in a cable ends at a dart at which the strand has the
opposite direction. -/
theorem out_nextInCableAux (D : PD) (o : D.Orientation) (m : D.Component → ℕ) (f : ℕ) :
    ∀ d : D.Dart, o.out (D.nextInCableAux m f d) = !o.out d := by
  induction f with
  | zero => exact fun d => o.out_edge d
  | succ f ih =>
    intro d
    rw [nextInCableAux]
    split_ifs
    · exact o.out_edge d
    · rw [ih, o.out_opp, o.out_edge, Bool.not_not]

/-- The two ends of an arc of a cable lie at darts of the diagram at which the strands have
opposite directions. -/
theorem out_cableEdge (D : PD) (o : D.Orientation) (m : D.Component → ℕ)
    (x : (D.Crossing × ℕ × ℕ) × ZMod 4) :
    o.out ((D.cableEdge m x).1.1, (D.cableEdge m x).2) = !o.out (x.1.1, x.2) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := x
  have hexit : ∀ (d : D.Dart) (p : ℕ),
      o.out ((D.cableExit m d p).1.1, (D.cableExit m d p).2) = !o.out d := by
    intro d p
    rw [cableExit, cableEntry_fst, cableEntry_snd]
    exact out_nextInCableAux D o m _ d
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · by_cases h : 0 < a
    · simp only [cableEdge, if_true, if_pos h]
      exact o.out_opp (c, 0)
    · simp only [cableEdge, if_true, if_neg h]
      exact hexit (c, 0) b
  · by_cases h : b + 1 < D.strandMult m (c, 0)
    · simp only [cableEdge, h10, if_false, if_true, if_pos h]
      exact o.out_opp (c, 1)
    · simp only [cableEdge, h10, if_false, if_true, if_neg h]
      exact hexit (c, 1) a
  · by_cases h : a + 1 < D.strandMult m (c, 1)
    · simp only [cableEdge, h20, h21, if_false, if_true, if_pos h]
      exact o.out_opp (c, 2)
    · simp only [cableEdge, h20, h21, if_false, if_true, if_neg h]
      exact hexit (c, 2) _
  · by_cases h : 0 < b
    · simp only [cableEdge, h30, h31, h32, if_false, if_pos h]
      exact o.out_opp (c, 3)
    · simp only [cableEdge, h30, h31, h32, if_false, if_neg h]
      exact hexit (c, 3) _

/-- The orientation of a blackboard cable in which every copy of a strand runs in the direction
of the strand: a dart of the crossing `(c, a, b)` of the cable is directed as the dart of the
crossing `c` of the diagram with the same number. -/
def parallelOrientation (D : PD) (o : D.Orientation) (m : D.Component → ℕ) :
    (D.cable m).Orientation where
  out x := o.out ((D.cableTriple m x.1).1, x.2)
  out_edge x := by
    have key : ∀ (q : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)))
        (i : ZMod 4),
        o.out ((D.cableTriple m (D.cableLabel m q (D.cableEdge m (D.cableTriple m q, i)).1)).1,
          (D.cableEdge m (D.cableTriple m q, i)).2) = !o.out ((D.cableTriple m q).1, i) := by
      intro q i
      rw [D.cableTriple_cableLabel m _ _
        (D.cableEdge_valid m (D.cableTriple m q, i) (D.cableTriple_valid m q))]
      exact out_cableEdge D o m _
    rw [D.cable_edge m]
    exact key x.1 x.2
  out_opp x := o.out_opp ((D.cableTriple m x.1).1, x.2)
  loopDir _ := true

/-- **The entries of the linking matrix are the linking numbers of parallel copies.**  Draw
every component of an oriented diagram `k` times, side by side in the plane of the diagram, every
copy directed as its component.  Then the linking number of the strands of this cable through two
darts, the first passing over the second, is the entry of the linking matrix of the diagram in
the row of the component beside which the second strand runs and the column of the component
beside which the first runs.  For copies of two different components this is their linking
number.  For two different copies of one component it is the diagonal entry: the framing recorded
by the linking matrix is the linking number of a component with a parallel copy of itself in the
plane of the diagram.  For one strand taken twice it says that a copy has the writhe of its
component. -/
theorem linking_cable (D : PD) (o : D.Orientation) (k : ℕ) (x y : (D.cable fun _ => k).Dart) :
    (D.cable fun _ => k).linking (parallelOrientation D o fun _ => k)
        ((D.cable fun _ => k).componentOf x) ((D.cable fun _ => k).componentOf y) =
      D.linkingMatrix o (D.componentOf ((D.cableTriple (fun _ => k) y.1).1, y.2))
        (D.componentOf ((D.cableTriple (fun _ => k) x.1).1, x.2)) :=
  D.sum_sign_cable_const o k (parallelOrientation D o fun _ => k) (fun _ => rfl) x y

/-- Two parallel copies of the diagram of the unknot with one positive crossing: the two copies
have linking number `1`, the framing of the diagram, and each copy has writhe `1`; with a negative
crossing all these numbers are `-1`.  Found by evaluating the cable, not from `linking_cable`. -/
theorem linking_cable_kink :
    (∀ x y : (kink.cable fun _ => 2).Dart,
      (kink.cable fun _ => 2).linking (parallelOrientation kink kinkOrientation fun _ => 2)
          ((kink.cable fun _ => 2).componentOf x) ((kink.cable fun _ => 2).componentOf y) = 1) ∧
    ∀ x y : (kinkNeg.cable fun _ => 2).Dart,
      (kinkNeg.cable fun _ => 2).linking
          (parallelOrientation kinkNeg kinkNegOrientation fun _ => 2)
          ((kinkNeg.cable fun _ => 2).componentOf x) ((kinkNeg.cable fun _ => 2).componentOf y) =
        -1 := by
  decide +kernel

/-- Two parallel copies of the standard Hopf diagram, evaluated in the same way: the strands
beside one component, equal or not, have linking number `0`, its framing, and strands beside the
two different components have linking number `1`. -/
theorem linking_cable_hopf :
    ∀ x y : (hopf.cable fun _ => 2).Dart,
      (hopf.cable fun _ => 2).linking (parallelOrientation hopf hopfOrientation fun _ => 2)
          ((hopf.cable fun _ => 2).componentOf x) ((hopf.cable fun _ => 2).componentOf y) =
        if hopf.componentOf ((hopf.cableTriple (fun _ => 2) x.1).1, x.2) =
            hopf.componentOf ((hopf.cableTriple (fun _ => 2) y.1).1, y.2) then 0 else 1 := by
  decide +kernel

/-! ### Reversing a component -/

/-- The orientation with the direction of the component `a` reversed. -/
def reverseComponent {D : PD} (o : D.Orientation) (a : D.Component) : D.Orientation where
  out d := if D.componentOf d = a then !o.out d else o.out d
  out_edge d := by
    rw [D.componentOf_edge, o.out_edge]
    split <;> simp
  out_opp d := by
    rw [D.componentOf_opp, o.out_opp]
    split <;> simp
  loopDir k := if D.loopComponent k = a then !o.loopDir k else o.loopDir k

/-- Reversing a component changes the local writhe of exactly those crossings at which this
component meets another one. -/
theorem sign_reverseComponent (D : PD) (o : D.Orientation) (a : D.Component) (c : D.Crossing) :
    D.sign (reverseComponent o a) c =
      if (D.overComponent c = a ↔ D.underComponent c = a) then D.sign o c else -D.sign o c := by
  unfold sign overComponent underComponent
  show (if (((if D.componentOf (c, 0) = a then !o.out (c, 0) else o.out (c, 0)) ==
      (if D.componentOf (c, 1) = a then !o.out (c, 1) else o.out (c, 1))) != D.oddOver c) = true
    then (1 : ℤ) else -1) = _
  generalize o.out (c, 0) = x
  generalize o.out (c, 1) = y
  cases D.oddOver c <;> by_cases h0 : D.componentOf (c, 0) = a <;>
    by_cases h1 : D.componentOf (c, 1) = a <;> cases x <;> cases y <;> simp [h0, h1]

/-- The linking number of two components after the reversal of the component `a`: it changes its
sign when exactly one of the two is `a`. -/
theorem linking_reverseComponent (D : PD) (o : D.Orientation) (a b c : D.Component) :
    D.linking (reverseComponent o a) b c =
      if (b = a ↔ c = a) then D.linking o b c else -D.linking o b c := by
  unfold linking
  have key : ∀ x ∈ Finset.univ.filter fun x => D.overComponent x = b ∧ D.underComponent x = c,
      D.sign (reverseComponent o a) x = if (b = a ↔ c = a) then D.sign o x else -D.sign o x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [sign_reverseComponent, hx.2.1, hx.2.2]
  rw [Finset.sum_congr rfl key]
  split
  · rfl
  · rw [Finset.sum_neg_distrib]

/-- Reversing one of two different components changes the sign of their linking number. -/
theorem linking_reverseComponent_of_ne (D : PD) (o : D.Orientation) {a b : D.Component}
    (h : a ≠ b) :
    D.linking (reverseComponent o a) a b = -D.linking o a b ∧
      D.linking (reverseComponent o a) b a = -D.linking o b a := by
  rw [linking_reverseComponent, linking_reverseComponent]
  have h1 : ¬ (a = a ↔ b = a) := fun hh => h (hh.1 rfl).symm
  have h2 : ¬ (b = a ↔ a = a) := fun hh => h (hh.2 rfl).symm
  rw [if_neg h1, if_neg h2]
  exact ⟨rfl, rfl⟩

/-- Reversing both of two different components does not change their linking number. -/
theorem linking_reverseComponent_both (D : PD) (o : D.Orientation) {a b : D.Component}
    (h : a ≠ b) :
    D.linking (reverseComponent (reverseComponent o a) b) a b = D.linking o a b := by
  rw [linking_reverseComponent, linking_reverseComponent]
  have h1 : ¬ (a = b ↔ b = b) := fun hh => h (hh.2 rfl)
  have h2 : ¬ (a = a ↔ b = a) := fun hh => h (hh.1 rfl).symm
  rw [if_neg h1, if_neg h2, neg_neg]

/-- The self-linking number of a component in the blackboard framing does not depend on its
direction. -/
theorem linking_reverseComponent_self (D : PD) (o : D.Orientation) (a : D.Component) :
    D.linking (reverseComponent o a) a a = D.linking o a a := by
  rw [linking_reverseComponent, if_pos Iff.rfl]

end LinkingSanity

end PD

end Diagram
